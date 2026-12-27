open Ir_def
open Mo_types
open Mo_values

open Ir
open Ir_effect
open Type

(* Eliminate array bounds checks where the bounds can be proven statically.

   The pass is a forward abstract interpretation over the IR.  It tracks
   simple interval bounds for Nat/Int variables and, most importantly, upper
   bounds expressed relative to the length of an array or blob.  These lengths
   are immutable, so knowing `i < a.size()` or `i <= len(a) - 1` is enough to
   replace `a[i]` by an unchecked index, and similar facts justify unchecked
   blobLoadNat operations.

   Control flow is handled path-sensitively: conditions refine the state in
   the true/false branches, calls invalidate facts about mutable variables,
   and loops are analysed to a fixed point (with widening) so that induction
   variables such as the counter of a `while (i < a.size())` loop are known
   to stay in bounds. *)

module SM = Map.Make(String)
module SS = Set.Make(String)

module T = Type
module Op = Operator

type bound =
  | Top
  | KConst of Big_int.big_int
  | Sym of string * Big_int.big_int  (* len(arr) + offset *)

type interval = { lo : bound; hi : bound }

type arr_ref = {
  key : string option;
  len : Big_int.big_int option;
}

type exp_bound = {
  bnd : bound;
  vars : SS.t;
}

type state = {
  vals : interval SM.t;
  arrs : arr_ref SM.t;
  exprs : exp_bound SM.t;
}

let zero = Big_int.zero_big_int
let one = Big_int.unit_big_int
let neg_int = Big_int.minus_big_int

let eq_bound b1 b2 =
  match b1, b2 with
  | Top, Top -> true
  | KConst a, KConst b -> Big_int.eq_big_int a b
  | Sym (k1, c1), Sym (k2, c2) ->
    k1 = k2 && Big_int.eq_big_int c1 c2
  | _ -> false

let add_const b c =
  match b with
  | Top -> Top
  | KConst n -> KConst (Big_int.add_big_int n c)
  | Sym (k, o) -> Sym (k, Big_int.add_big_int o c)

let sub_const b c = add_const b (neg_int c)

let min_big a b = if Big_int.le_big_int a b then a else b
let max_big a b = if Big_int.ge_big_int a b then a else b

(* Normalize symbolic bounds whose array length is statically known. *)
let normalize_bound state b =
  match b with
  | Sym (k, c) ->
    begin match SM.find_opt k state.arrs with
    | Some { len = Some l; _ } -> KConst (Big_int.add_big_int l c)
    | _ -> b
    end
  | _ -> b

let len_bound state (r : arr_ref) =
  match r.len with
  | Some l -> KConst l
  | None ->
    match r.key with
    | Some k -> Sym (k, zero)
    | None -> Top

(* We rely on the RTS never allocating arrays with 2^48 or more elements. *)
let max_array_len =
  Big_int.power_int_positive_int 2 48

let bound_lt_len state b (r : arr_ref) =
  let b = normalize_bound state b in
  let l = normalize_bound state (len_bound state r) in
  match b, l with
  | Top, _ | _, Top -> false
  | KConst a, KConst b -> Big_int.lt_big_int a b
  | Sym (k1, c1), Sym (k2, c2) ->
    k1 = k2 && Big_int.lt_big_int c1 c2
  | Sym (_, c), KConst b ->
    (* array lengths are bounded by max_array_len - 1 *)
    Big_int.lt_big_int (Big_int.add_big_int max_array_len c) b
  | KConst _, Sym _ -> false

let default_interval typ =
  match Type.normalize typ with
  | T.Prim T.Nat -> { lo = KConst zero; hi = Top }
  | _ -> { lo = Top; hi = Top }

let is_array_typ typ =
  match Type.normalize typ with
  | T.Array _ -> true
  | _ -> false

let is_blob_typ typ =
  match Type.normalize typ with
  | T.Prim T.Blob -> true
  | _ -> false

let is_len_typ typ =
  is_array_typ typ || is_blob_typ typ

let is_nat_or_int typ =
  match Type.normalize typ with
  | T.Prim (T.Nat | T.Int) -> true
  | _ -> false

let is_nat_typ typ =
  match Type.normalize typ with
  | T.Prim T.Nat -> true
  | _ -> false

let compact_nat_limit = Big_int.power_int_positive_int 2 61

let is_compact_nat_bound state b =
  let b = normalize_bound state b in
  let upper =
    match b with
    | Top -> None
    | KConst n -> Some n
    | Sym (_, c) -> Some (Big_int.add_big_int max_array_len c)
  in
  match upper with
  | Some n -> Big_int.ge_big_int n zero && Big_int.lt_big_int n compact_nat_limit
  | None -> false

let rec arr_ref_of_exp state e =
  match e.it with
  | PrimE (ArrayPrim _, es) ->
    { key = None; len = Some (Big_int.big_int_of_int (List.length es)) }
  | LitE (BlobLit s) ->
    { key = None; len = Some (Big_int.big_int_of_int (String.length s)) }
  | PrimE (OtherPrim ("arrayToBlob" | "arrayMutToBlob"), [arr]) ->
    arr_ref_of_exp state arr
  | PrimE (OtherPrim ("arrayNat16ToBlobBE" | "arrayNat16ToBlobLE"
                     | "arrayNat32ToBlobBE" | "arrayNat32ToBlobLE"
                     | "arrayNat64ToBlobBE" | "arrayNat64ToBlobLE" as p), [arr]) ->
    let width =
      match p with
      | "arrayNat16ToBlobBE" | "arrayNat16ToBlobLE" -> 2
      | "arrayNat32ToBlobBE" | "arrayNat32ToBlobLE" -> 4
      | _ -> 8
    in
    let len =
      match (arr_ref_of_exp state arr).len with
      | Some l -> Some (Big_int.mult_big_int l (Big_int.big_int_of_int width))
      | None -> None
    in
    { key = None; len }
  | VarE (_, id) ->
    begin match SM.find_opt id state.arrs with
    | Some r -> r
    | None -> { key = Some id; len = None }
    end
  | PrimE (CastPrim _, [e1]) ->
    arr_ref_of_exp state e1
  | BlockE ([], e1) ->
    arr_ref_of_exp state e1
  | _ -> { key = None; len = None }

let min_upper state old_b new_b =
  match old_b, new_b with
  | Top, b -> b
  | b, Top -> b
  | _ ->
    let old_b = normalize_bound state old_b in
    let new_b = normalize_bound state new_b in
    match old_b, new_b with
    | KConst a, KConst b -> KConst (min_big a b)
    | Sym (k1, c1), Sym (k2, c2) when k1 = k2 ->
      Sym (k1, min_big c1 c2)
    | KConst a, Sym (k, c) | Sym (k, c), KConst a ->
      if Big_int.le_big_int a c then KConst a else Sym (k, c)
    | _ -> old_b

let rec expr_shape e =
  match e.it with
  | VarE (_, id) -> Some ("v:" ^ id, SS.singleton id)
  | LitE (NatLit n) ->
    Some ("n:" ^ Big_int.string_of_big_int (Numerics.Nat.to_big_int n), SS.empty)
  | LitE _ -> None
  | PrimE (CastPrim _, [e1]) -> expr_shape e1
  | PrimE (UnPrim (_, Op.PosOp), [e1]) -> expr_shape e1
  | PrimE (OtherPrim ("array_len" | "blob_size"), [e0]) ->
    begin match expr_shape e0 with
    | Some (k, v) -> Some ("len(" ^ k ^ ")", v)
    | None -> None
    end
  | PrimE (BinPrim (t, op), [e1; e2]) when is_nat_or_int t ->
    begin match op, expr_shape e1, expr_shape e2 with
    | Op.AddOp, Some (k1, v1), Some (k2, v2) ->
      let key =
        if k1 <= k2 then "(" ^ k1 ^ "+" ^ k2 ^ ")"
        else "(" ^ k2 ^ "+" ^ k1 ^ ")"
      in
      Some (key, SS.union v1 v2)
    | Op.SubOp, Some (k1, v1), Some (k2, v2) ->
      Some ("(" ^ k1 ^ "-" ^ k2 ^ ")", SS.union v1 v2)
    | Op.ModOp, Some (k1, v1), Some (k2, v2) ->
      Some ("(" ^ k1 ^ "%" ^ k2 ^ ")", SS.union v1 v2)
    | _ -> None
    end
  | _ -> None

let rec eval_interval state e =
  let iv = eval_interval_unchecked state e in
  let hi =
    match expr_shape e with
    | Some (key, _) ->
      begin match SM.find_opt key state.exprs with
      | Some eb -> min_upper state iv.hi eb.bnd
      | None -> iv.hi
      end
    | None -> iv.hi
  in
  { iv with hi }

and eval_interval_unchecked state e =
  match e.it with
  | VarE (_, id) ->
    begin match SM.find_opt id state.vals with
    | Some iv -> iv
    | None -> default_interval (typ e)
    end
  | LitE (NatLit n) ->
    let c = KConst (Numerics.Nat.to_big_int n) in
    { lo = c; hi = c }
  | LitE (IntLit n) ->
    let c = KConst (Numerics.Int.to_big_int n) in
    { lo = c; hi = c }
  | LitE _ -> default_interval (typ e)
  | PrimE (CastPrim _, [e1]) ->
    eval_interval state e1
  | PrimE (UnPrim (_, Op.PosOp), [e1]) ->
    eval_interval state e1
  | PrimE (OtherPrim ("array_len" | "blob_size"), [arr]) ->
    let r = arr_ref_of_exp state arr in
    { lo = KConst zero; hi = len_bound state r }
  | PrimE (GetLastArrayOffset, [arr]) ->
    let r = arr_ref_of_exp state arr in
    let l = len_bound state r in
    begin match l with
    | KConst n ->
      let c = KConst (Big_int.sub_big_int n one) in
      { lo = c; hi = c }
    | _ -> { lo = Top; hi = sub_const l one }
    end
  | PrimE (BinPrim (t, op), [e1; e2]) when is_nat_or_int t ->
    let i1 = eval_interval state e1 in
    let i2 = eval_interval state e2 in
    let is_nat = match Type.normalize t with T.Prim T.Nat -> true | _ -> false in
    begin match op with
    | Op.AddOp ->
      let add_b b1 b2 =
        match b1, b2 with
        | KConst a, KConst b -> KConst (Big_int.add_big_int a b)
        | KConst a, b -> add_const b a
        | b, KConst a -> add_const b a
        | _ -> Top
      in
      let lo = add_b i1.lo i2.lo in
      let lo = if is_nat then (match lo with Top -> KConst zero | _ -> lo) else lo in
      { lo; hi = add_b i1.hi i2.hi }
    | Op.SubOp ->
      let int_const iv =
        match iv.lo, iv.hi with
        | KConst a, KConst b when Big_int.eq_big_int a b -> Some a
        | _ -> None
      in
      begin match int_const i2 with
      | Some c ->
        let hi = sub_const i1.hi c in
        let lo =
          match int_const i1 with
          | Some a -> KConst (Big_int.sub_big_int a c)
          | None -> if is_nat then KConst zero else sub_const i1.lo c
        in
        { lo; hi }
      | None -> { lo = Top; hi = Top }
      end
    | Op.ModOp when is_nat ->
      let hi =
        match normalize_bound state i2.hi with
        | KConst c when Big_int.gt_big_int c zero ->
          KConst (Big_int.sub_big_int c one)
        | Sym (k, o) when Big_int.ge_big_int o zero ->
          Sym (k, Big_int.sub_big_int o one)
        | _ -> Top
      in
      { lo = KConst zero; hi }
    | Op.DivOp when is_nat ->
      (* For a Nat numerator and non-zero divisor, the quotient is bounded
         by the numerator. A zero divisor traps before producing a value. *)
      { lo = KConst zero; hi = normalize_bound state i1.hi }
    | Op.MulOp when is_nat ->
      let abs_upper b =
        match normalize_bound state b with
        | KConst n when Big_int.ge_big_int n zero -> Some n
        | Sym (_, c) ->
          let u = Big_int.add_big_int max_array_len c in
          if Big_int.ge_big_int u zero then Some u else None
        | _ -> None
      in
      begin match abs_upper i1.hi, abs_upper i2.hi with
      | Some a, Some b ->
        let p = Big_int.mult_big_int a b in
        if Big_int.lt_big_int p compact_nat_limit then
          { lo = KConst zero; hi = KConst p }
        else { lo = KConst zero; hi = Top }
      | _ -> { lo = KConst zero; hi = Top }
      end
    | _ -> default_interval (typ e)
    end
  | _ -> default_interval (typ e)

let int_const_of_exp state e =
  let iv = eval_interval state e in
  match iv.lo, iv.hi with
  | KConst a, KConst b when Big_int.eq_big_int a b -> Some a
  | _ -> None

let purge_key state k =
  let fix_b = function
    | Sym (k', _) when k' = k -> Top
    | b -> b
  in
  let fix iv =
    { lo = fix_b iv.lo; hi = fix_b iv.hi }
  in
  let exprs =
    SM.fold (fun key eb acc ->
      if SS.mem k eb.vars then acc
      else
        match fix_b eb.bnd with
        | Top -> acc
        | bnd -> SM.add key { eb with bnd } acc
    ) state.exprs SM.empty
  in
  { state with vals = SM.map fix state.vals; exprs }

let invalidate_mutables state mutable_ids =
  let ids =
    SM.fold (fun id _ acc ->
      if SS.mem id mutable_ids then SS.add id acc else acc) state.vals SS.empty
    |> fun acc ->
    SM.fold (fun id _ acc ->
      if SS.mem id mutable_ids then SS.add id acc else acc) state.arrs acc
    |> fun acc ->
    let add_bound acc = function
      | Sym (k, _) when SS.mem k mutable_ids -> SS.add k acc
      | _ -> acc
    in
    SM.fold (fun _ iv acc ->
      add_bound (add_bound acc iv.lo) iv.hi) state.vals acc
    |> fun acc ->
    SM.fold (fun _ eb acc -> add_bound acc eb.bnd) state.exprs acc
  in
  let vals = SM.filter (fun id _ -> not (SS.mem id mutable_ids)) state.vals in
  let arrs = SM.filter (fun id _ -> not (SS.mem id mutable_ids)) state.arrs in
  let exprs =
    SM.filter (fun _ eb ->
      SS.is_empty (SS.inter eb.vars mutable_ids)) state.exprs
  in
  let st = { vals; arrs; exprs } in
  SS.fold (fun id st -> purge_key st id) ids st

type saved = {
  saved_id : string;
  old_val : interval option;
  old_arr : arr_ref option;
}

let rebind state id new_val new_arr =
  let old_val = SM.find_opt id state.vals in
  let old_arr = SM.find_opt id state.arrs in
  let saved = { saved_id = id; old_val; old_arr } in
  let st = purge_key state id in
  let vals = SM.remove id st.vals in
  let arrs = SM.remove id st.arrs in
  let vals = match new_val with Some v -> SM.add id v vals | None -> vals in
  let arrs = match new_arr with Some a -> SM.add id a arrs | None -> arrs in
  (saved, { st with vals; arrs })

let restore state saved =
  let st = purge_key state saved.saved_id in
  let vals =
    match saved.old_val with
    | Some v -> SM.add saved.saved_id v st.vals
    | None -> st.vals
  in
  let arrs =
    match saved.old_arr with
    | Some a -> SM.add saved.saved_id a st.arrs
    | None -> st.arrs
  in
  { st with vals; arrs }

let restore_all state saved =
  List.fold_left restore state saved

let join_bound b1 b2 =
  match b1, b2 with
  | Top, _ | _, Top -> Top
  | KConst a, KConst b -> KConst (max_big a b)
  | Sym (k1, c1), Sym (k2, c2) when k1 = k2 ->
    Sym (k1, max_big c1 c2)
  | KConst a, Sym (k, c) | Sym (k, c), KConst a ->
    if Big_int.le_big_int a c then Sym (k, c) else Top
  | _ -> Top

let meet_bound b1 b2 =
  match b1, b2 with
  | Top, b | b, Top -> b
  | KConst a, KConst b -> KConst (min_big a b)
  | Sym (k1, c1), Sym (k2, c2) when k1 = k2 ->
    Sym (k1, min_big c1 c2)
  | KConst a, Sym (_, c) | Sym (_, c), KConst a ->
    if Big_int.le_big_int a c then KConst a else Top
  | _ -> Top

let join_interval _state i1 i2 =
  let lo = meet_bound i1.lo i2.lo in
  let hi = join_bound i1.hi i2.hi in
  { lo; hi }

let eq_arr_ref r1 r2 =
  r1.key = r2.key &&
  match r1.len, r2.len with
  | None, None -> true
  | Some a, Some b -> Big_int.eq_big_int a b
  | _ -> false

let join_arr_ref r1 r2 =
  if eq_arr_ref r1 r2 then r1
  else
    let key =
      match r1.key, r2.key with
      | Some k1, Some k2 when k1 = k2 -> Some k1
      | _ -> None
    in
    let len =
      match r1.len, r2.len with
      | Some l1, Some l2 when Big_int.eq_big_int l1 l2 -> Some l1
      | _ -> None
    in
    { key; len }

let join_state s1 s2 =
  let vals = SM.merge (fun _ v1 v2 ->
    match v1, v2 with
    | Some i1, Some i2 -> Some (join_interval s1 i1 i2)
    | _ -> None
  ) s1.vals s2.vals in
  let arrs = SM.merge (fun _ r1 r2 ->
    match r1, r2 with
    | Some r1, Some r2 -> Some (join_arr_ref r1 r2)
    | _ -> None
  ) s1.arrs s2.arrs in
  let exprs = SM.merge (fun _ e1 e2 ->
    match e1, e2 with
    | Some e1, Some e2 ->
      begin match join_bound e1.bnd e2.bnd with
      | Top -> None
      | bnd -> Some { e1 with bnd }
      end
    | _ -> None
  ) s1.exprs s2.exprs in
  { vals; arrs; exprs }

let eq_interval i1 i2 = eq_bound i1.lo i2.lo && eq_bound i1.hi i2.hi

let eq_exp_bound e1 e2 =
  eq_bound e1.bnd e2.bnd && SS.equal e1.vars e2.vars

let state_equal s1 s2 =
  SM.equal eq_interval s1.vals s2.vals &&
  SM.equal eq_arr_ref s1.arrs s2.arrs &&
  SM.equal eq_exp_bound s1.exprs s2.exprs

let widen_bound old_b new_b =
  if eq_bound old_b new_b then old_b
  else
    match old_b, new_b with
    | KConst _, Sym _ -> new_b (* allow the first jump to a symbolic bound *)
    | _ -> Top

let widen_interval old_iv new_iv =
  let lo = if eq_bound old_iv.lo new_iv.lo then old_iv.lo else Top in
  let hi = widen_bound old_iv.hi new_iv.hi in
  { lo; hi }

let widen_arr_ref old_r new_r =
  if eq_arr_ref old_r new_r then old_r
  else
    let len =
      match old_r.len, new_r.len with
      | Some l1, Some l2 when Big_int.eq_big_int l1 l2 -> Some l1
      | _ -> None
    in
    { key = None; len }

let widen_state old_s new_s =
  let vals = SM.merge (fun _ v1 v2 ->
    match v1, v2 with
    | Some i1, Some i2 -> Some (widen_interval i1 i2)
    | _ -> None
  ) old_s.vals new_s.vals in
  let arrs = SM.merge (fun _ r1 r2 ->
    match r1, r2 with
    | Some r1, Some r2 -> Some (widen_arr_ref r1 r2)
    | _ -> None
  ) old_s.arrs new_s.arrs in
  let exprs = SM.merge (fun _ e1 e2 ->
    match e1, e2 with
    | Some e1, Some e2 when eq_exp_bound e1 e2 -> Some e1
    | _ -> None
  ) old_s.exprs new_s.exprs in
  { vals; arrs; exprs }

let top_state s =
  {
    vals = SM.map (fun _ -> { lo = Top; hi = Top }) s.vals;
    arrs = SM.map (fun _ -> { key = None; len = None }) s.arrs;
    exprs = SM.empty;
  }

let rec refine_upper state e upper =
  let state = refine_upper_base state e upper in
  if upper = Top then state else
  match expr_shape e with
  | None -> state
  | Some (key, vars) ->
    let old =
      match SM.find_opt key state.exprs with
      | Some eb -> eb.bnd
      | None -> Top
    in
    let bnd = min_upper state old upper in
    begin match bnd with
    | Top -> { state with exprs = SM.remove key state.exprs }
    | _ -> { state with exprs = SM.add key { bnd; vars } state.exprs }
    end

and refine_upper_base state e upper =
  if upper = Top then state else
  match e.it with
  | VarE (_, id) ->
    let old =
      match SM.find_opt id state.vals with
      | Some iv -> iv
      | None -> default_interval (typ e)
    in
    let hi = min_upper state old.hi upper in
    { state with vals = SM.add id { old with hi } state.vals }
  | PrimE (CastPrim _, [e1]) ->
    refine_upper state e1 upper
  | PrimE (BinPrim (t, Op.AddOp), [e1; e2]) when is_nat_or_int t ->
    begin match int_const_of_exp state e2 with
    | Some c -> refine_upper state e1 (sub_const upper c)
    | None ->
      match int_const_of_exp state e1 with
      | Some c -> refine_upper state e2 (sub_const upper c)
      | None -> state
    end
  | _ -> state

let refine_le state l r =
  let upper = (eval_interval state r).hi in
  refine_upper state l upper

let invert_relop = function
  | Op.EqOp -> Op.NeqOp
  | Op.NeqOp -> Op.EqOp
  | Op.LtOp -> Op.GeOp
  | Op.LeOp -> Op.GtOp
  | Op.GtOp -> Op.LeOp
  | Op.GeOp -> Op.LtOp

let apply_relop state op l r =
  match op with
  | Op.EqOp ->
    let state = refine_le state l r in
    refine_le state r l
  | Op.LeOp -> refine_le state l r
  | Op.GeOp -> refine_le state r l
  | Op.LtOp ->
    let upper = sub_const (eval_interval state r).hi one in
    refine_upper state l upper
  | Op.GtOp ->
    let upper = sub_const (eval_interval state l).hi one in
    refine_upper state r upper
  | Op.NeqOp -> state

let bool_lit e =
  match e.it with
  | LitE (BoolLit b) -> Some b
  | _ -> None

let rec constrain state cond truth =
  match cond.it with
  | PrimE (RelPrim (t, op), [l; r]) when is_nat_or_int t ->
    let op = if truth then op else invert_relop op in
    apply_relop state op l r
  | PrimE (RelPrim (Prim Bool, Op.EqOp), [e; lit]) ->
    begin match bool_lit lit with
    | Some b -> constrain state e (if truth then b else not b)
    | None ->
      match bool_lit e with
      | Some b -> constrain state lit (if truth then b else not b)
      | None -> state
    end
  | PrimE (RelPrim (Prim Bool, Op.NeqOp), [e; lit]) ->
    begin match bool_lit lit with
    | Some b -> constrain state e (if truth then not b else b)
    | None ->
      match bool_lit e with
      | Some b -> constrain state lit (if truth then not b else b)
      | None -> state
    end
  | IfE (c, a, b) ->
    (* Short-circuit boolean encoding: c && a = if c a false;
       c || b = if c true b. *)
    begin match bool_lit b, bool_lit a with
    | Some false, _ when truth ->
      let state = constrain state c true in
      constrain state a true
    | _, Some true when not truth ->
      let state = constrain state c false in
      constrain state b false
    | _ -> state
    end
  | _ -> state

let join_opt s1 s2 =
  match s1, s2 with
  | None, s | s, None -> s
  | Some s1, Some s2 -> Some (join_state s1 s2)

type env = {
  mutable_ids : SS.t;
  exits : state option ref SM.t;
  rewrite : bool;
  unsafe_assigns : SS.t ref;
  nat_var_candidates : (string * exp) list ref;
}

let prim_invalidates = function
  | CallPrim _ -> true
  | AwaitPrim _ -> true
  | CPSAwait _ -> true
  | OtherPrim "call_raw" -> true
  | _ -> false

let pat_vars p =
  let rec go (p : pat) acc =
    match p.it with
    | WildP | LitP _ -> acc
    | VarP id -> SM.add id p.note acc
    | TupP ps -> List.fold_left (fun acc p -> go p acc) acc ps
    | ObjP pfs ->
      List.fold_left (fun acc (pf : pat_field) -> go pf.it.pat acc) acc pfs
    | OptP p1 | TagP (_, p1) -> go p1 acc
    | AltP (p1, p2) | AndP (p1, p2) ->
      let acc = go p1 acc in
      go p2 acc
  in
  SM.bindings (go p SM.empty)

let make_arr_binding id rhs_opt state =
  let len =
    match rhs_opt with
    | Some e -> (arr_ref_of_exp state e).len
    | None -> None
  in
  { key = Some id; len }

let bind_pat state p rhs_opt =
  match p.it with
  | VarP id ->
    let typ = p.note in
    let new_val, new_arr =
      if is_len_typ typ then
        None, Some (make_arr_binding id rhs_opt state)
      else if is_nat_or_int typ then
        let iv =
          match rhs_opt with
          | Some e -> eval_interval state e
          | None -> default_interval typ
        in
        Some iv, None
      else
        Some (default_interval typ), None
    in
    let saved, st = rebind state id new_val new_arr in
    [saved], st
  | _ ->
    let vs = pat_vars p in
    let saved, st =
      List.fold_left (fun (saved, st) (id, typ) ->
        let new_val, new_arr =
          if is_len_typ typ then
            None, Some { key = Some id; len = None }
          else
            Some (default_interval typ), None
        in
        let sv, st = rebind st id new_val new_arr in
        (sv :: saved, st)
      ) ([], state) vs
    in
    (List.rev saved, st)

let can_elim state e1 e2 =
  let arr = arr_ref_of_exp state e1 in
  let iv = eval_interval state e2 in
  bound_lt_len state iv.hi arr

let blob_load_width = function
  | "blobLoadNat8" -> Some 1
  | "blobLoadNat16" -> Some 2
  | "blobLoadNat32" -> Some 4
  | "blobLoadNat64" -> Some 8
  | _ -> None

let blob_load_unsafe_name = function
  | "blobLoadNat8" -> "blobLoadNat8Unsafe"
  | "blobLoadNat16" -> "blobLoadNat16Unsafe"
  | "blobLoadNat32" -> "blobLoadNat32Unsafe"
  | "blobLoadNat64" -> "blobLoadNat64Unsafe"
  | p -> p

let can_elim_blob state blob offset width =
  let r = arr_ref_of_exp state blob in
  let iv = eval_interval state offset in
  let hi = add_const iv.hi (Big_int.big_int_of_int (width - 1)) in
  bound_lt_len state hi r

let rec collect_mut_exp add e =
  match e.it with
  | VarE _ | LitE _ -> ()
  | PrimE (_, es) -> List.iter (collect_mut_exp add) es
  | AssignE (le, e1) ->
    begin match le.it with
    | VarLE id -> add id
    | DotLE (e0, _) -> collect_mut_exp add e0
    | IdxLE (e0, e1) | IdxUnsafeLE (e0, e1) ->
      collect_mut_exp add e0;
      collect_mut_exp add e1
    end;
    collect_mut_exp add e1
  | BlockE (ds, e1) ->
    List.iter (collect_mut_dec add) ds;
    collect_mut_exp add e1
  | IfE (e1, e2, e3) ->
    collect_mut_exp add e1;
    collect_mut_exp add e2;
    collect_mut_exp add e3
  | SwitchE (e1, cs) ->
    collect_mut_exp add e1;
    List.iter (fun c -> collect_mut_exp add c.it.exp) cs
  | LoopE e1 | LabelE (_, _, e1) | AsyncE (_, _, e1, _) ->
    collect_mut_exp add e1
  | DeclareE (id, _, e1) ->
    add id;
    collect_mut_exp add e1
  | DefineE (id, _, e1) ->
    add id;
    collect_mut_exp add e1
  | FuncE (_, _, _, _, _, _, e1) ->
    collect_mut_exp add e1
  | ActorE (ds, _, u, _) ->
    List.iter (collect_mut_dec add) ds;
    collect_mut_system add u
  | NewObjE _ -> ()
  | SelfCallE (_, e1, e2, e3, e4) ->
    collect_mut_exp add e1;
    collect_mut_exp add e2;
    collect_mut_exp add e3;
    collect_mut_exp add e4
  | TryE (e1, cs, cleanup) ->
    collect_mut_exp add e1;
    List.iter (fun c -> collect_mut_exp add c.it.exp) cs;
    begin match cleanup with
    | Some (id, _) -> add id
    | None -> ()
    end

and collect_mut_dec add d =
  match d.it with
  | LetD (_, e1) -> collect_mut_exp add e1
  | VarD (id, _, e1) ->
    add id;
    collect_mut_exp add e1

and collect_mut_system add { preupgrade; postupgrade; heartbeat; timer; inspect; low_memory; stable_record; _ } =
  collect_mut_exp add preupgrade;
  collect_mut_exp add postupgrade;
  collect_mut_exp add heartbeat;
  collect_mut_exp add timer;
  collect_mut_exp add inspect;
  collect_mut_exp add low_memory;
  collect_mut_exp add stable_record

let collect_mutables cu =
  let mutable_ids = ref SS.empty in
  let add id = mutable_ids := SS.add id !mutable_ids in
  let exp e = collect_mut_exp add e in
  let dec d = collect_mut_dec add d in
  begin match cu with
  | LibU (ds, e) ->
    List.iter dec ds; exp e
  | ProgU ds ->
    List.iter dec ds
  | ActorU (args_opt, ds, _, u, _) ->
    begin match args_opt with Some args -> List.iter (fun a -> add a.it) args | None -> () end;
    List.iter dec ds;
    collect_mut_system add u
  end;
  let all_mutables = !mutable_ids in
  let f =
    match cu with
    | LibU (ds, e) ->
      Freevars.(fst (decs ds) ++ exp e)
    | ProgU ds ->
      Freevars.(fst (decs ds))
    | ActorU (args_opt, ds, fs, sys, _) ->
      Freevars.(fst (decs ds) ++ fields fs ++ system sys)
  in
  SS.inter all_mutables (Freevars.captured_vars f)

(* Walking / rewriting *)

(* Canonicalize Nat additions into a left-associated sum with all constant
   terms collected at the end, e.g. [a + (b + k)] becomes
   [(a + b) + k]. This preserves evaluation order and exposes [a + b]
   for common-subexpression elimination. *)
let reassociate_nat_add state e =
  let rec flatten e =
    match e.it with
    | PrimE (BinPrim (t, Operator.AddOp), [e1; e2]) when is_nat_typ t ->
      let l1, c1 = flatten e1 in
      let l2, c2 = flatten e2 in
      (l1 @ l2, Big_int.add_big_int c1 c2)
    | LitE (NatLit n) ->
      ([], Numerics.Nat.to_big_int n)
    | _ -> ([e], Big_int.zero_big_int)
  in
  match e.it with
  | PrimE (BinPrim (t, Operator.AddOp), [_; _]) when is_nat_typ t ->
    let terms, const = flatten e in
    begin match terms with
    | [] -> e
    | first :: rest ->
      let mk_lit n =
        let node = {
          it = LitE (NatLit (Numerics.Nat.of_big_int n));
          at = e.at;
          note = Note.{ def with
            typ = e.note.Note.typ;
            const = true;
            check_run = e.note.Note.check_run };
        } in
        if is_compact_nat_bound state (eval_interval state node).hi then
          { node with note = { node.note with Note.compact_nat = true } }
        else node
      in
      let mk_add e1 e2 =
        let node = {
          it = PrimE (BinPrim (t, Operator.AddOp), [e1; e2]);
          at = e.at;
          note = Note.{ def with
            typ = e.note.Note.typ;
            eff = e.note.Note.eff;
            check_run = e.note.Note.check_run };
        } in
        if is_compact_nat_bound state (eval_interval state node).hi then
          { node with note = { node.note with Note.compact_nat = true } }
        else node
      in
      let sum = List.fold_left (fun acc term -> mk_add acc term) first rest in
      let sum =
        if Big_int.eq_big_int const zero then sum
        else mk_add sum (mk_lit const)
      in
      { sum with note = e.note }
    end
  | _ -> e

let rec walk_exp env st e =
  match st with
  | None -> (e, None)
  | Some s ->
    match e.it with
    | VarE _ | LitE _ ->
      let e' =
        if env.rewrite && is_nat_typ e.note.Note.typ &&
           is_compact_nat_bound s (eval_interval s e).hi
        then begin
          e.note <- { e.note with Note.compact_nat = true };
          e
        end else e
      in
      (e', Some s)
    | AssignE (le, e2) ->
      let le', st1 = walk_lexp env (Some s) le in
      begin match st1 with
      | None -> ({ e with it = AssignE (le', e2) }, None)
      | Some s1 ->
        let e2', st2 = walk_exp env (Some s1) e2 in
        begin match st2 with
        | None -> ({ e with it = AssignE (le', e2') }, None)
        | Some s2 ->
          (match le'.it with
           | VarLE id when env.rewrite && not e2'.note.Note.compact_nat ->
             env.unsafe_assigns := SS.add id !(env.unsafe_assigns)
           | _ -> ());
          let s3 = apply_assign env s2 le' e2' in
          ({ e with it = AssignE (le', e2') }, Some s3)
        end
      end
    | PrimE (p, es) ->
      begin match p, es with
      | (IdxPrim | IdxUnsafePrim), [e1; e2] ->
        let e1', st1 = walk_exp env (Some s) e1 in
        begin match st1 with
        | None -> ({ e with it = PrimE (p, [e1'; e2]) }, None)
        | Some s1 ->
          let e2', st2 = walk_exp env (Some s1) e2 in
          begin match st2 with
          | None -> ({ e with it = PrimE (p, [e1'; e2']) }, None)
          | Some s2 ->
            let p' =
              match p with
              | IdxPrim when env.rewrite && can_elim s2 e1' e2' ->
                IdxUnsafePrim
              | _ -> p
            in
            ({ e with it = PrimE (p', [e1'; e2']) }, Some s2)
          end
        end
      | BreakPrim id, [e1] ->
        let e1', st1 = walk_exp env (Some s) e1 in
        begin match st1 with
        | Some s1 ->
          begin match SM.find_opt id env.exits with
          | Some exit_ref ->
            let old = !exit_ref in
            exit_ref := join_opt old (Some s1)
          | None -> ()
          end
        | _ -> ()
        end;
        ({ e with it = PrimE (BreakPrim id, [e1']) }, None)
      | (RetPrim | ThrowPrim), es ->
        let es', _ = walk_exps env (Some s) es in
        ({ e with it = PrimE (p, es') }, None)
      | AssertPrim, [e1] ->
        let e1', st1 = walk_exp env (Some s) e1 in
        begin match st1 with
        | None -> ({ e with it = PrimE (AssertPrim, [e1']) }, None)
        | Some s1 ->
          let s2 = constrain s1 e1' true in
          ({ e with it = PrimE (AssertPrim, [e1']) }, Some s2)
        end
      | OtherPrim p, [e1; e2] when blob_load_width p <> None ->
        let width = Option.get (blob_load_width p) in
        let e1', st1 = walk_exp env (Some s) e1 in
        begin match st1 with
        | None -> ({ e with it = PrimE (OtherPrim p, [e1'; e2]) }, None)
        | Some s1 ->
          let e2', st2 = walk_exp env (Some s1) e2 in
          begin match st2 with
          | None -> ({ e with it = PrimE (OtherPrim p, [e1'; e2']) }, None)
          | Some s2 ->
            let p' =
              if env.rewrite && can_elim_blob s2 e1' e2' width
              then blob_load_unsafe_name p
              else p
            in
            ({ e with it = PrimE (OtherPrim p', [e1'; e2']) }, Some s2)
          end
        end
      | OtherPrim "trap", es ->
        let es', _ = walk_exps env (Some s) es in
        ({ e with it = PrimE (p, es') }, None)
      | _ ->
        let es', st1 = walk_exps env (Some s) es in
        begin match st1 with
        | None -> ({ e with it = PrimE (p, es') }, None)
        | Some s1 ->
          let s2 =
            if prim_invalidates p then invalidate_mutables s1 env.mutable_ids
            else s1
          in
          let e' = { e with it = PrimE (p, es') } in
          let e'' =
            if env.rewrite && is_nat_typ e'.note.Note.typ then
              let iv = eval_interval s2 e' in
              if is_compact_nat_bound s2 iv.hi then begin
                e'.note <- { e'.note with Note.compact_nat = true };
                e'
              end else e'
            else e'
          in
          let e''' =
            if env.rewrite then reassociate_nat_add s2 e'' else e''
          in
          (e''', Some s2)
        end
      end
    | BlockE (ds, body) ->
      let ds', body', st' = walk_block env s ds body in
      ({ e with it = BlockE (ds', body') }, st')
    | IfE (cond, e2, e3) ->
      let cond', st1 = walk_exp env (Some s) cond in
      begin match st1 with
      | None -> ({ e with it = IfE (cond', e2, e3) }, None)
      | Some s1 ->
        let s_then = constrain s1 cond' true in
        let s_else = constrain s1 cond' false in
        let e2', st2 = walk_exp env (Some s_then) e2 in
        let e3', st3 = walk_exp env (Some s_else) e3 in
        ({ e with it = IfE (cond', e2', e3') }, join_opt st2 st3)
      end
    | SwitchE (scrut, cases) ->
      let scrut', st1 = walk_exp env (Some s) scrut in
      begin match st1 with
      | None -> ({ e with it = SwitchE (scrut', cases) }, None)
      | Some s1 ->
        let cases' = List.map (fun c -> walk_case env s1 c) cases in
        let st' =
          List.fold_left (fun acc (_, st_case) -> join_opt acc st_case) None cases'
        in
        let cases'' = List.map fst cases' in
        ({ e with it = SwitchE (scrut', cases'') }, st')
      end
    | LoopE body ->
      let head = analyze_loop env s body in
      let body', _ = walk_exp env (Some head) body in
      ({ e with it = LoopE body' }, None)
    | LabelE (id, t, body) ->
      let exit_ref = ref None in
      let exits = SM.add id exit_ref env.exits in
      let body', st_body = walk_exp { env with exits } (Some s) body in
      let st_exit = !exit_ref in
      ({ e with it = LabelE (id, t, body') }, join_opt st_body st_exit)
    | AsyncE (sort, tb, body, t) ->
      let sanitized = invalidate_mutables s env.mutable_ids in
      let env' = { env with exits = SM.empty } in
      let body', _ = walk_exp env' (Some sanitized) body in
      let s' = invalidate_mutables s env.mutable_ids in
      ({ e with it = AsyncE (sort, tb, body', t) }, Some s')
    | DeclareE (id, t, e1) ->
      let typ = t in
      let new_val, new_arr =
        if is_len_typ typ then None, Some { key = Some id; len = None }
        else Some (default_interval typ), None
      in
      let saved, s1 = rebind s id new_val new_arr in
      let e1', st1 = walk_exp env (Some s1) e1 in
      begin match st1 with
      | None -> ({ e with it = DeclareE (id, t, e1') }, None)
      | Some s2 -> ({ e with it = DeclareE (id, t, e1') }, Some (restore s2 saved))
      end
    | DefineE (id, mut, e1) ->
      let e1', st1 = walk_exp env (Some s) e1 in
      begin match st1 with
      | None -> ({ e with it = DefineE (id, mut, e1') }, None)
      | Some s1 ->
        let s2 = purge_key s1 id in
        let vals = SM.remove id s2.vals in
        let arrs = SM.remove id s2.arrs in
        ({ e with it = DefineE (id, mut, e1') }, Some { s2 with vals; arrs })
      end
    | FuncE (x, sort, c, tbs, args, typs, body) ->
      let sanitized = invalidate_mutables s env.mutable_ids in
      let saved, s_body =
        List.fold_left (fun (saved, st) a ->
          let typ = a.note in
          let new_val, new_arr =
            if is_len_typ typ then
              None, Some { key = Some a.it; len = None }
            else
              Some (default_interval typ), None
          in
          let sv, st = rebind st a.it new_val new_arr in
          (sv :: saved, st)
        ) ([], sanitized) args
      in
      let env' = { env with exits = SM.empty } in
      let body', _ = walk_exp env' (Some s_body) body in
      let _ = saved in
      ({ e with it = FuncE (x, sort, c, tbs, args, typs, body') }, Some s)
    | SelfCallE (ts, e1, e2, e3, e4) ->
      let es', st1 = walk_exps env (Some s) [e1; e2; e3; e4] in
      begin match st1, es' with
      | None, _ -> (e, None)
      | Some s1, [e1'; e2'; e3'; e4'] ->
        let s2 = invalidate_mutables s1 env.mutable_ids in
        ({ e with it = SelfCallE (ts, e1', e2', e3', e4') }, Some s2)
      | _ -> assert false
      end
    | ActorE (ds, fs, system, t) ->
      let ds', st_ds, saves = walk_decs_with_saves env (Some s) ds in
      begin match st_ds with
      | None -> ({ e with it = ActorE (ds', fs, system, t) }, None)
      | Some s1 ->
        let system', st_sys = walk_system env (Some s1) system in
        begin match st_sys with
        | None -> ({ e with it = ActorE (ds', fs, system', t) }, None)
        | Some s2 ->
          ({ e with it = ActorE (ds', fs, system', t) }, Some (restore_all s2 saves))
        end
      end
    | NewObjE _ ->
      (e, Some s)
    | TryE (body, cases, cleanup) ->
      let body', st_body = walk_exp env (Some s) body in
      let base = invalidate_mutables s env.mutable_ids in
      let cases' = List.map (fun c -> walk_case env base c) cases in
      let st_cases =
        List.fold_left (fun acc (_, st_case) -> join_opt acc st_case) None cases'
      in
      let cases'' = List.map fst cases' in
      let st' =
        match cleanup with
        | None -> join_opt st_body st_cases
        | Some (id, _) ->
          let saved, s1 = rebind base id (Some { lo = Top; hi = Top }) None in
          ignore saved;
          let s2 = invalidate_mutables s1 env.mutable_ids in
          join_opt st_body (join_opt st_cases (Some s2))
      in
      ({ e with it = TryE (body', cases'', cleanup) }, st')

and walk_exps env st es =
  match st with
  | None -> (es, None)
  | Some _ ->
    let rec go st es =
      match es with
      | [] -> ([], st)
      | e :: rest ->
        let e', st1 = walk_exp env st e in
        begin match st1 with
        | None -> (e' :: rest, None)
        | Some _ ->
          let rest', st2 = go st1 rest in
          (e' :: rest', st2)
        end
    in
    go st es

and walk_lexp env st le =
  match st with
  | None -> (le, None)
  | Some s ->
    match le.it with
    | VarLE _ -> (le, Some s)
    | DotLE (e, n) ->
      let e', st1 = walk_exp env (Some s) e in
      ({ le with it = DotLE (e', n) }, st1)
    | IdxLE (e1, e2) ->
      let e1', st1 = walk_exp env (Some s) e1 in
      begin match st1 with
      | None -> ({ le with it = IdxLE (e1', e2) }, None)
      | Some s1 ->
        let e2', st2 = walk_exp env (Some s1) e2 in
        begin match st2 with
        | None -> ({ le with it = IdxLE (e1', e2') }, None)
        | Some s2 ->
          let it =
            if env.rewrite && can_elim s2 e1' e2' then IdxUnsafeLE (e1', e2')
            else IdxLE (e1', e2')
          in
          ({ le with it }, Some s2)
        end
      end
    | IdxUnsafeLE (e1, e2) ->
      let e1', st1 = walk_exp env (Some s) e1 in
      begin match st1 with
      | None -> ({ le with it = IdxUnsafeLE (e1', e2) }, None)
      | Some s1 ->
        let e2', st2 = walk_exp env (Some s1) e2 in
        ({ le with it = IdxUnsafeLE (e1', e2') }, st2)
      end

and apply_assign env state le rhs =
  match le.it with
  | VarLE id ->
    let typ = Type.as_immut le.note in
    if is_len_typ typ then
      let st = purge_key state id in
      let arr = make_arr_binding id (Some rhs) st in
      let vals = SM.remove id st.vals in
      let arrs = SM.add id arr st.arrs in
      { st with vals; arrs }
    else
      let st = purge_key state id in
      let iv =
        if is_nat_or_int typ then eval_interval st rhs
        else default_interval typ
      in
      let vals = SM.add id iv st.vals in
      let arrs = SM.remove id st.arrs in
      { st with vals; arrs }
  | DotLE _ -> invalidate_mutables state env.mutable_ids
  | IdxLE _ | IdxUnsafeLE _ -> state

and walk_dec env st d =
  match st with
  | None -> (d, None, [])
  | Some s ->
    match d.it with
    | LetD (p, e) ->
      let e', st1 = walk_exp env (Some s) e in
      begin match st1 with
      | None -> ({ d with it = LetD (p, e') }, None, [])
      | Some s1 ->
        let saved, s2 = bind_pat s1 p (Some e') in
        ({ d with it = LetD (p, e') }, Some s2, saved)
      end
    | VarD (id, typ, e) ->
      let e', st1 = walk_exp env (Some s) e in
      (if env.rewrite && is_nat_typ typ && e'.note.Note.compact_nat then
         env.nat_var_candidates := (id, e') :: !(env.nat_var_candidates));
      begin match st1 with
      | None -> ({ d with it = VarD (id, typ, e') }, None, [])
      | Some s1 ->
        let new_val, new_arr =
          if is_len_typ typ then
            None, Some (make_arr_binding id (Some e') s1)
          else
            let iv =
              if is_nat_or_int typ then eval_interval s1 e'
              else default_interval typ
            in
            Some iv, None
        in
        let saved, s2 = rebind s1 id new_val new_arr in
        ({ d with it = VarD (id, typ, e') }, Some s2, [saved])
      end

and walk_decs_with_saves env st ds =
  let rec go st ds acc_saved acc_ds =
    match ds with
    | [] -> (List.rev acc_ds, st, acc_saved)
    | d :: rest ->
      begin match st with
      | None -> (List.rev acc_ds @ (d :: rest), None, acc_saved)
      | Some _ ->
        let d', st1, saved = walk_dec env st d in
        begin match st1 with
        | None -> (List.rev (d' :: acc_ds) @ rest, None, acc_saved)
        | Some _ ->
          go st1 rest (saved @ acc_saved) (d' :: acc_ds)
        end
      end
  in
  go st ds [] []

and walk_block env s ds body =
  let ds', st_decs, saves = walk_decs_with_saves env (Some s) ds in
  match st_decs with
  | None -> (ds', body, None)
  | Some s1 ->
    let body', st_body = walk_exp env (Some s1) body in
    begin match st_body with
    | None -> (ds', body', None)
    | Some s2 -> (ds', body', Some (restore_all s2 saves))
    end

and walk_case env state c =
  let saved, s1 = bind_pat state c.it.pat None in
  let e', st1 = walk_exp env (Some s1) c.it.exp in
  let st2 =
    match st1 with
    | None -> None
    | Some s2 -> Some (restore_all s2 (List.rev saved))
  in
  ({ c with it = { c.it with exp = e' } }, st2)

and analyze_loop env s0 body =
  let env_an = { env with rewrite = false; exits = SM.empty } in
  let rec iterate fuel head =
    if fuel <= 0 then top_state head
    else
      let _, st_back = walk_exp env_an (Some head) body in
      let joined =
        match st_back with
        | None -> s0
        | Some sb -> join_state s0 sb
      in
      if state_equal joined head then head
      else if fuel > 3 then iterate (fuel - 1) joined
      else
        let widened = widen_state head joined in
        if state_equal widened head then head
        else iterate (fuel - 1) widened
  in
  iterate 10 s0

and walk_system env st { meta; preupgrade; postupgrade; heartbeat; timer; inspect; low_memory; stable_record; stable_type } =
  let es', st' =
    walk_exps env st [preupgrade; postupgrade; heartbeat; timer; inspect; low_memory; stable_record]
  in
  match es' with
  | [preupgrade; postupgrade; heartbeat; timer; inspect; low_memory; stable_record] ->
    ({ meta; preupgrade; postupgrade; heartbeat; timer; inspect; low_memory; stable_record; stable_type }, st')
  | _ -> assert false

let transform (cu, flavor) =
  let cu = Inline_blob.transform cu in
  let mutable_ids = collect_mutables cu in
  let unsafe_assigns = ref SS.empty in
  let nat_var_candidates = ref [] in
  let env = { mutable_ids; exits = SM.empty; rewrite = true;
              unsafe_assigns; nat_var_candidates } in
  let empty = { vals = SM.empty; arrs = SM.empty; exprs = SM.empty } in
  let walk_decs_top st ds =
    List.fold_left (fun (ds_acc, st) d ->
      match st with
      | None -> (ds_acc @ [d], None)
      | Some s ->
        let d', st1, _ = walk_dec env (Some s) d in
        (ds_acc @ [d'], st1)
    ) ([], st) ds
  in
  let cu' =
    match cu with
    | LibU (ds, e) ->
      let ds', st1 = walk_decs_top (Some empty) ds in
      begin match st1 with
      | None -> LibU (ds', e)
      | Some s1 -> LibU (ds', fst (walk_exp env (Some s1) e))
      end
    | ProgU ds ->
      let ds', _ = walk_decs_top (Some empty) ds in
      ProgU ds'
    | ActorU (args_opt, ds, fs, system, t) ->
      let st_args =
        List.fold_left (fun st a ->
          match st with
          | None -> None
          | Some s ->
            let new_val, new_arr =
              if is_len_typ a.note then
                None, Some { key = Some a.it; len = None }
              else Some (default_interval a.note), None
            in
            let _, s' = rebind s a.it new_val new_arr in
            Some s'
        ) (Some empty) (Option.value args_opt ~default:[])
      in
      let ds', st_ds = walk_decs_top st_args ds in
      begin match st_ds with
      | None -> ActorU (args_opt, ds', fs, system, t)
      | Some s1 ->
        let system', _ = walk_system env (Some s1) system in
        ActorU (args_opt, ds', fs, system', t)
      end
  in
  List.iter (fun (id, e) ->
    if not (SS.mem id !unsafe_assigns) then
      e.note <- { e.note with Note.raw_local = true }
  ) !nat_var_candidates;
  (cu', flavor)
