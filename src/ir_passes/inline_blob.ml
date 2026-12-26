open Ir_def
open Mo_types
open Ir
open Type

(* Recognize simple functions that wrap a blobLoadNat primitive, and replace
   calls to them with the primitive itself before bounds-check elimination.
   The public Prim.blobLoadNat* functions are such wrappers; exposing the
   primitive at the call site lets the bounds pass relate the offset to the
   blob's length. *)

module SM = Map.Make(String)

type value =
  | PrimWrapper of string * string list
  | ModuleValue of value SM.t

type env = value SM.t

let is_blob_load = function
  | "blobLoadNat8" | "blobLoadNat16"
  | "blobLoadNat32" | "blobLoadNat64" -> true
  | _ -> false

let rec pat_ids (p : pat) acc =
  match p.it with
  | WildP | LitP _ -> acc
  | VarP id -> id :: acc
  | TupP ps -> List.fold_left (fun acc p -> pat_ids p acc) acc ps
  | ObjP pfs ->
    List.fold_left (fun acc (pf : pat_field) -> pat_ids pf.it.pat acc) acc pfs
  | OptP p | TagP (_, p) -> pat_ids p acc
  | AltP (p1, p2) | AndP (p1, p2) -> pat_ids p2 (pat_ids p1 acc)

let remove_ids env ids =
  List.fold_left (fun env id -> SM.remove id env) env ids

let wrapper_info (e : exp) =
  match e.it with
  | FuncE (_, Local, Returns, [], args, _, body) ->
    begin match body.it with
    | PrimE (OtherPrim p, prim_args) when is_blob_load p ->
      let arg_ids = List.map (fun (a : arg) -> a.it) args in
      let prim_ids =
        List.map (fun (a : exp) ->
          match a.it with
          | VarE (_, id) -> Some id
          | _ -> None
        ) prim_args
      in
      if List.length arg_ids = List.length prim_ids &&
         List.for_all2 (fun a id -> id = Some a) arg_ids prim_ids
      then Some (PrimWrapper (p, arg_ids))
      else None
    | _ -> None
    end
  | _ -> None

let module_value env fields =
  let fields =
    List.fold_left (fun acc (field : Ir.field) ->
      match SM.find_opt field.it.var env with
      | Some value -> SM.add field.it.name value acc
      | None -> acc
    ) SM.empty fields
  in
  Some (ModuleValue fields)

let rec exp env e =
  match e.it with
  | VarE (Const, id) as it ->
    let v = SM.find_opt id env in
    ({ e with it }, v)
  | VarE _ | LitE _ ->
    (e, None)
  | PrimE (DotPrim lab, [e1]) ->
    let e1', v1 = exp env e1 in
    let v =
      match v1 with
      | Some (ModuleValue fields) -> SM.find_opt lab fields
      | _ -> None
    in
    ({ e with it = PrimE (DotPrim lab, [e1']) }, v)
  | PrimE (CallPrim typs, [e1; e2]) ->
    let e1', v1 = exp env e1 in
    let e2', _ = exp env e2 in
    begin match typs, v1 with
    | [], Some (PrimWrapper (p, params)) when is_blob_load p ->
      let n = List.length params in
      let actuals =
        match n, e2'.it with
        | 0, PrimE (TupPrim, []) -> Some []
        | 1, _ -> Some [e2']
        | _, PrimE (TupPrim, es) when List.length es = n -> Some es
        | _ -> None
      in
      begin match actuals with
      | Some args -> ({ e with it = PrimE (OtherPrim p, args) }, None)
      | None ->
        ({ e with it = PrimE (CallPrim typs, [e1'; e2']) }, None)
      end
    | _ ->
      ({ e with it = PrimE (CallPrim typs, [e1'; e2']) }, None)
    end
  | PrimE (p, es) ->
    let es', vs = List.split (List.map (exp env) es) in
    let v =
      match p, vs with
      | CastPrim _, [v] -> v
      | _ -> None
    in
    ({ e with it = PrimE (p, es') }, v)
  | AssignE (le, e2) ->
    let le' = lexp env le in
    let e2', _ = exp env e2 in
    ({ e with it = AssignE (le', e2') }, None)
  | BlockE (ds, body) ->
    let ds', env' = decs env ds in
    let body', v = exp env' body in
    ({ e with it = BlockE (ds', body') }, v)
  | IfE (e1, e2, e3) ->
    let e1', _ = exp env e1 in
    let e2', _ = exp env e2 in
    let e3', _ = exp env e3 in
    ({ e with it = IfE (e1', e2', e3') }, None)
  | SwitchE (e1, cs) ->
    let e1', _ = exp env e1 in
    let cs' = List.map (case env) cs in
    ({ e with it = SwitchE (e1', cs') }, None)
  | LoopE e1 ->
    let e1', _ = exp env e1 in
    ({ e with it = LoopE e1' }, None)
  | LabelE (id, t, e1) ->
    let e1', _ = exp env e1 in
    ({ e with it = LabelE (id, t, e1') }, None)
  | AsyncE (sort, tb, e1, t) ->
    let e1', _ = exp env e1 in
    ({ e with it = AsyncE (sort, tb, e1', t) }, None)
  | DeclareE (id, t, e1) ->
    let e1', _ = exp (SM.remove id env) e1 in
    ({ e with it = DeclareE (id, t, e1') }, None)
  | DefineE (id, mut, e1) ->
    let e1', _ = exp env e1 in
    ({ e with it = DefineE (id, mut, e1') }, None)
  | FuncE (name, sort, control, tbs, args, tys, body) ->
    let env_body =
      List.fold_left (fun env (a : arg) -> SM.remove a.it env) env args
    in
    let body', _ = exp env_body body in
    let e' = { e with it = FuncE (name, sort, control, tbs, args, tys, body') } in
    (e', wrapper_info e')
  | SelfCallE (ts, e1, e2, e3, e4) ->
    let es', _ = List.split (List.map (exp env) [e1; e2; e3; e4]) in
    begin match es' with
    | [e1'; e2'; e3'; e4'] ->
      ({ e with it = SelfCallE (ts, e1', e2', e3', e4') }, None)
    | _ -> assert false
    end
  | ActorE (ds, fs, sys, t) ->
    let ds', env' = decs env ds in
    let system'' = system_exp env' sys in
    ({ e with it = ActorE (ds', fs, system'', t) }, None)
  | NewObjE (sort, fields, t) ->
    let v =
      match sort with
      | Type.Module -> module_value env fields
      | _ -> None
    in
    (e, v)
  | TryE (body, cs, cleanup) ->
    let body', _ = exp env body in
    let cs' = List.map (case env) cs in
    let cleanup' =
      match cleanup with
      | None -> None
      | Some (id, t) -> Some (id, t)
    in
    ({ e with it = TryE (body', cs', cleanup') }, None)

and lexp env le =
  match le.it with
  | VarLE _ -> le
  | DotLE (e, lab) ->
    let e', _ = exp env e in
    { le with it = DotLE (e', lab) }
  | IdxLE (e1, e2) ->
    let e1', _ = exp env e1 in
    let e2', _ = exp env e2 in
    { le with it = IdxLE (e1', e2') }
  | IdxUnsafeLE (e1, e2) ->
    let e1', _ = exp env e1 in
    let e2', _ = exp env e2 in
    { le with it = IdxUnsafeLE (e1', e2') }

and case env c =
  let env' = remove_ids env (pat_ids c.it.pat []) in
  let e', _ = exp env' c.it.exp in
  { c with it = { c.it with exp = e' } }

and decs env ds =
  let ds', env =
    List.fold_left (fun (ds, env) d ->
      match d.it with
      | LetD (p, rhs) ->
        let rhs', rv = exp env rhs in
        let env = remove_ids env (pat_ids p []) in
        let env =
          match p.it, rv with
          | VarP id, Some v -> SM.add id v env
          | _ -> env
        in
        ({ d with it = LetD (p, rhs') } :: ds, env)
      | VarD (id, t, rhs) ->
        let rhs', _ = exp env rhs in
        let env = SM.remove id env in
        ({ d with it = VarD (id, t, rhs') } :: ds, env)
    ) ([], env) ds
  in
  (List.rev ds', env)

and system_exp env (sys : Ir.system) =
  let exp_ e = fst (exp env e) in
  {
    sys with
    preupgrade = exp_ sys.preupgrade;
    postupgrade = exp_ sys.postupgrade;
    heartbeat = exp_ sys.heartbeat;
    timer = exp_ sys.timer;
    inspect = exp_ sys.inspect;
    low_memory = exp_ sys.low_memory;
    stable_record = exp_ sys.stable_record;
  }

let transform (cu : comp_unit) : comp_unit =
  match cu with
  | LibU (ds, e) ->
    let ds', env = decs SM.empty ds in
    let e', _ = exp env e in
    LibU (ds', e')
  | ProgU ds ->
    let ds', _ = decs SM.empty ds in
    ProgU ds'
  | ActorU (args_opt, ds, fs, sys, t) ->
    let env =
      List.fold_left (fun env (a : arg) -> SM.remove a.it env) SM.empty
        (Option.value args_opt ~default:[])
    in
    let ds', env = decs env ds in
    let sys' = system_exp env sys in
    ActorU (args_opt, ds', fs, sys', t)
