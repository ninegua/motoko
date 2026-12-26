open Mo_types

type t = {
  typ : Type.typ;
  eff : Type.eff;
  const : bool;
  compact_nat : bool;
  raw_local : bool;
  check_run : int;
}

let def : t = {
  typ = Type.Pre;
  eff = Type.Triv;
  const = false;
  compact_nat = false;
  raw_local = false;
  check_run = 0;
}

