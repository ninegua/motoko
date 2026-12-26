open Mo_types

type t = {
  typ : Type.typ;
  eff : Type.eff;
  const : bool;
  compact_nat : bool;
  check_run : int;
}

let def : t = {
  typ = Type.Pre;
  eff = Type.Triv;
  const = false;
  compact_nat = false;
  check_run = 0;
}

