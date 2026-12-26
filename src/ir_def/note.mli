open Mo_types

type t = {
  typ : Type.typ;
  eff : Type.eff;
  const : bool;
  compact_nat : bool;
  raw_local : bool;
  check_run : int;
}

val def : t

