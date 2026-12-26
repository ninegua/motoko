import Prim "mo:⛔";
let a = [1, 2, 3];
let b = Prim.Array_init<Nat>(3, 0);
Prim.arrayCopy(a, 2, b, 0, 2)
