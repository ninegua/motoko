import Prim "mo:⛔";

func eqRange(a : [var Nat], off : Nat, expected : [Nat]) : Bool {
  if a.size() < off + expected.size() {
    return false
  };
  var i = 0;
  while i < expected.size() {
    if a[off + i] != expected[i] {
      return false
    };
    i += 1
  };
  true
};

let imm = [10, 20, 30, 40, 50];

// Source-first, immutable source to mutable destination.
let dst = Prim.Array_init<Nat>(5, 0);
Prim.arrayCopy(imm, 1, dst, 0, 3);
assert eqRange(dst, 0, [20, 30, 40, 0, 0]);

// Explicit type argument and overwriting an existing range.
Prim.arrayCopy<Nat>(imm, 0, dst, 2, 3);
assert eqRange(dst, 0, [20, 30, 10, 20, 30]);

// Destination-first convention.
let dst2 = Prim.Array_init<Nat>(5, 0);
Prim.arrayCopy(dst2, 1, imm, 2, 2);
assert eqRange(dst2, 0, [0, 30, 40, 0, 0]);

// Arrays-first convention.
let dst3 = Prim.Array_init<Nat>(5, 0);
Prim.arrayCopy(imm, dst3, 2, 1, 2);
assert eqRange(dst3, 0, [0, 30, 40, 0, 0]);

// Mutable source and destination.
let srcMut = Prim.Array_init<Nat>(5, 0);
srcMut[0] := 1;
srcMut[1] := 2;
srcMut[2] := 3;
srcMut[3] := 4;
srcMut[4] := 5;
let dstMut = Prim.Array_init<Nat>(5, 9);
Prim.arrayCopy(srcMut, 1, dstMut, 1, 3);
assert eqRange(dstMut, 0, [9, 2, 3, 4, 9]);

// Overlapping ranges: copy toward higher indices.
let ov1 = Prim.Array_init<Nat>(5, 0);
ov1[0] := 1;
ov1[1] := 2;
ov1[2] := 3;
ov1[3] := 4;
ov1[4] := 5;
Prim.arrayCopy(ov1, 0, ov1, 1, 4);
assert eqRange(ov1, 0, [1, 1, 2, 3, 4]);

// Overlapping ranges: copy toward lower indices.
let ov2 = Prim.Array_init<Nat>(5, 0);
ov2[0] := 1;
ov2[1] := 2;
ov2[2] := 3;
ov2[3] := 4;
ov2[4] := 5;
Prim.arrayCopy(ov2, 1, ov2, 0, 4);
assert eqRange(ov2, 0, [2, 3, 4, 5, 5]);

// Zero-length copy at the ends of the arrays.
Prim.arrayCopy(imm, 5, dst3, 5, 0);
assert eqRange(dst3, 0, [0, 30, 40, 0, 0]);
Prim.arrayCopy(imm, 0, dst3, 0, 0);
assert eqRange(dst3, 0, [0, 30, 40, 0, 0]);

// Pointer elements, exercising GC barriers and overlap.
let texts = ["a", "b", "c", "d"];
let textDst = Prim.Array_init<Text>(4, "");
Prim.arrayCopy(texts, 0, textDst, 0, 4);
Prim.arrayCopy(textDst, 0, textDst, 1, 3);
assert textDst[0] == "a";
assert textDst[1] == "a";
assert textDst[2] == "b";
assert textDst[3] == "c";
