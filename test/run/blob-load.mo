import Prim "mo:⛔";

let b : Blob = "\01\23\45\67\89\AB\CD\EF";

assert Prim.blobLoadNat8(b, 0) == 0x01;
assert Prim.blobLoadNat8(b, 1) == 0x23;
assert Prim.blobLoadNat8(b, 7) == 0xEF;

assert Prim.blobLoadNat16(b, 0) == 0x2301;
assert Prim.blobLoadNat16(b, 1) == 0x4523;
assert Prim.blobLoadNat16(b, 6) == 0xEFCD;

assert Prim.blobLoadNat32(b, 0) == 0x67452301;
assert Prim.blobLoadNat32(b, 1) == 0x89674523;
assert Prim.blobLoadNat32(b, 4) == 0xEFCDAB89;

assert Prim.blobLoadNat64(b, 0) == 0xEFCDAB8967452301;

let two : Nat = 2;
assert Prim.blobLoadNat8(b, two) == 0x45;
assert Prim.blobLoadNat16(b, two) == 0x6745;
assert Prim.blobLoadNat32(b, two) == 0xAB896745;
let zero : Nat = 0;
assert Prim.blobLoadNat64(b, zero) == 0xEFCDAB8967452301;
