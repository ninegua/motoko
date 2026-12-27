import Prim "mo:⛔";

assert Prim.arrayNat16ToBlobBE([]) == "";
assert Prim.arrayNat16ToBlobLE([]) == "";

let a16 : [Nat16] = [0x0000, 0x1234, 0xABCD, 0xFFFF];
let e16be : Blob = "\00\00\12\34\AB\CD\FF\FF";
let e16le : Blob = "\00\00\34\12\CD\AB\FF\FF";
assert Prim.arrayNat16ToBlobBE(a16) == e16be;
assert Prim.arrayNat16ToBlobLE(a16) == e16le;
assert Prim.arrayNat16ToBlobBE(a16).size() == 8;
assert Prim.arrayNat16ToBlobLE(a16).size() == 8;

let a32 : [Nat32] = [0x00000000, 0x11223344, 0x89ABCDEF, 0xFFFFFFFF];
let e32be : Blob = "\00\00\00\00\11\22\33\44\89\AB\CD\EF\FF\FF\FF\FF";
let e32le : Blob = "\00\00\00\00\44\33\22\11\EF\CD\AB\89\FF\FF\FF\FF";
assert Prim.arrayNat32ToBlobBE(a32) == e32be;
assert Prim.arrayNat32ToBlobLE(a32) == e32le;
assert Prim.arrayNat32ToBlobBE(a32).size() == 16;
assert Prim.arrayNat32ToBlobLE(a32).size() == 16;

let a64 : [Nat64] = [
  0x0000000000000000,
  0x0102030405060708,
  0x1122334455667788,
  0xFFFFFFFFFFFFFFFF
];
let e64be : Blob = "\00\00\00\00\00\00\00\00\01\02\03\04\05\06\07\08\11\22\33\44\55\66\77\88\FF\FF\FF\FF\FF\FF\FF\FF";
let e64le : Blob = "\00\00\00\00\00\00\00\00\08\07\06\05\04\03\02\01\88\77\66\55\44\33\22\11\FF\FF\FF\FF\FF\FF\FF\FF";
assert Prim.arrayNat64ToBlobBE(a64) == e64be;
assert Prim.arrayNat64ToBlobLE(a64) == e64le;
assert Prim.arrayNat64ToBlobBE(a64).size() == 32;
assert Prim.arrayNat64ToBlobLE(a64).size() == 32;

// Exercise dynamically generated arrays and both compact (tagged) and boxed Nat64s.
func dynamic64(x : Nat64) : [Nat64] =
  Prim.Array_tabulate<Nat64>(3, func(i : Nat) : Nat64 {
    if i == 0 { 0x0102030405060708 } else if i == 1 { x } else { 0xFFFFFFFFFFFFFFFF }
  });

let e64dynbe : Blob = "\01\02\03\04\05\06\07\08\11\22\33\44\55\66\77\88\FF\FF\FF\FF\FF\FF\FF\FF";
let e64dynle : Blob = "\08\07\06\05\04\03\02\01\88\77\66\55\44\33\22\11\FF\FF\FF\FF\FF\FF\FF\FF";
assert Prim.arrayNat64ToBlobBE(dynamic64(0x1122334455667788)) == e64dynbe;
assert Prim.arrayNat64ToBlobLE(dynamic64(0x1122334455667788)) == e64dynle;

func dynamic32(x : Nat32) : [Nat32] =
  Prim.Array_tabulate<Nat32>(2, func(i : Nat) : Nat32 {
    if i == 0 { x } else { 0x89ABCDEF }
  });

let e32dynbe : Blob = "\11\22\33\44\89\AB\CD\EF";
let e32dynle : Blob = "\44\33\22\11\EF\CD\AB\89";
assert Prim.arrayNat32ToBlobBE(dynamic32(0x11223344)) == e32dynbe;
assert Prim.arrayNat32ToBlobLE(dynamic32(0x11223344)) == e32dynle;

func dynamic16(x : Nat16) : [Nat16] =
  Prim.Array_tabulate<Nat16>(2, func(i : Nat) : Nat16 {
    if i == 0 { x } else { 0xABCD }
  });

let e16dynbe : Blob = "\12\34\AB\CD";
let e16dynle : Blob = "\34\12\CD\AB";
assert Prim.arrayNat16ToBlobBE(dynamic16(0x1234)) == e16dynbe;
assert Prim.arrayNat16ToBlobLE(dynamic16(0x1234)) == e16dynle;

// Small literal arrays are converted without a loop.
// CHECK-LABEL: func $lit8
// CHECK-NOT: loop
// CHECK: i64.store8
// CHECK: i64.store8 offset=7
// CHECK-NOT: loop
// CHECK: local.get $blob
func lit8() : Blob {
  Prim.arrayToBlob([1, 2, 3, 4, 5, 6, 7, 8])
};

assert lit8() == "\01\02\03\04\05\06\07\08";

// CHECK-LABEL: func $lit32
// CHECK-NOT: loop
// CHECK: i64.store8
// CHECK: i64.store8 offset=7
// CHECK-NOT: loop
// CHECK: local.get $blob
func lit32() : Blob {
  Prim.arrayNat32ToBlobBE([0x11223344, 0x55667788])
};

assert lit32() == "\11\22\33\44\55\66\77\88";

// Runtime element expressions are still evaluated left-to-right.
var calls = 0;
func tick(x : Nat8) : Nat8 {
  calls += 1;
  x
};

let ticked = Prim.arrayToBlob([tick(10), tick(20), tick(30)]);
assert calls == 3;
assert ticked == "\0A\14\1E";

let big = Prim.arrayToBlob([1, 2, 3, 4, 5, 6, 7, 8, 9]);
assert big == "\01\02\03\04\05\06\07\08\09";
