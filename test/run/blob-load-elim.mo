import Prim "mo:⛔";

let data : Blob = "\01\02\03\04\05\06\07\08";

func load32(b : Blob, i : Nat) : Nat32 {
  if i + 4 <= b.size() {
    Prim.blobLoadNat32(b, i)
  } else {
    0
  }
};

assert load32(data, 0) == 0x04030201;
assert load32(data, 4) == 0x08070605;
assert load32(data, 5) == 0;

func load8(b : Blob, i : Nat) : Nat8 {
  if i >= b.size() { return 0 };
  Prim.blobLoadNat8(b, i)
};

assert load8(data, 0) == 1;
assert load8(data, 7) == 8;
assert load8(data, 8) == 0;

func sum64(b : Blob) : Nat64 {
  var i = 0;
  var acc : Nat64 = 0;
  while i + 8 <= b.size() {
    acc +%= Prim.blobLoadNat64(b, i);
    i += 8
  };
  acc
};

assert sum64(data) == 0x0807060504030201;

func check16(b : Blob) : Bool {
  var i = 0;
  var ok = true;
  let expected : [Nat16] = [0x0201, 0x0403, 0x0605, 0x0807];
  while i + 2 <= b.size() {
    if Prim.blobLoadNat16(b, i) != expected[i / 2] { ok := false };
    i += 2
  };
  ok
};

assert check16(data);

func loadOPlusK(b : Blob, o : Nat, k : Nat) : Nat64 {
  assert (o + k + 8 <= b.size());
  Prim.blobLoadNat64(b, o + k)
};

assert loadOPlusK(data, 0, 0) == 0x0807060504030201;

func block8(b : Blob) : Nat64 {
  var o = 0;
  var acc : Nat64 = 0;
  while o + 64 <= b.size() {
    acc +%= Prim.blobLoadNat64(b, o);
    acc +%= Prim.blobLoadNat64(b, o + 8);
    o += 64
  };
  acc
};

let blockData : Blob = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
assert block8(blockData) == 0xC2C2C2C2C2C2C2C2;

func loopFrom(b : Blob, o : Nat) : Nat64 {
  assert (o <= b.size());
  var i = o;
  var acc : Nat64 = 0;
  while i + 8 <= b.size() {
    acc +%= Prim.blobLoadNat64(b, i);
    i += 8
  };
  acc
};

assert loopFrom(data, 0) == 0x0807060504030201;
assert loopFrom(data, 8) == 0;

let data16 : Blob = "\01\02\03\04\05\06\07\08\09\0A\0B\0C\0D\0E\0F\10";

// The constant offset of the index is folded into the load offset, so the
// address is computed as (base + o) with the same prefix as a load at o.
// CHECK-LABEL: func $load32At8
// CHECK: local.get $b
// CHECK: i64.load offset=9
// CHECK: i64.const 25
// CHECK: i64.add
// CHECK: local.get $o
// CHECK-NOT: i64.const 8
// CHECK: i32.load offset=8
func load32At8(b : Blob, o : Nat) : Nat32 {
  assert (o + 12 <= b.size());
  Prim.blobLoadNat32(b, o + 8)
};

assert load32At8(data16, 4) == 0x100F0E0D;

// CHECK-LABEL: func $load32At8Checked
// CHECK: i32.load offset=8
func load32At8Checked(b : Blob, o : Nat) : Nat32 {
  if o < 10 {
    Prim.blobLoadNat32(b, o + 8)
  } else {
    0
  }
};

assert load32At8Checked(data16, 4) == 0x100F0E0D;
assert load32At8Checked(data16, 20) == 0;
