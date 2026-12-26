import Prim "mo:⛔";

// The loop index and bound are proven to fit in a machine word and are
// compiled as untagged i64 values (like Nat64).
// CHECK-LABEL: func $sumBlocks
// CHECK: i64.div_u
// CHECK: i64.mul
// CHECK: i64.le_u
// CHECK: loop
// CHECK: i64.const 64
// CHECK-NEXT: i64.add
// CHECK-NEXT: local.get $full
// CHECK-NEXT: i64.le_u
// CHECK-NOT: i64.shr_s
// CHECK-NOT: i64.ctz
// CHECK-NOT: call $B_add
// CHECK: i64.const 4611686018427387904
func sumBlocks(data : Blob) : Nat64 {
  let full : Nat = data.size() / 64 * 64;
  assert (full <= data.size());
  var o : Nat = 0;
  var acc : Nat64 = 0;
  while o + 64 <= full {
    acc +%= Prim.blobLoadNat64(data, o);
    acc +%= Prim.blobLoadNat64(data, o + 8);
    o += 64
  };
  acc
};

let data : Blob = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
let chunk = Prim.blobLoadNat64(data, 0);
assert sumBlocks(data) == chunk +% chunk +% chunk +% chunk;
assert sumBlocks("") == 0;
assert sumBlocks("abcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijk") == 0;

func noop() : Nat64 { 0 };

// CHECK-LABEL: func $sumBlocksWithCall
// CHECK: loop
// CHECK: i64.const 64
// CHECK-NEXT: i64.add
// CHECK-NOT: call $B_add
// CHECK: i64.const 4611686018427387904
func sumBlocksWithCall(data : Blob) : Nat64 {
  let full : Nat = data.size() / 64 * 64;
  assert (full <= data.size());
  var o : Nat = 0;
  var acc : Nat64 = 0;
  while o + 64 <= full {
    acc +%= noop();
    acc +%= Prim.blobLoadNat64(data, o);
    acc +%= Prim.blobLoadNat64(data, o + 8);
    o += 64
  };
  acc
};

assert sumBlocksWithCall(data) == chunk +% chunk +% chunk +% chunk;
