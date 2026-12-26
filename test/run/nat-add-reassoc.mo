// Canonicalize Nat addition so constant terms come last.

// CHECK-LABEL: func $compactReassoc
// CHECK: local.get $a
// CHECK-NEXT: local.get $b
// CHECK-NEXT: i64.add
// CHECK-NEXT: i64.const 64
// CHECK-NEXT: i64.add
func compactReassoc() : Nat {
  var a : Nat = 1;
  var b : Nat = 2;
  a + (b + 64)
};

assert compactReassoc() == 67;

// CHECK-LABEL: func $genericReassoc
// CHECK: local.get $a
// CHECK-NEXT: local.get $b
// CHECK-NEXT: call $B_add
// CHECK-NEXT: i64.const 258
// CHECK-NEXT: call $B_add
func genericReassoc(a : Nat, b : Nat) : Nat {
  a + (b + 64)
};

assert genericReassoc(1, 2) == 67;
assert genericReassoc(100000000000000000000, 200000000000000000000) == 300000000000000000064;

func nested(a : Nat, b : Nat) : Nat {
  a + (b + (5 + 6))
};

assert nested(1, 2) == 14;
assert nested(100000000000000000000, 200000000000000000000) == 300000000000000000011;

assert compactReassoc() + (genericReassoc(3, 4) + 5) == 67 + 71 + 5;
assert (compactReassoc() + 10) + (genericReassoc(3, 4) + 5) == 67 + 10 + 71 + 5;
