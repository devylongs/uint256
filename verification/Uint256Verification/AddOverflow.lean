import Lean

namespace Uint256Verification

abbrev wordBase : Nat := 2 ^ 64
abbrev limit : Nat := 2 ^ 256
abbrev Word := Fin wordBase

/-- The four words of a Go uint256.Int, ordered from least to most significant. -/
structure Limbs where
  w0 : Word
  w1 : Word
  w2 : Word
  w3 : Word

def Limbs.value (x : Limbs) : Nat :=
  x.w0.val + wordBase * x.w1.val + wordBase ^ 2 * x.w2.val + wordBase ^ 3 * x.w3.val

private theorem Limbs.value_lt_limit (x : Limbs) : x.value < limit := by
  have h0 := x.w0.isLt
  have h1 := x.w1.isLt
  have h2 := x.w2.isLt
  have h3 := x.w3.isLt
  unfold Limbs.value
  simp only [wordBase, limit, Nat.reducePow] at *
  omega

/-- Arithmetic semantics of Go's bits.Add64 for a one-bit carry. -/
def add64 (x y : Word) (carry : Bool) : Word × Bool :=
  let total := x.val + y.val + carry.toNat
  (⟨total % wordBase, Nat.mod_lt _ (by decide)⟩, decide (wordBase ≤ total))

private theorem add64_exact (x y : Word) (carry : Bool) :
    (add64 x y carry).1.val + wordBase * (add64 x y carry).2.toNat =
      x.val + y.val + carry.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hc : carry.toNat ≤ 1 := by cases carry <;> decide
  unfold add64
  dsimp
  by_cases h : wordBase ≤ x.val + y.val + carry.toNat
  · simp only [h, decide_true, Bool.toNat_true, Nat.mul_one]
    simp only [wordBase, Nat.reducePow] at *
    omega
  · simp only [h, decide_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)

/-- One output word per bits.Add64 call, in the order used by Go's AddOverflow. -/
def addOverflow (x y : Limbs) : Limbs × Bool :=
  let (w0, c0) := add64 x.w0 y.w0 false
  let (w1, c1) := add64 x.w1 y.w1 c0
  let (w2, c2) := add64 x.w2 y.w2 c1
  let (w3, c3) := add64 x.w3 y.w3 c2
  (⟨w0, w1, w2, w3⟩, c3)

theorem addOverflow_exact (x y : Limbs) :
    x.value + y.value =
      (addOverflow x y).1.value + limit * (addOverflow x y).2.toNat := by
  -- Weight each word equation by its place value. Internal carries cancel.
  have h0 := add64_exact x.w0 y.w0 false
  have h1 := add64_exact x.w1 y.w1 (add64 x.w0 y.w0 false).2
  have h2 := add64_exact x.w2 y.w2 (add64 x.w1 y.w1 (add64 x.w0 y.w0 false).2).2
  have h3 := add64_exact x.w3 y.w3
    (add64 x.w2 y.w2 (add64 x.w1 y.w1 (add64 x.w0 y.w0 false).2).2).2
  simp only [addOverflow, Limbs.value, Bool.toNat_false, Nat.add_zero] at *
  simp only [wordBase, limit, Nat.reducePow] at *
  omega

/-- The wrapped result and overflow flag agree with the exact sum for every input. -/
theorem addOverflow_correct (x y : Limbs) :
    (addOverflow x y).1.value = (x.value + y.value) % limit ∧
      ((addOverflow x y).2 = true ↔ limit ≤ x.value + y.value) := by
  have hExact := addOverflow_exact x y
  have hBound := Limbs.value_lt_limit (addOverflow x y).1
  constructor
  · rw [hExact, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hBound]
  · cases hCarry : (addOverflow x y).2 <;> simp [hCarry] at * <;> omega

end Uint256Verification
