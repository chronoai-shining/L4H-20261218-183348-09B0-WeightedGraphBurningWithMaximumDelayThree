import Mathlib

namespace YuWeightedBurning

/-- Number of walk positions that the available uniform-delay balls can cover. -/
def walkCapacity (W k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (2 * (j / W) + 1)

theorem walkCapacity_succ (W k : ℕ) :
    walkCapacity W (k + 1) = walkCapacity W k + (2 * (k / W) + 1) := by
  exact Finset.sum_range_succ _ _

/-- The exact excess over the quadratic capacity comes from the final partial block. -/
theorem walkCapacity_identity {W : ℕ} (positive : 0 < W) (k : ℕ) :
    W * walkCapacity W k + (k % W)^2 = k^2 + W * (k % W) := by
  induction k with
  | zero => simp [walkCapacity]
  | succ k ih =>
    have decomp := Nat.div_add_mod k W
    have rem_lt := Nat.mod_lt k positive
    rw [walkCapacity_succ]
    have hnext : (k + 1) % W = (k % W + 1) % W :=
      (Nat.mod_add_mod k W 1).symm
    by_cases next_lt : k % W + 1 < W
    · rw [hnext, Nat.mod_eq_of_lt next_lt]
      nlinarith
    · have at_end : k % W + 1 = W := by omega
      rw [hnext, at_end, Nat.mod_self]
      have product := congrArg (W * ·) at_end
      have square := congrArg (fun z : ℕ => z * (k % W)) at_end
      nlinarith

theorem sq_le_weighted_walkCapacity {W : ℕ} (positive : 0 < W) (k : ℕ) :
    k^2 ≤ W * walkCapacity W k := by
  have compare := Nat.mul_le_mul_right (k % W) (Nat.mod_lt k positive).le
  nlinarith [walkCapacity_identity positive k]

end YuWeightedBurning

#print axioms YuWeightedBurning.walkCapacity_identity
#print axioms YuWeightedBurning.sq_le_weighted_walkCapacity
