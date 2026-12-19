import DelayThreeCrossCalendar

open scoped BigOperators
namespace DelayThreeCross

open YuWeightedBurning

private theorem sum_odd_width (k : ℕ) :
    (∑ j ∈ Finset.range k, oddWidth j) = walkCapacity 3 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, walkCapacity_succ]
    rfl

private theorem total_with_unit_slots {q m : ℕ} (large : 2 ≤ q) (reserve : m ≤ 3) :
    (∑ j ∈ availableWindows (m ≤ ·) (3 * q - 1), oddWidth j) +
      oddWidth (3 * q - 1) + m = 3 * q ^ 2 := by
  let oldest := 3 * q - 1
  have hOld : oldest + 1 = 3 * q := by dsimp [oldest]; omega
  have hTotal : walkCapacity 3 (oldest + 1) = 3 * q ^ 2 := by
    rw [hOld]
    have formula := walkCapacity_identity (by decide : 0 < 3) (3 * q)
    have noRem : (3 * q) % 3 = 0 := by omega
    rw [noRem] at formula
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at formula
    have eq : (3 * q)^2 = 3 * (3 * q^2) := by ring
    rw [eq] at formula
    omega
  have removed : (Finset.range oldest).filter (fun j => ¬ m ≤ j) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Nat.not_le]
    constructor
    · exact And.right
    · intro hj
      exact ⟨by dsimp [oldest]; omega, hj⟩
  have units : (∑ j ∈ Finset.range m, oddWidth j) = m := by
    calc
      _ = ∑ _ ∈ Finset.range m, 1 := Finset.sum_congr rfl (fun j hj => by
        have h := Finset.mem_range.mp hj
        unfold oddWidth
        omega)
      _ = m := by simp
  have part := Finset.sum_filter_add_sum_filter_not (Finset.range oldest) (m ≤ ·) oddWidth
  rw [removed, units, sum_odd_width] at part
  change (∑ j ∈ availableWindows (m ≤ ·) oldest, oddWidth j) + m = _ at part
  rw [walkCapacity_succ] at hTotal
  change (∑ j ∈ availableWindows (m ≤ ·) oldest, oddWidth j) + oddWidth oldest + m = _
  change walkCapacity 3 oldest + oddWidth oldest = 3 * q ^ 2 at hTotal
  omega

/-- If an attached walk and at most four other vertices are the only vertices
outside a long walk, the attached walk can share the oldest source. -/
theorem multiple_square_with_attached_walk {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    (main attached : ℕ → V)
    (mainSteps : ∀ i, main i = main (i + 1) ∨ G.Adj (main i) (main (i + 1)))
    (shortSteps : ∀ i, attached i = attached (i + 1) ∨ G.Adj (attached i) (attached (i + 1)))
    (delays : ∀ v, w v ≤ 3)
    {q m length a d : ℕ} (large : 3 ≤ q) (reserve : m ≤ 3) (depth : d < q)
    (on_path : a < length) (link : G.Adj (main a) (attached 0))
    (counts : length + d + m = 3 * q ^ 2)
    (other : Fin m → V)
    (covers : ∀ v, (∃ i < length, main i = v) ∨ (∃ i < d, attached i = v) ∨ ∃ j, other j = v) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (3 * q) := by
  let oldest := 3 * q - 1
  have hOld : oldest + 1 = 3 * q := by dsimp [oldest]; omega
  have rad : oldest / 3 = q - 1 := by dsimp [oldest]; omega
  have room : d ≤ oldest / 3 := by omega
  have width : 2 ≤ 2 * (oldest / 3) - d := by omega
  let retained (j : ℕ) : Option V := if hj : j < m then some (other ⟨j,hj⟩) else none
  have total := total_with_unit_slots (m := m) (by omega : 2 ≤ q) reserve
  change (∑ j ∈ availableWindows (m ≤ ·) oldest, oddWidth j) + oddWidth oldest + m = _ at total
  have balance : length + d =
      (∑ j ∈ availableWindows (m ≤ ·) oldest, oddWidth j) + oddWidth oldest := by omega
  obtain ⟨S, preserved, mainActive, shortActive⟩ :=
    calendar_covers_cross_paths main attached mainSteps shortSteps delays
      (m ≤ ·) oldest (fun j hj _ => reserve.trans (by omega)) retained
      on_path link room width balance
  rw [← hOld]
  apply (completes_iff_legal_completes G w (oldest + 1)).mp
  refine ⟨S, fun v => ?_⟩
  rcases covers v with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, rfl⟩
  · exact mainActive i hi
  · exact shortActive i hi
  · have js : j.val < oldest := by have := j.isLt; dsimp [oldest]; omega
    have active : S (oldest - j.val) = some (other j) := by
      simpa [retained, j.isLt] using preserved j.val js (by have := j.isLt; omega)
    exact .source active (by omega)

end DelayThreeCross

#print axioms DelayThreeCross.multiple_square_with_attached_walk
