import WalkCapacity

namespace YuWeightedBurning

private theorem slots_le_walkCapacity (W k : ℕ) : k ≤ walkCapacity W k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [walkCapacity_succ]
    omega

/-- Partition the available intervals between two segments with a gap of arbitrary length. -/
theorem exists_split_centers (W : ℕ) (hW : 2 ≤ W) (k start left gap right : ℕ)
    (total : left + right = walkCapacity W k) :
    ∃ center : ℕ → ℕ, ∀ i,
      (start ≤ i ∧ i < start + left) ∨
        (start + left + gap ≤ i ∧ i < start + left + gap + right) →
      ∃ j < k, i ≤ center j + j / W ∧ center j ≤ i + j / W := by
  induction k generalizing start left right with
  | zero =>
    simp [walkCapacity] at total
    obtain ⟨rfl, rfl⟩ := total
    exact ⟨fun _ => 0, fun i hi => by omega⟩
  | succ k ih =>
    rw [walkCapacity_succ] at total
    let radius := k / W
    let width := 2 * radius + 1
    change left + right = walkCapacity W k + width at total
    have hwidth : width ≤ walkCapacity W k + 1 := by
      have hrad : radius * 2 ≤ k :=
        (Nat.mul_le_mul_left radius hW).trans (Nat.div_mul_le_self k W)
      have := slots_le_walkCapacity W k
      dsimp [width]
      omega
    by_cases takeLeft : width ≤ left
    · obtain ⟨center, covers⟩ :=
        ih (start + width) (left - width) right (by omega)
      refine ⟨fun j => if j = k then start + radius else center j, fun i hi => ?_⟩
      by_cases first : i < start + width
      · refine ⟨k, Nat.lt_succ_self k, ?_⟩
        simp only [ite_true]
        change i ≤ start + radius + radius ∧ start + radius ≤ i + radius
        dsimp [width] at first
        omega
      · obtain ⟨j, hj, bound⟩ := covers i (by omega)
        exact ⟨j, hj.trans (Nat.lt_succ_self k), by simpa [Nat.ne_of_lt hj] using bound⟩
    · have takeRight : width ≤ right := by omega
      let last := start + left + gap + (right - width)
      obtain ⟨center, covers⟩ := ih start left (right - width) (by omega)
      refine ⟨fun j => if j = k then last + radius else center j, fun i hi => ?_⟩
      by_cases final : last ≤ i
      · refine ⟨k, Nat.lt_succ_self k, ?_⟩
        simp only [ite_true]
        change i ≤ last + radius + radius ∧ last + radius ≤ i + radius
        dsimp [last, width] at *
        omega
      · obtain ⟨j, hj, bound⟩ := covers i (by dsimp [last] at final; omega)
        exact ⟨j, hj.trans (Nat.lt_succ_self k), by simpa [Nat.ne_of_lt hj] using bound⟩

end YuWeightedBurning

#print axioms YuWeightedBurning.exists_split_centers
