import ThreePathCapacity

namespace YuWeightedBurning

private def slotTotals : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0, 0)]
  | k + 1 => (slotTotals k).flatMap fun (a, b, c) =>
      [(a + delayThreeWidth k, b, c), (a, b + delayThreeWidth k, c),
        (a, b, c + delayThreeWidth k)]

private theorem slots_of_mem {k a b c : ℕ} (h : (a, b, c) ∈ slotTotals k) :
    ThreePathSlots k a b c := by
  induction k generalizing a b c with
  | zero =>
    simp [slotTotals] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .zero
  | succ k ih =>
    obtain ⟨⟨x, y, z⟩, prior, next⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at next
    rcases next with equal | equal | equal
    · cases equal
      exact .left (ih prior)
    · cases equal
      exact .middle (ih prior)
    · cases equal
      exact .right (ih prior)

private def checkFits (k a b c : ℕ) : Bool :=
  (slotTotals k).any fun (x, y, z) => a ≤ x && b ≤ y && c ≤ z

private theorem checkFits_sound {k a b c : ℕ} (h : checkFits k a b c = true) :
    ThreePathFits k a b c := by
  obtain ⟨⟨x, y, z⟩, member, checks⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  exact ⟨x, y, z, slots_of_mem member, checks.1.1, checks.1.2, checks.2⟩

private def needsSpecialCase (n i j : ℕ) : Bool := n == 12 && i % 3 == 2 && j % 3 == 2

private def checkTrims (k n : ℕ) : Bool :=
  (List.range (n + 2)).all fun i =>
    (List.range (n + 2)).all fun j =>
      !(decide (i < j)) || needsSpecialCase n i j || checkFits k i (j-i-1) (n+1-j)

private def maxOrder (k : ℕ) : ℕ := min 12 (k^2 / 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 25000000 in
private theorem checkedTrims :
    ∀ k : Fin 7, (List.range (maxOrder k + 1)).all (checkTrims k) = true := by
  decide

theorem small_trims_fit {k n i j : ℕ} (hk : k ≤ 6) (hn : n ≤ 12)
    (hcapacity : 3 * n ≤ k^2) (hij : i < j) (hj : j < n + 2)
    (good : n ≠ 12 ∨ i % 3 ≠ 2 ∨ j % 3 ≠ 2) :
    ThreePathFits k i (j-i-1) (n+1-j) := by
  have inRange : n < maxOrder k + 1 := by
    unfold maxOrder
    omega
  have checked := List.all_eq_true.mp (checkedTrims ⟨k, by omega⟩) n
    (List.mem_range.mpr inRange)
  have outer := List.all_eq_true.mp checked i (List.mem_range.mpr (by omega))
  have inner := List.all_eq_true.mp outer j (List.mem_range.mpr hj)
  have normal : needsSpecialCase n i j = false := by
    rcases good with h | h | h <;> simp [needsSpecialCase, h]
  exact checkFits_sound (by simpa [normal, hij] using inner)

end YuWeightedBurning

#print axioms YuWeightedBurning.small_trims_fit
