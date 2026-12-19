import Mathlib.Tactic

open scoped BigOperators

namespace DelayThreeCross

def availableWindows (take : ℕ → Prop) [DecidablePred take] (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter take

/-- If each width starts no more than one past the previously covered
intervals, every leftWindows length can be rounded down within the specified slack. -/
theorem round_capacity_down (take : ℕ → Prop) [DecidablePred take]
    (width : ℕ → ℕ) (slack : ℕ) (k : ℕ)
    (increments : ∀ i < k, take i →
      width i ≤ (∑ j ∈ availableWindows take i, width j) + slack + 1)
    (t : ℕ) (bound : t ≤ ∑ j ∈ availableWindows take k, width j) :
    ∃ selected ⊆ availableWindows take k,
      (∑ j ∈ selected, width j) ≤ t ∧ t ≤ (∑ j ∈ selected, width j) + slack := by
  induction k generalizing t with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp, by simpa [availableWindows] using bound.trans (Nat.zero_le slack)⟩
  | succ k ih =>
    have earlier (i : ℕ) (hi : i < k) := increments i (by omega)
    by_cases use : take k
    · have window : availableWindows take (k + 1) = insert k (availableWindows take k) := by
        simp [availableWindows, Finset.range_add_one, Finset.filter_insert, use]
      have fresh : k ∉ availableWindows take k := by simp [availableWindows]
      rw [window, Finset.sum_insert fresh] at bound
      by_cases large : width k ≤ t
      · obtain ⟨chosen, incl, low, high⟩ := ih earlier (t - width k) (by omega)
        have freshChosen : k ∉ chosen := fun hx => fresh (incl hx)
        refine ⟨insert k chosen, window.symm ▸ Finset.insert_subset_insert k incl, ?_, ?_⟩
        all_goals rw [Finset.sum_insert freshChosen]; omega
      · by_cases old : t ≤ ∑ j ∈ availableWindows take k, width j
        · obtain ⟨chosen, incl, low, high⟩ := ih earlier t old
          exact ⟨chosen, window.symm ▸ incl.trans (Finset.subset_insert _ _), low, high⟩
        · refine ⟨availableWindows take k, window.symm ▸ Finset.subset_insert _ _, by omega, ?_⟩
          have h := increments k (by omega) use
          omega
    · have window : availableWindows take (k + 1) = availableWindows take k := by
        simp [availableWindows, Finset.range_add_one, Finset.filter_insert, use]
      rw [window] at bound ⊢
      exact ih earlier t bound

def oddWidth (j : ℕ) : ℕ := 2 * (j / 3) + 1

/-- Reserving some of the three unit windows leaves gaps of at most three between achievable leftWindows sizes. -/
theorem round_delay_three_down (take : ℕ → Prop) [DecidablePred take] (k : ℕ)
    (available : ∀ j, 3 ≤ j → j < k → take j)
    (t : ℕ) (bound : t ≤ ∑ j ∈ availableWindows take k, oddWidth j) :
    ∃ selected ⊆ availableWindows take k,
      (∑ j ∈ selected, oddWidth j) ≤ t ∧ t ≤ (∑ j ∈ selected, oddWidth j) + 2 := by
  apply round_capacity_down take oddWidth 2 k _ t bound
  intro i hi _
  by_cases early : i < 6
  · have width : oddWidth i ≤ 3 := by simp only [oddWidth]; omega
    omega
  let prior := 3 * (i / 3 - 1)
  have prior_lt : prior < i := by dsimp [prior]; omega
  have prior_ge : 3 ≤ prior := by dsimp [prior]; omega
  have prior_mem : prior ∈ availableWindows take i := by
    simpa [availableWindows, prior_lt] using available prior prior_ge (prior_lt.trans hi)
  have lower := Finset.single_le_sum (f := oddWidth) (fun _ _ => Nat.zero_le _) prior_mem
  have widths : oddWidth i = oddWidth prior + 2 := by dsimp [oddWidth, prior]; omega
  omega

/-- A source radius r on the long path reaches an attached path of depth d.
The other windows can be assigned to the two long-path segments. -/
theorem place_cross_path_window (take : ℕ → Prop) [DecidablePred take] (k : ℕ)
    (available : ∀ j, 3 ≤ j → j < k → take j)
    {length attachment r d : ℕ} (on_path : attachment < length)
    (reach : d ≤ r) (width : 2 ≤ 2 * r - d)
    (balance : length + d = (∑ j ∈ availableWindows take k, oddWidth j) + (2 * r + 1)) :
    ∃ leftWindows ⊆ availableWindows take k, ∃ center < length,
      let start := ∑ j ∈ leftWindows, oddWidth j
      let remaining := ∑ j ∈ availableWindows take k \ leftWindows, oddWidth j
      center ≤ attachment + (r - d) ∧ attachment ≤ center + (r - d) ∧
      center ≤ start + r ∧ length ≤ center + r + 1 + remaining := by
  classical
  let pool := availableWindows take k
  let cap := ∑ j ∈ pool, oddWidth j
  have selection : ∃ leftWindows ⊆ pool,
      let start := ∑ j ∈ leftWindows, oddWidth j
      start ≤ attachment ∧ attachment ≤ start + (2 * r - d) := by
    by_cases left : attachment ≤ cap
    · obtain ⟨leftWindows, incl, low, high⟩ :=
        round_delay_three_down take k available attachment left
      exact ⟨leftWindows, incl, low, high.trans (Nat.add_le_add_left width _)⟩
    · exact ⟨pool, Finset.Subset.rfl, by omega, by
        change attachment ≤ cap + (2 * r - d)
        have hb : length + d = cap + (2 * r + 1) := balance
        omega⟩
  obtain ⟨leftWindows, incl, prefix_le, attachment_le⟩ := selection
  let start := ∑ j ∈ leftWindows, oddWidth j
  have prefixCap : start ≤ cap := Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
  let center := max (start + (r - d)) (attachment - (r - d))
  refine ⟨leftWindows, incl, center, ?_, ?_, ?_, ?_, ?_⟩
  · have hb : length + d = cap + (2 * r + 1) := balance
    dsimp [center]
    omega
  · dsimp [center]
    omega
  · dsimp [center]
    omega
  · dsimp [center]
    omega
  · have adds := Finset.sum_sdiff (s₁ := leftWindows) (s₂ := pool) (f := oddWidth) incl
    have hb : length + d = cap + (2 * r + 1) := balance
    dsimp [center]
    change length ≤ max (start + (r - d)) (attachment - (r - d)) + r + 1 +
      ∑ j ∈ pool \ leftWindows, oddWidth j
    change (∑ j ∈ pool \ leftWindows, oddWidth j) + start = cap at adds
    omega

end DelayThreeCross

#print axioms DelayThreeCross.round_delay_three_down
#print axioms DelayThreeCross.place_cross_path_window
