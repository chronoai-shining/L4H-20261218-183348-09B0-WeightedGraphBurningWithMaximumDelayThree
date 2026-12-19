import DelayThreeCrossPlacement
import WalkCalendar

open scoped BigOperators

namespace DelayThreeCross

open YuWeightedBurning

/-- Tile a segment by the supplied windows, in any order. -/
theorem windows_cover_interval (windows : Finset ℕ) (offset : ℕ) :
    ∃ center : ℕ → ℕ,
      ∀ i, offset ≤ i → i < offset + ∑ j ∈ windows, oddWidth j →
        ∃ j ∈ windows, i ≤ center j + j / 3 ∧ center j ≤ i + j / 3 := by
  classical
  induction windows using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun i hlo hhi => ?_⟩
    simp at hhi
    omega
  | @insert last windows fresh ih =>
    obtain ⟨prior, covered⟩ := ih
    let split := offset + ∑ j ∈ windows, oddWidth j
    let center (j : ℕ) := if j = last then split + last / 3 else prior j
    refine ⟨center, fun i low high => ?_⟩
    by_cases before : i < split
    · obtain ⟨j, hj, h₁, h₂⟩ := covered i low before
      exact ⟨j, Finset.mem_insert_of_mem hj, by
        simpa [center, show j ≠ last from fun eq => fresh (eq ▸ hj)] using And.intro h₁ h₂⟩
    · rw [Finset.sum_insert fresh] at high
      change i < offset + (oddWidth last + ∑ j ∈ windows, oddWidth j) at high
      refine ⟨last, Finset.mem_insert_self _ _, ?_⟩
      simp only [center, ite_true]
      change i < offset + ((2 * (last / 3) + 1) + ∑ j ∈ windows, oddWidth j) at high
      dsimp only [split] at before ⊢
      omega

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ}

private theorem active_later {S : Calendar V} {a b : ℕ} {v : V}
    (active : ActiveBy G w S a v) (later : a ≤ b) : ActiveBy G w S b v := by
  cases active with
  | source h ht => exact .source h (ht.trans later)
  | transmit h edge ht => exact .transmit h edge (ht.trans later)

/-- A source with d additional edges of budget reaches every vertex on a
path attached at the indicated position of the main walk. -/
theorem reaches_attached_walk {S : Calendar V} {k j a c d : ℕ}
    (main attached : ℕ → V)
    (mainSteps : ∀ i, main i = main (i + 1) ∨ G.Adj (main i) (main (i + 1)))
    (shortSteps : ∀ i, attached i = attached (i + 1) ∨ G.Adj (attached i) (attached (i + 1)))
    (link : G.Adj (main a) (attached 0)) (delays : ∀ v, w v ≤ 3)
    (round : j < k) (room : d ≤ j / 3)
    (source : S (k - 1 - j) = some (main c))
    (left : c ≤ a + (j / 3 - d)) (right : a ≤ c + (j / 3 - d)) :
    ∀ i < d, ActiveBy G w S k (attached i) := by
  let early := k - 3 * d
  let age := j - 3 * d
  have hround : age < early := by dsimp [age, early]; omega
  have hsource : S (early - 1 - age) = some (main c) := by
    have eq : early - 1 - age = k - 1 - j := by dsimp [age, early]; omega
    rwa [eq]
  have radius : age / 3 = j / 3 - d := by dsimp [age]; omega
  have arrival : ActiveBy G w S early (main a) :=
    reach_of_center mainSteps delays hround hsource (by rwa [radius]) (by rwa [radius])
  have active (i : ℕ) : ActiveBy G w S (early + 3 * (i + 1)) (attached i) := by
    induction i with
    | zero => exact .transmit arrival link (by have := delays (main a); omega)
    | succ i ih =>
      rcases shortSteps i with same | edge
      · rw [← same]
        exact active_later ih (by omega)
      · exact .transmit ih edge (by have := delays (attached i); omega)
  intro i hi
  exact active_later (active i) (by dsimp [early]; omega)

/-- Reserve the earliest source near an attachment and cover the main walk
while preserving the chosen slots for other vertices. -/
theorem calendar_covers_main (main : ℕ → V)
    (mainSteps : ∀ i, main i = main (i + 1) ∨ G.Adj (main i) (main (i + 1)))
    (delays : ∀ v, w v ≤ 3)
    (take : ℕ → Prop) [DecidablePred take] (oldest : ℕ)
    (available : ∀ j, 3 ≤ j → j < oldest → take j)
    (retained : ℕ → Option V)
    {length a d : ℕ} (on_path : a < length)
    (room : d ≤ oldest / 3) (width : 2 ≤ 2 * (oldest / 3) - d)
    (balance : length + d =
      (∑ j ∈ availableWindows take oldest, oddWidth j) + oddWidth oldest) :
    ∃ S : Calendar V,
      (∀ j < oldest, ¬ take j → S (oldest - j) = retained j) ∧
      (∀ i < length, ActiveBy G w S (oldest + 1) (main i)) ∧
      ∃ center, S 0 = some (main center) ∧
        center ≤ a + (oldest / 3 - d) ∧ a ≤ center + (oldest / 3 - d) := by
  classical
  let pool := availableWindows take oldest
  obtain ⟨leftWindows, incl, center, _, nearLeft, nearRight, midLeft, midRight⟩ :=
    place_cross_path_window take oldest available on_path room width balance
  let rightWindows := pool \ leftWindows
  let leftSize := ∑ j ∈ leftWindows, oddWidth j
  let rightSize := ∑ j ∈ rightWindows, oddWidth j
  let rightStart := length - rightSize
  obtain ⟨placeLeft, coverLeft⟩ := windows_cover_interval leftWindows 0
  obtain ⟨placeRight, coverRight⟩ := windows_cover_interval rightWindows rightStart
  let sourceFor (j : ℕ) : Option V :=
    if j = oldest then some (main center)
    else if j ∈ leftWindows then some (main (placeLeft j))
    else if j ∈ rightWindows then some (main (placeRight j))
    else retained j
  let S : Calendar V := fun t => if t ≤ oldest then sourceFor (oldest - t) else none
  have sourceEq (j : ℕ) (hj : j ≤ oldest) : S (oldest - j) = sourceFor j := by
    simp [S, show oldest - j ≤ oldest by omega, show oldest - (oldest - j) = j by omega]
  have poolFacts {j : ℕ} (hj : j ∈ pool) : j < oldest ∧ take j := by
    simpa [pool, availableWindows] using hj
  have special : S (oldest + 1 - 1 - oldest) = some (main center) := by
    simpa [sourceFor] using sourceEq oldest le_rfl
  refine ⟨S, ?_, ?_, ⟨center, by simpa using special, nearLeft, nearRight⟩⟩
  · intro j hj notTaken
    have absent : j ∉ pool := fun h => notTaken (poolFacts h).2
    have leftAbsent : j ∉ leftWindows := fun h => absent (incl h)
    have rightAbsent : j ∉ rightWindows := fun h => absent (Finset.mem_sdiff.mp h).1
    rw [sourceEq j hj.le]
    simp [sourceFor, hj.ne, leftAbsent, rightAbsent]
  · intro i hi
    by_cases inLeft : i < leftSize
    · obtain ⟨j, hj, lo, up⟩ := coverLeft i (Nat.zero_le _) (by simpa [leftSize] using inLeft)
      have hj' := (poolFacts (incl hj)).1
      apply reach_of_center mainSteps delays (show j < oldest + 1 by omega) _ lo up
      simpa [sourceFor, hj'.ne, hj] using sourceEq j hj'.le
    by_cases inRight : rightStart ≤ i
    · obtain ⟨j, hj, lo, up⟩ := coverRight i inRight (by dsimp [rightStart]; omega)
      have hmem := Finset.mem_sdiff.mp hj
      have hj' := (poolFacts hmem.1).1
      apply reach_of_center mainSteps delays (show j < oldest + 1 by omega) _ lo up
      simpa [sourceFor, hj'.ne, hmem.2, hj] using sourceEq j hj'.le
    · apply reach_of_center mainSteps delays (j := oldest) (by omega) special
      · change length ≤ center + oldest / 3 + 1 + rightSize at midRight
        dsimp only [rightStart] at inRight
        omega
      · change center ≤ leftSize + oldest / 3 at midLeft
        omega

/-- Any untouched slots can keep their prescribed sources. The two indicated
walks are covered by the remaining earlier slots and the oldest source. -/
theorem calendar_covers_cross_paths (main attached : ℕ → V)
    (mainSteps : ∀ i, main i = main (i + 1) ∨ G.Adj (main i) (main (i + 1)))
    (shortSteps : ∀ i, attached i = attached (i + 1) ∨ G.Adj (attached i) (attached (i + 1)))
    (delays : ∀ v, w v ≤ 3)
    (take : ℕ → Prop) [DecidablePred take] (oldest : ℕ)
    (available : ∀ j, 3 ≤ j → j < oldest → take j)
    (retained : ℕ → Option V)
    {length a d : ℕ} (on_path : a < length) (link : G.Adj (main a) (attached 0))
    (room : d ≤ oldest / 3) (width : 2 ≤ 2 * (oldest / 3) - d)
    (balance : length + d =
      (∑ j ∈ availableWindows take oldest, oddWidth j) + oddWidth oldest) :
    ∃ S : Calendar V,
      (∀ j < oldest, ¬ take j → S (oldest - j) = retained j) ∧
      (∀ i < length, ActiveBy G w S (oldest + 1) (main i)) ∧
      (∀ i < d, ActiveBy G w S (oldest + 1) (attached i)) := by
  obtain ⟨S, preserved, covers, center, source, left, right⟩ :=
    calendar_covers_main main mainSteps delays take oldest available retained on_path room width balance
  refine ⟨S, preserved, covers, ?_⟩
  exact reaches_attached_walk main attached mainSteps shortSteps link delays
    (show oldest < oldest + 1 by omega) room (by simpa using source) left right

end DelayThreeCross

#print axioms DelayThreeCross.windows_cover_interval
#print axioms DelayThreeCross.reaches_attached_walk
#print axioms DelayThreeCross.calendar_covers_cross_paths
