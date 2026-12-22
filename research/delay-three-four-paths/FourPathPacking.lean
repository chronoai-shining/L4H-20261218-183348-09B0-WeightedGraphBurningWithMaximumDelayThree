import FourPathPackingData
import WalkCalendar

open scoped BigOperators

namespace YuFourPaths

open YuWeightedBurning

def capacity (code : ℕ) (path : Fin 4) (ages : ℕ) : ℕ :=
  match ages with
  | 0 => 0
  | age + 1 =>
    capacity code path age +
      if Fin.ofNat 4 (code / 4 ^ age) = path then 2 * (age / 3) + 1 else 0

def packingCode (a b c : ℕ) : ℕ := packingData[((a * 14 + b) * 20 + c)]!

def fits (code a b c d : ℕ) : Prop :=
  a ≤ capacity code 0 11 ∧ b ≤ capacity code 1 11 ∧
    c ≤ capacity code 2 11 ∧ d ≤ capacity code 3 11

instance (code a b c d : ℕ) : Decidable (fits code a b c d) := by
  unfold fits
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem packingChecked (a : Fin 11) :
    ∀ (b : Fin 14) (c : Fin 20),
      let d : ℕ := 40 - (a.val + b.val + c.val)
      0 < a.val → a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d →
      (a.val ≠ 2 ∨ b.val ≠ 2 ∨ c.val ≠ 2) →
      fits (packingCode a.val b.val c.val) a.val b.val c.val d := by
  fin_cases a <;> decide +kernel

private theorem fits_of_smaller {code a b c d d' : ℕ} (h : fits code a b c d)
    (hle : d' ≤ d) : fits code a b c d' :=
  ⟨h.1, h.2.1, h.2.2.1, hle.trans h.2.2.2⟩

theorem exists_packing {a b c d : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hsum : a + b + c + d ≤ 40)
    (hException : a = 2 → b = 2 → c = 2 → d ≤ 33) :
    ∃ code, fits code a b c d := by
  by_cases he : a = 2 ∧ b = 2 ∧ c = 2
  · obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨belowException, fits_of_smaller ?_ (hException rfl rfl rfl)⟩
    decide +kernel
  · have ha' : a < 11 := by omega
    have hb' : b < 14 := by omega
    have hc' : c < 20 := by omega
    have hne : a ≠ 2 ∨ b ≠ 2 ∨ c ≠ 2 := by tauto
    have hle : d ≤ 40 - (a + b + c) := by omega
    have h := packingChecked ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, hc'⟩ ha hab hbc (hcd.trans hle) hne
    exact ⟨packingCode a b c, fits_of_smaller h hle⟩

private def center (code age : ℕ) : Fin 4 × ℕ :=
  let side := Fin.ofNat 4 (code / 4 ^ age)
  (side, capacity code side age + age / 3)

private theorem center_covers (code ages : ℕ) (side : Fin 4) (i : ℕ)
    (h : i < capacity code side ages) :
    ∃ j < ages, (center code j).1 = side ∧
      i ≤ (center code j).2 + j / 3 ∧ (center code j).2 ≤ i + j / 3 := by
  induction ages with
  | zero => simp [capacity] at h
  | succ age ih =>
    by_cases old : i < capacity code side age
    · obtain ⟨j, hj, rest⟩ := ih old
      exact ⟨j, by omega, rest⟩
    · have same : Fin.ofNat 4 (code / 4 ^ age) = side := by
        by_contra hNe
        simp only [capacity, ite_eq_right hNe, Nat.add_zero] at h
        exact old h
      refine ⟨age, by omega, ?_⟩
      simp only [center, same, true_and]
      simp only [capacity, same, ite_true] at h
      omega

theorem calendar_from_packing {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    (delays : ∀ v, w v ≤ 3) (walk : Fin 4 → ℕ → V)
    (steps : ∀ side i, walk side i = walk side (i + 1) ∨ G.Adj (walk side i) (walk side (i + 1)))
    (code : ℕ) (covers : ∀ v, ∃ side i, i < capacity code side 11 ∧ walk side i = v) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S 11 := by
  let schedule : Calendar V := fun t =>
    let point := center code (10 - t)
    if t < 11 then some (walk point.1 point.2) else none
  apply (completes_iff_legal_completes G w 11).mp
  refine ⟨schedule, fun v => ?_⟩
  obtain ⟨side, i, hi, rfl⟩ := covers v
  obtain ⟨j, hj, hSide, hLower, hUpper⟩ := center_covers code 11 side i hi
  refine reach_of_center (steps side) delays hj ?_ hLower hUpper
  have hTime : 10 - j < 11 := by omega
  have hAge : 10 - (11 - 1 - j) = j := by omega
  change (if 11 - 1 - j < 11 then some (walk (center code (10 - (11 - 1 - j))).1
      (center code (10 - (11 - 1 - j))).2) else none) =
    some (walk side (center code j).2)
  simp only [show 11 - 1 = 10 by decide, hTime, ite_true, hAge, hSide]

theorem four_path_packing_bound {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    (delays : ∀ v, w v ≤ 3) (sizes : Fin 4 → ℕ)
    (hPos : 0 < sizes 0) (hSorted : Monotone sizes)
    (hSum : ∑ i, sizes i ≤ 40)
    (hException : sizes 0 = 2 → sizes 1 = 2 → sizes 2 = 2 → sizes 3 ≤ 33)
    {a b : Fin 4 → V} (path : ∀ i, G.Walk (a i) (b i))
    (hLengths : ∀ i, sizes i = (path i).length + 1)
    (hCovers : ∀ v, ∃ i, v ∈ (path i).support) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S 11 := by
  have hSum' : sizes 0 + sizes 1 + sizes 2 + sizes 3 ≤ 40 := by
    simpa only [Fin.sum_univ_four] using hSum
  obtain ⟨code, hFit⟩ := exists_packing hPos
    (hSorted (by decide : (0 : Fin 4) ≤ 1)) (hSorted (by decide : (1 : Fin 4) ≤ 2))
    (hSorted (by decide : (2 : Fin 4) ≤ 3)) hSum' hException
  have hSide (i : Fin 4) : sizes i ≤ capacity code i 11 := by
    fin_cases i
    · exact hFit.1
    · exact hFit.2.1
    · exact hFit.2.2.1
    · exact hFit.2.2.2
  refine calendar_from_packing delays (fun i => (path i).getVert) ?_ code ?_
  · intro side i
    by_cases hi : i < (path side).length
    · exact Or.inr ((path side).adj_getVert_succ hi)
    · exact Or.inl (((path side).getVert_of_length_le (i := i) (by omega)).trans
        ((path side).getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro v
    obtain ⟨i, hv⟩ := hCovers v
    obtain ⟨j, hj, hBound⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    refine ⟨i, j, ?_, hj⟩
    apply lt_of_lt_of_le _ (hSide i)
    rw [hLengths]
    omega

end YuFourPaths

#print axioms YuFourPaths.exists_packing
#print axioms YuFourPaths.calendar_from_packing
#print axioms YuFourPaths.four_path_packing_bound
