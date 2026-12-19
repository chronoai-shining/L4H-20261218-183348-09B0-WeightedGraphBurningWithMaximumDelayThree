import DelayThreeCrossGraph
import ThreePathCalendar
import SmallCapacity
import DelayThreeSmallVerify

open scoped BigOperators

namespace DelayThreeCross

open YuWeightedBurning

variable {V : Type*} {G : SimpleGraph V}

private theorem total_path_sizes [Fintype V] {a b : Fin 3 → V}
    (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support) :
    (∑ i, ((paths i).length + 1)) = Fintype.card V := by
  classical
  let blocks (i : Fin 3) := (paths i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint blocks := by
    intro i _ j _ ne
    simpa [blocks, Finset.disjoint_left] using disjoint i j ne
  have union : (Finset.univ.biUnion blocks : Finset V) = Finset.univ := by
    ext v
    obtain ⟨i, h⟩ := covers v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, by simpa [blocks] using h⟩
  have count := congrArg Finset.card union
  rw [Finset.card_biUnion pairwise] at count
  simpa [blocks, List.toFinset_card_of_nodup (simple _).support_nodup] using count

private theorem deadline_of_slots {w : V → Nat} {k : Nat}
    (delays : ∀ v, w v ≤ 3) {a b : Fin 3 → V} (paths : ∀ i, G.Walk (a i) (b i))
    (covers : ∀ v, ∃ i, v ∈ (paths i).support)
    (fits : ThreePathFits k ((paths 0).length + 1) ((paths 1).length + 1) ((paths 2).length + 1)) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  refine legal_calendar_of_three_covering_walks (fun i => (paths i).getVert)
    (fun i => walk_steps (paths i)) delays ?_ fits
  intro v
  obtain ⟨i, present⟩ := covers v
  obtain ⟨j, valid, eq⟩ := walk_index (paths i) present
  refine ⟨i, j, ?_, eq⟩
  fin_cases i <;> exact valid

/-- The deadline holds at every order from 13 onward if three disjoint paths
cover the vertices. -/
theorem three_paths_at_order_at_least_thirteen [Fintype V] {w : V → Nat}
    (connected : G.Connected) (delays : ∀ v, w v ≤ 3) (large : 13 ≤ Fintype.card V)
    {a b : Fin 3 → V} (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * 3)⌉₊ := by
  let n := Fintype.card V
  let k := ⌈Real.sqrt ((n : ℝ) * 3)⌉₊
  let lens (i : Fin 3) := (paths i).length + 1
  have nTotal := total_path_sizes paths simple disjoint covers
  change (∑ i, lens i) = n at nTotal
  rw [Fin.sum_univ_three] at nTotal
  have nSq : 3*n ≤ k^2 := by
    have lower : Real.sqrt ((n : ℝ) * 3) ≤ (k : ℝ) := Nat.le_ceil _
    have identity := Real.sq_sqrt (show 0 ≤ (n : ℝ) * 3 by positivity)
    exact_mod_cast (show 3*(n : ℝ) ≤ (k : ℝ)^2 by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * 3)])
  have kLarge : 7 ≤ k := by
    by_contra! small
    have upper := Nat.pow_le_pow_left (show k ≤ 6 by omega) 2
    omega
  have budget : n ≤ walkCapacity 3 k := by
    have h := sq_le_weighted_walkCapacity (by decide : 0 < 3) k
    omega
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  by_cases spare : n < walkCapacity 3 k
  · apply deadline_of_slots delays paths covers
    exact three_paths_fit_with_slack (by omega) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
      (by change lens 0 + lens 1 + lens 2 < walkCapacity 3 k; omega)
  have exactCap : n = walkCapacity 3 k := by omega
  by_cases single : AtMostOneTwo (lens 0) (lens 1) (lens 2)
  · apply deadline_of_slots delays paths covers
    exact three_paths_fit_at_capacity kLarge (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) single
      (by change lens 0 + lens 1 + lens 2 = walkCapacity 3 k; omega)
  have remainder : k % 3 = 0 := by
    have formula := walkCapacity_identity (by decide : 0 < 3) k
    rw [← exactCap] at formula
    have bound : k % 3 < 3 := Nat.mod_lt k (by decide)
    interval_cases h : k % 3 <;> simp_all
  let q := k / 3
  have round : 3*q = k := by dsimp [q]; omega
  have qLarge : 3 ≤ q := by omega
  have nSquare : n = 3*q^2 := by
    have formula := walkCapacity_identity (by decide : 0 < 3) k
    rw [← exactCap, remainder] at formula
    simp at formula
    rw [← round, show (3*q)^2 = 3*(3*q^2) by ring] at formula
    omega
  have attach (main : Fin 3) (short : Fin 2 → Fin 3)
      (distinct : ∀ i, main ≠ short i)
      (size : ∀ i, lens (short i) = 2)
      (all : ∀ i, i = main ∨ ∃ j, i = short j) :
      ∃ S : Calendar V, Legal G w S ∧ Completes G w S (3*q) := by
    refine connected_multiple_square_with_short_paths connected delays qLarge nSquare
      (paths main) (simple main) (fun i => paths (short i)) (fun i => simple (short i)) ?_ ?_ ?_
    · intro i
      have h := size i
      dsimp [lens] at h
      omega
    · exact fun i => disjoint main (short i) (distinct i)
    · intro v
      obtain ⟨i, present⟩ := covers v
      rcases all i with rfl | ⟨j,rfl⟩
      · exact Or.inl present
      · exact Or.inr ⟨j,present⟩
  rw [← round]
  have exception : (lens 0 = 2 ∧ lens 1 = 2) ∨
      (lens 0 = 2 ∧ lens 2 = 2) ∨ (lens 1 = 2 ∧ lens 2 = 2) := by
    unfold AtMostOneTwo at single
    by_contra! ordinary
    exact single (by tauto)
  rcases exception with ⟨first, second⟩ | ⟨first, second⟩ | ⟨first, second⟩
  · exact attach 2 ![0,1] (by decide) (fun i => by fin_cases i <;> assumption) (by decide)
  · exact attach 1 ![0,2] (by decide) (fun i => by fin_cases i <;> assumption) (by decide)
  · exact attach 0 ![1,2] (by decide) (fun i => by fin_cases i <;> assumption) (by decide)


private theorem exceptional_lengths {a b c : Nat} (total : a + b + c = 12)
    (am : a % 3 = 2) (bm : b % 3 = 2) (cm : c % 3 = 2) :
    (a = 2 ∧ b = 2 ∧ c = 8) ∨ (a = 2 ∧ b = 8 ∧ c = 2) ∨
    (a = 8 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 5 ∧ c = 5) ∨
    (a = 5 ∧ b = 2 ∧ c = 5) ∨ (a = 5 ∧ b = 5 ∧ c = 2) := by
  have first : a = 2 ∨ a = 5 ∨ a = 8 := by omega
  have second : b = 2 ∨ b = 5 ∨ b = 8 := by omega
  rcases first with rfl | rfl | rfl <;> rcases second with rfl | rfl | rfl <;> omega

set_option maxHeartbeats 1200000 in
/-- Yu's delay-three deadline holds whenever three vertex-disjoint paths cover
all vertices of the connected graph. -/
theorem connected_three_path_bound [Fintype V] {w : V → Nat}
    (connected : G.Connected) (delays : ∀ v, w v ≤ 3)
    {a b : Fin 3 → V} (paths : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (paths i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (paths i).support, v ∉ (paths j).support)
    (covers : ∀ v, ∃ i, v ∈ (paths i).support) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * 3)⌉₊ := by
  by_cases large : 13 ≤ Fintype.card V
  · exact three_paths_at_order_at_least_thirteen connected delays large paths simple disjoint covers
  let n := Fintype.card V
  let k := ⌈Real.sqrt ((n : ℝ) * 3)⌉₊
  let len (i : Fin 3) := (paths i).length + 1
  have total := total_path_sizes paths simple disjoint covers
  change (∑ i, len i) = n at total
  rw [Fin.sum_univ_three] at total
  have nSmall : n ≤ 12 := by omega
  have kSmall : k ≤ 6 := by
    apply Nat.ceil_le.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have h : (n : ℝ) ≤ 12 := by exact_mod_cast nSmall
    exact (mul_le_mul_of_nonneg_right h (by norm_num : 0 ≤ (3 : ℝ))).trans (by norm_num)
  have nSq : 3 * n ≤ k^2 := by
    have lower : Real.sqrt ((n : ℝ) * 3) ≤ (k : ℝ) := Nat.le_ceil _
    have identity := Real.sq_sqrt (show 0 ≤ (n : ℝ) * 3 by positivity)
    exact_mod_cast (show 3*(n : ℝ) ≤ (k : ℝ)^2 by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * 3)])
  let u := len 0
  let v := len 0 + len 1 + 1
  have ordered : u < v := by dsimp [u, v]; omega
  have vSmall : v < n + 2 := by dsimp [v]; omega
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  by_cases ordinary : n ≠ 12 ∨ u % 3 ≠ 2 ∨ v % 3 ≠ 2
  · have packed := small_trims_fit kSmall nSmall nSq ordered vSmall ordinary
    have first : v - u - 1 = len 1 := by dsimp [v,u]; omega
    have last : n + 1 - v = len 2 := by dsimp [v]; omega
    rw [first, last] at packed
    exact deadline_of_slots delays paths covers packed
  have atTwelve : n = 12 := by tauto
  have firstMod : len 0 % 3 = 2 := by change u % 3 = 2; tauto
  have secondMod : len 1 % 3 = 2 := by
    have h : v % 3 = 2 := by tauto
    dsimp [u, v] at h
    omega
  have thirdMod : len 2 % 3 = 2 := by omega
  have six : k = 6 := by
    have root : Real.sqrt ((n : ℝ) * 3) = (6 : ℝ) := by
      rw [atTwelve]
      norm_num
    dsimp [k]
    rw [root]
    norm_num
  rw [six]
  have attach (profile : Fin 2) (index : Fin 3 → Fin 3)
      (injective : Function.Injective index) (onto : Function.Surjective index)
      (sizes : ∀ i, SmallOrders.pathSizes profile i = len (index i)) :
      ∃ S : Calendar V, Legal G w S ∧ Completes G w S 6 := by
    refine SmallOrders.calendar_of_exception delays profile (fun i => paths (index i)) sizes connected ?_ ?_
    · intro forbidden
      exact disjoint _ _ (fun h => (by decide : (0 : Fin 3) ≠ 1) (injective h)) _ forbidden
        (paths (index 1)).start_mem_support
    · intro z
      obtain ⟨j, here⟩ := covers z
      obtain ⟨i, rfl⟩ := onto j
      exact ⟨i, here⟩
  have possibilities := exceptional_lengths (total.trans atTwelve) firstMod secondMod thirdMod
  rcases possibilities with p₀ | p₁ | p₂ | p₃ | p₄ | p₅
  · exact attach 0 ![0,1,2] (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [SmallOrders.pathSizes, p₀.1, p₀.2.1, p₀.2.2])
  · exact attach 0 ![0,2,1] (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [SmallOrders.pathSizes, p₁.1, p₁.2.1, p₁.2.2])
  · exact attach 0 ![1,2,0] (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [SmallOrders.pathSizes, p₂.1, p₂.2.1, p₂.2.2])
  · exact attach 1 ![0,1,2] (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [SmallOrders.pathSizes, p₃.1, p₃.2.1, p₃.2.2])
  · exact attach 1 ![1,0,2] (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [SmallOrders.pathSizes, p₄.1, p₄.2.1, p₄.2.2])
  · exact attach 1 ![2,0,1] (by decide) (by decide)
      (fun i => by fin_cases i <;> simp [SmallOrders.pathSizes, p₅.1, p₅.2.1, p₅.2.2])

end DelayThreeCross

#print axioms DelayThreeCross.three_paths_at_order_at_least_thirteen

#print axioms DelayThreeCross.connected_three_path_bound
