import DelayThreeSmallData
import DelayThreeCrossGraph

namespace DelayThreeCross
namespace SmallOrders

open YuWeightedBurning

abbrev Node := Fin 3 × Nat

private def flat (p : Fin 2) (v : Node) : Nat :=
  (∑ i ∈ Finset.range v.1.val, pathSizes p (Fin.ofNat 3 i)) + v.2

private def decode (value : Nat) : Node :=
  (Fin.ofNat 3 value, value / 3)

private def boundary (side : Fin 3) (contact : Nat) : Node := (side,contact)

private def edge (p : Fin 2) (x : Nat) (contact : Node) (u v : Node) : Prop :=
  (u.1 = v.1 ∧ u.2 < pathSizes p u.1 ∧ v.2 < pathSizes p v.1 ∧
    (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) ∨ (u = (0,x) ∧ v = contact) ∨
    (v = (0,x) ∧ u = contact)

private instance (p : Fin 2) (x : Nat) (contact u v : Node) : Decidable (edge p x contact u v) := by
  unfold edge
  infer_instance

private def step (p : Fin 2) (x : Nat) (contact u v : Node) : Prop :=
  u = v ∨ edge p x contact u v

private instance (p : Fin 2) (x : Nat) (contact u v : Node) : Decidable (step p x contact u v) := by
  unfold step
  infer_instance

private def certificate (p : Fin 2) (x : Nat) (contact : Node) : Nat × Nat :=
  ((smallCalendars[p.val]!)[x]!)[flat p contact - pathSizes p 0]!

private def source (p : Fin 2) (x : Nat) (contact : Node) (age : Nat) : Node :=
  decode ((certificate p x contact).1 / 36^age % 36)

private def ageFor (p : Fin 2) (x : Nat) (contact v : Node) : Nat :=
  (certificate p x contact).2 / 6 ^ flat p v % 6

private def valid (p : Fin 2) (x : Nat) (contact v : Node) : Prop :=
  let age := ageFor p x contact v
  let atSource := source p x contact age
  age < 6 ∧ (if age < 3 then atSource = v else step p x contact atSource v)

private instance (p : Fin 2) (x : Nat) (contact v : Node) : Decidable (valid p x contact v) := by
  unfold valid
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem checked (p : Fin 2) :
    ∀ (x : Fin (pathSizes p 0)) (s : Fin 3), s ≠ 0 →
      ∀ (y : Fin (pathSizes p s)) (i : Fin 3) (j : Fin (pathSizes p i)),
        valid p x.val (boundary s y.val) (i,j.val) := by
  fin_cases p <;> decide +kernel

private theorem active_later {V : Type*} {G : SimpleGraph V} {w : V → Nat}
    {S : Calendar V} {a b : Nat} {v : V}
    (h : ActiveBy G w S a v) (le : a ≤ b) : ActiveBy G w S b v := by
  cases h with
  | source h ht => exact .source h (ht.trans le)
  | transmit h e ht => exact .transmit h e (ht.trans le)

/-- Transport each verified route from the model paths and a single boundary
edge into the actual connected graph. -/
theorem calendar_of_exception {V : Type*} {G : SimpleGraph V} {w : V → Nat}
    (delays : ∀ v, w v ≤ 3) (p : Fin 2)
    {a b : Fin 3 → V} (path : ∀ i, G.Walk (a i) (b i))
    (lengths : ∀ i, pathSizes p i = (path i).length + 1)
    (connected : G.Connected) (different : a 1 ∉ (path 0).support)
    (covers : ∀ v, ∃ i, v ∈ (path i).support) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S 6 := by
  let vertex (v : Node) : V := (path v.1).getVert v.2
  have every (i : Fin 3) (v : V) (h : v ∈ (path i).support) :
      ∃ j < pathSizes p i, (path i).getVert j = v := by
    rw [lengths]
    exact walk_index (path i) h
  obtain ⟨walk⟩ := connected.preconnected (a 0) (a 1)
  obtain ⟨dart, _, inside, outside⟩ := walk.exists_boundary_dart
    ({v | v ∈ (path 0).support} : Set V) (path 0).start_mem_support different
  obtain ⟨x, hx, ex⟩ := every 0 dart.fst inside
  obtain ⟨s, hs⟩ := covers dart.snd
  have nonzero : s ≠ 0 := by
    intro e
    subst s
    exact outside hs
  obtain ⟨y, hy, ey⟩ := every s dart.snd hs
  let contact : Node := boundary s y
  have link : G.Adj (vertex (0,x)) (vertex contact) := by
    change G.Adj ((path 0).getVert x) ((path s).getVert y)
    rw [ex, ey]
    exact dart.adj
  have arcs (u v : Node) (h : edge p x contact u v) : G.Adj (vertex u) (vertex v) := by
    rcases h with ⟨same, ub, vb, h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have adj (u v : Node) (same : u.1 = v.1) (next : u.2 + 1 = v.2)
          (vb : v.2 < pathSizes p v.1) : G.Adj (vertex u) (vertex v) := by
        have inside : u.2 < (path u.1).length := by
          rw [← same, lengths] at vb
          omega
        have provided := (path u.1).adj_getVert_succ inside
        change G.Adj ((path u.1).getVert u.2) ((path v.1).getVert v.2)
        rw [← same, ← next]
        exact provided
      rcases h with forward | back
      · exact adj u v same forward vb
      · exact (adj v u same.symm back ub).symm
    · exact link
    · exact link.symm
  let k := 6
  let S : Calendar V := fun t =>
    if t < k then some (vertex (source p x contact (k - 1 - t))) else none
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨i, h⟩ := covers v
  obtain ⟨j,hj,ej⟩ := every i v h
  rw [← ej]
  let target : Node := (i,j)
  let age := ageFor p x contact target
  let atSource := source p x contact age
  have verification := checked p ⟨x,hx⟩ s nonzero ⟨y,hy⟩ i ⟨j,hj⟩
  change age < 6 ∧ (if age < 3 then atSource = target else step p x contact atSource target) at verification
  obtain ⟨ageLt, coversTarget⟩ := verification
  have actual : S (5 - age) = some (vertex atSource) := by
    have time : 5 - age < 6 := by omega
    have invert : 5 - (5 - age) = age := by omega
    simp [S, k, time, invert, atSource]
  have start : ActiveBy G w S (6 - age) (vertex atSource) := .source actual (by omega)
  by_cases early : age < 3
  · simp only [ite_eq_left early] at coversTarget
    rw [coversTarget] at start
    exact active_later start (by omega)
  · simp only [ite_eq_right early] at coversTarget
    rcases coversTarget with same | adj
    · rw [same] at start
      exact active_later start (by omega)
    · exact .transmit start (arcs _ _ adj) (by have delay := delays (vertex atSource); omega)

end SmallOrders
end DelayThreeCross

#print axioms DelayThreeCross.SmallOrders.calendar_of_exception
