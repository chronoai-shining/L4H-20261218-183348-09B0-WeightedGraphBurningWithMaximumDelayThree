-- From wanghuan-520, CC BY 4.0. See README.md.
import Target
import Mathlib.Tactic

namespace YuWeightedBurning

private theorem activeBy_mono_round {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {S : Calendar V} {r s : ℕ} {v : V}
    (h : ActiveBy G w S r v) (hrs : r ≤ s) : ActiveBy G w S s v := by
  cases h with
  | source hs ht => exact .source hs (ht.trans hrs)
  | transmit hu edge ht => exact .transmit hu edge (ht.trans hrs)

private theorem activeBy_of_covered_sources {V : Type*} {G₁ G₂ : SimpleGraph V}
    {w₁ w₂ : V → ℕ} {S₁ S₂ : Calendar V}
    (hG : G₁ ≤ G₂) (hw : ∀ v, w₂ v ≤ w₁ v) {deadline : ℕ}
    (sources : ∀ t v, t < deadline → S₁ t = some v → ActiveBy G₂ w₂ S₂ (t+1) v)
    {r : ℕ} {v : V} (h : ActiveBy G₁ w₁ S₁ r v) (hr : r ≤ deadline) :
    ActiveBy G₂ w₂ S₂ r v := by
  induction h with
  | source sourceTime inRound =>
    exact activeBy_mono_round (sources _ _ (by omega) sourceTime) inRound
  | transmit prior edge inRound ih =>
    exact .transmit (ih (by omega)) (hG edge) (by
      exact (Nat.add_le_add_left (hw _) _).trans inRound)

private theorem activeBy_congr_prefix {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {S T : Calendar V} {k : ℕ} (agree : ∀ t < k, S t = T t)
    {r : ℕ} {v : V} (h : ActiveBy G w S r v) (hr : r ≤ k) :
    ActiveBy G w T r v :=
  activeBy_of_covered_sources le_rfl (fun _ => le_rfl)
    (fun t _ ht hs => .source ((agree t ht).symm.trans hs) le_rfl) h hr

theorem exists_legal_cover_of_calendar {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (S : Calendar V) (n : ℕ) :
    ∃ T : Calendar V, Legal G w T ∧ (∀ t ≥ n, T t = none) ∧
      ∀ t v, t < n → S t = some v → ActiveBy G w T (t+1) v := by
  classical
  induction n with
  | zero => exact ⟨fun _ => none, by simp [Legal], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨T, legal, empty, covers⟩ := ih
    cases hs : S n with
    | none =>
      refine ⟨T, legal, fun t ht => empty t (by omega), ?_⟩
      intro t v ht hv
      by_cases htn : t < n
      · exact covers t v htn hv
      · have eq : t = n := by omega
        simp [eq, hs] at hv
    | some u =>
      by_cases hactive : ActiveBy G w T n u
      · refine ⟨T, legal, fun t ht => empty t (by omega), ?_⟩
        intro t v ht hv
        by_cases htn : t < n
        · exact covers t v htn hv
        · have eq : t = n := by omega
          subst t
          have huv : u = v := Option.some.inj (hs.symm.trans hv)
          exact huv ▸ activeBy_mono_round hactive (Nat.le_succ _)
      · let U : Calendar V := fun t => if t = n then some u else T t
        have agree : ∀ t < n, T t = U t := fun t ht => by simp [U, Nat.ne_of_lt ht]
        refine ⟨U, ?_, ?_, ?_⟩
        · intro t v hv hAct
          by_cases ht : t = n
          · subst t
            have huv : u = v := by simpa [U] using hv
            subst v
            exact hactive (activeBy_congr_prefix (fun t ht => (agree t ht).symm) hAct le_rfl)
          · have htn : t < n := by
              by_contra! htn
              simp [U, ht, empty _ htn] at hv
            have hSel : T t = some v := by simpa [U, ht] using hv
            exact legal t v hSel
              (activeBy_congr_prefix (fun t ht => (agree t ht).symm) hAct htn.le)
        · intro t ht
          have hne : t ≠ n := by omega
          simp [U, hne, empty _ (by omega : n ≤ t)]
        · intro t v ht hv
          by_cases htn : t < n
          · exact activeBy_congr_prefix agree (covers t v htn hv) (by omega)
          · have eq : t = n := by omega
            subst t
            have huv : u = v := Option.some.inj (hs.symm.trans hv)
            subst v
            exact .source (by simp [U]) le_rfl

theorem completes_iff_legal_completes {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (r : ℕ) :
    (∃ S : Calendar V, Completes G w S r) ↔
      ∃ S : Calendar V, Legal G w S ∧ Completes G w S r := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨T, hT, _, covers⟩ := exists_legal_cover_of_calendar G w S r
    exact ⟨T, hT, fun v => activeBy_of_covered_sources le_rfl (fun _ => le_rfl)
      covers (hS v) le_rfl⟩
  · rintro ⟨S, _, hS⟩
    exact ⟨S, hS⟩

end YuWeightedBurning
