import Mathlib

open scoped BigOperators

def tourNext {t : ℕ} (i : Fin t) : Fin t :=
  ⟨(i.val+1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A tour lists every site once cyclically and selects distinct labelled
track edges. A tour on two sites uses a pair of parallel track edges. -/
def isTrackTour {t : ℕ} {E : Type} [DecidableEq E] (ends : E → Sym2 (Fin t))
    (T : Finset E) : Prop :=
  ∃ (sites : Equiv.Perm (Fin t)) (track : Fin t → E), Function.Injective track ∧
    T = Finset.univ.image track ∧
    ∀ i, ends (track i) = s(sites i, sites (tourNext i))

def wishpool_target_prop : Prop :=
  ∀ (t : ℕ), 2 ≤ t → ∀ (E : Type) [Fintype E] [DecidableEq E],
    ∀ (ends : E → Sym2 (Fin t)) (wt : E → ℤ) (occupied : Finset E) (c : ℤ),
      Fintype.card E = 2 * t → (t : ℤ) < c →
      (∑ e, wt e) = 2 * c →
      (∀ e, e ∉ occupied → wt e ≤ 1) →
      (∀ T, isTrackTour ends T → (∑ e ∈ T, wt e) ≤ c) →
      ∀ T, isTrackTour ends T →
        (isTrackTour ends (Finset.univ \ T) →
          (∑ e ∈ T, wt e) = c ∧ (∑ e ∈ Finset.univ \ T, wt e) = c) ∧
        ¬ occupied ⊆ T
