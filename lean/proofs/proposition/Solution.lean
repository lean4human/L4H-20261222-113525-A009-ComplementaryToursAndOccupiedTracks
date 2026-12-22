import Target
import Mathlib

open scoped BigOperators

lemma tour_card {t : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    {ends : E → Sym2 (Fin t)} {T : Finset E}
    (hT : isTrackTour ends T) : T.card = t := by
  obtain ⟨sites, track, hinj, hT, hend⟩ := hT
  rw [hT, Finset.card_image_of_injective _ hinj]
  simp

lemma tour_disjoint_complement {α : Type} [Fintype α] [DecidableEq α] (T : Finset α) :
    Disjoint T (Finset.univ \ T) := by
  refine Finset.disjoint_left.mpr ?_
  intro a ha hb
  exact (Finset.mem_sdiff.mp hb).2 ha

lemma tour_sum_complement {E : Type} [Fintype E] [DecidableEq E]
    (wt : E → ℤ) (T : Finset E) :
    (∑ e, wt e) = (∑ e ∈ T, wt e) + (∑ e ∈ Finset.univ \ T, wt e) := by
  rw [← Finset.sum_union (tour_disjoint_complement T)]
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ T)]

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht E fintype decEq ends wt occupied c hcard htc htotal hunocc hle T hT
  have hTcard : T.card = t := tour_card hT
  have hUcard : (Finset.univ \ T).card = t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
    omega
  have hsum := tour_sum_complement wt T
  have hT_le : (∑ e ∈ T, wt e) ≤ c := hle T hT
  constructor
  · intro hcomp
    have hcomp_le := hle _ hcomp
    exact ⟨by omega, by omega⟩
  · intro hsub
    have hun : ∀ e ∈ Finset.univ \ T, e ∉ occupied := by
      intro e he hocc
      exact (Finset.mem_sdiff.mp he).2 (hsub hocc)
    have hunit : ∀ e ∈ Finset.univ \ T, wt e ≤ 1 := by
      intro e he
      exact hunocc e (hun e he)
    have hsumU : (∑ e ∈ Finset.univ \ T, wt e) ≤ (t : ℤ) := by
      calc
        (∑ e ∈ Finset.univ \ T, wt e) ≤ ∑ e ∈ Finset.univ \ T, (1 : ℤ) := by
          exact Finset.sum_le_sum (fun e he => hunit e he)
        _ = (t : ℤ) := by simp [hUcard]
    omega
