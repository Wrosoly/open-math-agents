import OMAReductions.R_Erdos885_erdos_885_R2
import Mathlib

/-- Small cases for `Erdos885.erdos_885.R2`, using explicit witnesses already in the catalogue. -/
theorem OMA.solution : OMA.R_Erdos885_erdos_885_R2.H1 := by
  intro k hk1 hk4
  interval_cases k
  · refine ⟨{1}, by simp, by simp, ?_⟩
    have hsub : ({0} : Set ℕ) ⊆
        ⋂ n ∈ ({1} : Finset ℕ), Erdos885.factorDifferenceSet n := by
      intro d hd
      simp only [Set.mem_singleton_iff] at hd
      subst d
      simp only [Set.mem_iInter, Finset.mem_singleton]
      intro n hn
      subst n
      exact Erdos885.mem_factorDifferenceSet_of_eq (b := 1) (by norm_num)
    have hfin : (⋂ n ∈ ({1} : Finset ℕ), Erdos885.factorDifferenceSet n).Finite :=
      (Erdos885.factorDifferenceSet_finite (by norm_num)).subset
        (Set.iInter₂_subset 1 (by simp))
    have h1 : ({0} : Set ℕ).ncard = 1 := by simp
    calc 1 = ({0} : Set ℕ).ncard := h1.symm
      _ ≤ _ := Set.ncard_le_ncard hsub hfin
  · exact Erdos885.erdos_885.variants.k_eq_2
  · exact Erdos885.erdos_885.variants.k_eq_3
  · exact Erdos885.erdos_885.variants.k_eq_4
