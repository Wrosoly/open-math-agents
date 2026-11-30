import FormalConjectures.ErdosProblems.«979»

/-! Reduction of Erdős Problem 979 to the two classical low exponents and a uniform
exponent-lifting construction. -/

namespace OMA.R_Erdos979_erdos_979_R2

open Erdos979

/-- Erdős's exponent-two theorem. -/
def H1 : Prop :=
  Filter.limsup (fun n => (solutionSet n 2).encard) Filter.atTop = ⊤

/-- Erdős's exponent-three theorem. -/
def H2 : Prop :=
  Filter.limsup (fun n => (solutionSet n 3).encard) Filter.atTop = ⊤

/-- Exponent lifting: unboundedness of the number of prime-power representations at exponent
`k ≥ 3` can be lifted to exponent `k + 1`. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    Filter.limsup (fun n => (solutionSet n k).encard) Filter.atTop = ⊤ →
    Filter.limsup (fun n => (solutionSet n (k + 1)).encard) Filter.atTop = ⊤

theorem main : H1 → H2 → H3 → type_of% @Erdos979.erdos_979 := by
  intro htwo hthree hstep k hk
  rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | h3
  · simpa [H1] using htwo
  · have hall : ∀ j : ℕ,
        Filter.limsup (fun n => (solutionSet n (3 + j)).encard) Filter.atTop = ⊤ := by
      intro j
      induction j with
      | zero => simpa [H2] using hthree
      | succ j ih => simpa [Nat.add_assoc] using hstep (3 + j) (by omega) ih
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 3 + j := ⟨k - 3, by omega⟩
    exact hall j

end OMA.R_Erdos979_erdos_979_R2
