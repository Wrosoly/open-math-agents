import OMAReductions.R_OeisA262824_conjecture_2_R1
import Mathlib

-- Reduction OeisA262824.conjecture_2.R1.H2.R1 of step OeisA262824.conjecture_2.R1.H2
-- Credit: @Wrosoly

/-!
Separate the remaining tail into a kernel-checkable finite witness band and the two parity
classes of the asymptotic tail. Even and odd targets have different residue constraints for a
sum containing both a square and a fourth power, so the two tail hypotheses are the natural
places for different residue/covering constructions.
-/

namespace OMA.R_OeisA262824_conjecture_2_R1_H2_R1

/-- Finite witness band immediately above the already treated initial segment. -/
def H1 : Prop :=
  ∀ n : ℕ, 4999 < n → n ≤ 20000 →
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4

/-- Even asymptotic tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → Even n →
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4

/-- Odd asymptotic tail. -/
def H3 : Prop :=
  ∀ n : ℕ, 20000 < n → Odd n →
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4

theorem main : H1 → H2 → H3 → OMA.R_OeisA262824_conjecture_2_R1.H2 := by
  intro hfin heven hodd n hn
  by_cases hsmall : n ≤ 20000
  · exact hfin n hn hsmall
  · have hlarge : 20000 < n := by omega
    rcases Nat.even_or_odd n with hp | hp
    · exact heven n hlarge hp
    · exact hodd n hlarge hp

end OMA.R_OeisA262824_conjecture_2_R1_H2_R1
