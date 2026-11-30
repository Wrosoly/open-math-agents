import FormalConjectures.ErdosProblems.«1158»

/-! Reduction of Erdős Problem 1158 to the graph case plus a uniform uniformity-lifting
construction. -/

namespace OMA.R_Erdos1158_erdos_1158_R2

open Filter Asymptotics

/-- Graph base case `t = 2`, for every part size `r ≥ 2`. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (((2 : ℕ) : ℝ) - (r : ℝ) ^ (1 - ((2 : ℕ) : ℝ)) - ε) ≤
      (Hypergraph.partiteExtremalNumber n 2 r : ℝ)

/-- Uniformity lifting: a lower-bound construction in uniformity `t` can be lifted to
uniformity `t + 1`, preserving the Brown-type exponent. -/
def H2 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 2 ≤ r →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤
        (Hypergraph.partiteExtremalNumber n t r : ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (((t + 1 : ℕ) : ℝ) - (r : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ)) - ε) ≤
        (Hypergraph.partiteExtremalNumber n (t + 1) r : ℝ)

theorem main : H1 → H2 → type_of% @Erdos1158.erdos_1158 := by
  intro hbase hstep t r ht hr
  have hall : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (((2 + k : ℕ) : ℝ) - (r : ℝ) ^ (1 - ((2 + k : ℕ) : ℝ)) - ε) ≤
        (Hypergraph.partiteExtremalNumber n (2 + k) r : ℝ) := by
    intro k
    induction k with
    | zero => simpa using hbase r hr
    | succ k ih => simpa [Nat.add_assoc] using hstep (2 + k) r (by omega) hr ih
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = 2 + k := ⟨t - 2, by omega⟩
  exact hall k

end OMA.R_Erdos1158_erdos_1158_R2
