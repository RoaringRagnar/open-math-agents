import FormalConjectures.OEIS.«120424»

/-!
# Consecutive differences in the half-Fibonacci sequence

A power of two in the halved sequence creates a gap that is halved at each subsequent
average update until it is one. Conversely, every sufficiently late unit difference results
from a power of two at the start of that run. This isolates the recurrence argument from
the remaining infinitude question about powers of two.
-/

namespace OMA.R_OeisA120424_conjecture2_R2

open OeisA120424

/-- The exact indices of noninitial adjacent unit differences. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  ((a (n + 1) = a n + 1 ∨ a n = a (n + 1) + 1) ↔
    ∃ k e : ℕ, 0 < e ∧ n = k + e + 2 ∧ f (a k) = 2 ^ e)

/-- The halved sequence takes nontrivial power-of-two values infinitely often. -/
def H2 : Prop := Set.Infinite {k : ℕ | ∃ e : ℕ, 0 < e ∧ f (a k) = 2 ^ e}

theorem main : H1 → H2 → type_of% @OeisA120424.conjecture2 := by
  intro bridge unbounded finite
  obtain ⟨M, hM⟩ := finite.bddAbove
  have hw : ∃ k > M, ∃ e : ℕ, 0 < e ∧ f (a k) = 2 ^ e := by
    by_contra! h
    apply unbounded
    refine (Set.finite_Iic M).subset ?_
    rintro k ⟨e, he, hk⟩
    exact Nat.le_of_not_gt fun hh => h k hh e he hk
  obtain ⟨k, hk, e, he, hp⟩ := hw
  have hlate : 3 ≤ k + e + 2 := by omega
  have hdiff := (bridge (k + e + 2) hlate).2 ⟨k, e, he, rfl, hp⟩
  exact Nat.not_le_of_gt (show M < k + e + 2 by omega) (hM hdiff)

end OMA.R_OeisA120424_conjecture2_R2
