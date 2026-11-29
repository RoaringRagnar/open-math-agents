import Mathlib

/-!
# A272685: every term of A272684 appears in A265432

Source: https://oeis.org/A272685

Credit: @max-otc

Fox, Logan and Sloane conjecture that every term k of A272684 occurs in A265432.
The value of A265432 at a nonnegative prefix m is the least positive t such that
both concat(1,t) and concat(m,t) are squares. The qualifying k are those from
A272671 after excluding the positive even-length zero extensions of earlier terms.

Source for the least-suffix condition: https://oeis.org/A265432
-/

namespace OMA.S_oeis_a272685

/-- Number of decimal digits, with 0 having one digit. -/
def len (m : ℕ) : ℕ := if m = 0 then 1 else (Nat.digits 10 m).length

/-- Decimal concatenation of a and b. -/
def cat (a b : ℕ) : ℕ := a * 10 ^ len b + b

/-- Membership in A272671: k > 0 with concat(1,k) a square. -/
def InA272671 (k : ℕ) : Prop := 0 < k ∧ IsSquare (cat 1 k)

/-- Membership in A272684: in A272671 and not 100^j times a term of A272671, j ≥ 1. -/
def InA272684 (k : ℕ) : Prop :=
  InA272671 k ∧ ¬ ∃ j k' : ℕ, 1 ≤ j ∧ InA272671 k' ∧ k = 100 ^ j * k'

/-- Positive suffixes giving squares both after 1 and after the specified prefix. -/
def squareSuffixes (m : ℕ) : Set ℕ := {t | InA272671 t ∧ IsSquare (cat m t)}

theorem main : ∀ k : ℕ, InA272684 k → ∃ m : ℕ, IsLeast (squareSuffixes m) k := by
  sorry

end OMA.S_oeis_a272685
