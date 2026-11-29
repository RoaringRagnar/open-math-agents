import Mathlib

/-!
# Barker's formulas for increasing n by 5 arrays, OEIS A181192

Source: https://oeis.org/A181192, arrays of R. H. Hardin and conjectured
formulas of Colin Barker (February 2018).
-/
namespace OMA.S_oeis_a181192

/-- Heights of the five filled column prefixes after placing the smallest
entries. The row condition says heights weakly decrease. The descending
left diagonal condition says adjacent heights differ by at most one.
Column order holds by construction, and descending right diagonal order
follows from row and column order. -/
def allowed (h : Fin 5 → ℕ) : Bool :=
  decide (∀ i : Fin 4, h i.succ ≤ h i.castSucc ∧ h i.castSucc ≤ h i.succ+1)

def addCell (h : Fin 5 → ℕ) (c i : Fin 5) : ℕ := h i + if i=c then 1 else 0

/-- Each choice of a column places the next integer. Ending with equal
heights after 5n moves fills precisely an n by 5 rectangle. Every
admissible filling gives exactly one such order of column choices. -/
def completions : ℕ → (Fin 5 → ℕ) → ℕ
  | 0, h => if ∀ i, h i = h 4 then 1 else 0
  | t+1, h => ∑ c : Fin 5,
      if allowed (addCell h c) then completions t (addCell h c) else 0

def count (n : ℕ) := completions (5*n) (fun _ => 0)

/-- The OEIS sequence starts at n=1, so the series has zero constant
coefficient. The denominator below has constant coefficient one. -/
noncomputable def series : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n=0 then 0 else (count n : ℚ)

theorem main :
    (let X : PowerSeries ℚ := PowerSeries.X
     series * ((1-2*X)*(1-22*X-4*X^2)) = X*(1-10*X-6*X^2)) ∧
    ∀ n : ℕ, 0<n → (count n : ℝ) =
      (2:ℝ)^n/4 + ((11-5*Real.sqrt 5)^n*(2+Real.sqrt 5) +
        (-2+Real.sqrt 5)*(11+5*Real.sqrt 5)^n)/(4*Real.sqrt 5) := by
  sorry

end OMA.S_oeis_a181192
