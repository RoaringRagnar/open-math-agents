import OMAStatements.S_oeis_a232248

open OMA.S_oeis_a232248 Finset
namespace RandomCycle

/-- The expected length increases by the positive second-kind Cauchy number
divided by the factorial. This identifies both the correct normalization
and the upper limit of summation. -/
theorem increment (n : ℕ) :
    expected (n+2) = expected (n+1) + cauchy (n+1) / (n+1).factorial := by
  let m := n+1
  have row : ∀ j, ((m+1).stirlingFirst (j+1):ℚ) / (j+1) =
      (m:ℚ) * ((m.stirlingFirst (j+1):ℚ)/(j+1)) + (m.stirlingFirst j:ℚ)/(j+1) := by
    intro j
    rw [Nat.stirlingFirst_succ_succ]
    push_cast
    ring
  have extra : m.stirlingFirst (m+1)=0 := Nat.stirlingFirst_eq_zero_of_lt (by omega)
  have splitSum : (∑ j ∈ range (m+1), ((m+1).stirlingFirst (j+1):ℚ)/(j+1)) =
      (m:ℚ)*(∑ j ∈ range m,(m.stirlingFirst (j+1):ℚ)/(j+1)) + cauchy m := by
    simp_rw [row]
    rw [sum_add_distrib, ← mul_sum, sum_range_succ (f:=fun j => (m.stirlingFirst (j+1):ℚ)/(j+1))]
    simp [extra,cauchy]
  change (∑ j ∈ range (m+1), ((m+1).stirlingFirst (j+1):ℚ)/(j+1)) / (m.factorial:ℚ) =
    (∑ j ∈ range m, (m.stirlingFirst (j+1):ℚ)/(j+1)) / (n.factorial:ℚ) + cauchy m / m.factorial
  rw [splitSum]
  change _ / ((n+1).factorial:ℚ) = _ + _ / ((n+1).factorial:ℚ)
  rw [Nat.factorial_succ]; push_cast
  have hp : (n.factorial:ℚ) ≠ 0 := by positivity
  dsimp only [m]
  push_cast
  field_simp

theorem corrected (n : ℕ) :
    expected (n+1) = ∑ k ∈ range (n+1), cauchy k / k.factorial := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [increment,ih]
    exact (sum_range_succ (fun k : ℕ => cauchy k / k.factorial) (n+1)).symm

-- Shifting the proposed upper limit alone still gives the wrong denominator.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem shifted_counterexample :
    (expected 17).den = 2462451425280000 ∧
    (proposed 16).den = 32011868528640000 := by decide +kernel

end RandomCycle

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a232248.main) := by
  intro h
  have counter : (expected 1).den ≠ (proposed 1).den := by decide +kernel
  exact counter (h 1 (by decide))
