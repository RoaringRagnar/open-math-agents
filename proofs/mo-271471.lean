import OMAStatements.S_mo_271471

open OMA.S_mo_271471

-- Moving the midpoint from two successes to one gives a whole interval
-- of counterexamples, with an exact polynomial for the difference.
private theorem difference (d : ℝ) :
    score 4 (1/4-d/2) d - score 4 ((1-d)/2) d =
      3/64 - (3*d/16 + 3*d^2/8 + d^3/4 + 5*d^4/8) := by
  have h1 : ((1/4-d/2)+d/2)*4 = 1 := by ring
  have h2 : ((1-d)/2+d/2)*4 = 2 := by ring
  unfold score
  push_cast
  simp only [h1,h2]
  norm_num [Finset.sum_range_succ, mass, Nat.choose] <;> ring

private theorem offCenter (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/8) :
    score 4 ((1-d)/2) d < score 4 (1/4-d/2) d := by
  have h : 3*d/16 + 3*d^2/8 + d^3/4 + 5*d^4/8 ≤
      3*(1/8:ℝ)/16 + 3*(1/8:ℝ)^2/8 + (1/8:ℝ)^3/4 + 5*(1/8:ℝ)^4/8 := by
    gcongr
  linarith [difference d]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271471.main) := by
  intro central
  have h := central 4 (by decide) (1/8) (by norm_num) (by norm_num) (1/4-(1/8)/2)
    (by norm_num) (by norm_num)
  exact (offCenter (1/8) (by norm_num) le_rfl).not_ge h
