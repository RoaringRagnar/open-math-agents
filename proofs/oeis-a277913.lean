import OMAStatements.S_oeis_a277913

-- Credit: @RoaringRagnar

open OMA.S_oeis_a277913

/-- One less than a square has fundamental ordinate one. -/
private theorem near_square (k : ℕ) (hk : 0 < k) : qualifies (k*(k+2)) := by
  refine ⟨by positivity, ?_, 1, ?_, one_dvd _⟩
  · rintro ⟨x, hx⟩
    by_cases h : x ≤ k
    · have := Nat.mul_self_le_mul_self h
      nlinarith
    · have := Nat.mul_self_le_mul_self (show k+1 ≤ x by omega)
      nlinarith
  · constructor
    · exact ⟨by decide, k+1, by ring⟩
    · intro y hy
      exact hy.1

private theorem infinitely_many : (Set.ofPred qualifies).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  exact ⟨(n+1)*(n+3), near_square (n+1) (by omega), by nlinarith⟩

/-- Bound the next term by placing a qualifying number just above the current term. -/
private theorem next_upper (n : ℕ) :
    term (n+1) ≤ ((term n).sqrt+1)*((term n).sqrt+3) := by
  let r := (term n).sqrt
  have hmem : qualifies ((r+1)*(r+3)) := near_square (r+1) (by omega)
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := qualifies) hmem
  change term i = _ at hi
  have hmono : StrictMono term := Nat.nth_strictMono infinitely_many
  have hlt : term n < (r+1)*(r+3) := by
    have := Nat.lt_succ_sqrt' (term n)
    change term n < (r+1)^2 at this
    nlinarith
  have hni : n < i := hmono.lt_iff_lt.mp (hi ▸ hlt)
  exact (hmono.monotone hni).trans hi.le

theorem OMA.solution : type_of% @OMA.S_oeis_a277913.main := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (7 / ε)
  refine ⟨(M+1)^2, ?_⟩
  intro n hn
  have hmono : StrictMono term := Nat.nth_strictMono infinitely_many
  have hsize : n ≤ term n := hmono.id_le n
  let r := (term n).sqrt
  have hrM : M+1 ≤ r := Nat.le_sqrt'.mpr (hn.trans hsize)
  have hrsq : r^2 ≤ term n := Nat.sqrt_le' _
  have hu := next_upper n
  change term (n+1) ≤ (r+1)*(r+3) at hu
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hlarge : (7 : ℝ) < ε*r := by
    have hm : (7 : ℝ) < (M : ℝ)*ε := (div_lt_iff₀ hε).mp hM
    have hmr : (M : ℝ) ≤ r := by exact_mod_cast (show M ≤ r by omega)
    nlinarith [mul_le_mul_of_nonneg_left hmr hε.le]
  have hs : (r : ℝ)^2 ≤ term n := by exact_mod_cast hrsq
  have hupper : (term (n+1) : ℝ) ≤ ((r : ℝ)+1)*(r+3) := by exact_mod_cast hu
  have hpos : 0 < (term n : ℝ) := by nlinarith [sq_nonneg ((r : ℝ)-1)]
  have hlo : (term n : ℝ) ≤ term (n+1) := by exact_mod_cast hmono.monotone (Nat.le_succ n)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((one_le_div hpos).mpr hlo))]
  apply (sub_lt_iff_lt_add).mpr
  apply (div_lt_iff₀ hpos).mpr
  nlinarith [mul_lt_mul_of_pos_right hlarge (by linarith : (0:ℝ)<r),
    mul_le_mul_of_nonneg_left hs hε.le]
