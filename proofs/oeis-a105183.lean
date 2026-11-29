import OMAStatements.S_oeis_a105183

-- Disproof of the published asymptotic scale in OEIS A105183.
-- Credit: @RoaringRagnar

open OMA.S_oeis_a105183

private theorem scale_le_sequence {c : ℝ} (h₀ : 0 ≤ c) (h₂ : c ≤ 2) (n : ℕ) :
    scale c n ≤ (a n : ℝ) := by
  induction n with
  | zero => simpa [scale, a] using h₂
  | succ n ih =>
    have hs : 0 ≤ scale c n := pow_nonneg h₀ _
    have hsq := mul_self_le_mul_self hs ih
    have hstep : scale c (n+1) = scale c n * scale c n := by
      simp [scale, pow_succ, pow_mul]
    rw [hstep, a]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (a n)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105183.main) := by
  rintro ⟨c, hlo, hhi, tail, hexp⟩
  have h₀ : 0 ≤ c := le_trans (by positivity) hlo
  have h₂ : c ≤ 2 := hhi.le.trans (by norm_num [decimalDigits])
  have lim := hexp 0
  simp only [truncation, Finset.range_zero, Finset.sum_empty, sub_zero,
    Nat.mul_zero, Nat.zero_sub, pow_zero, mul_one] at lim
  have hhalf : (1/2 : ℝ) ≤ 0 := ge_of_tendsto' lim fun n => by
    linarith [scale_le_sequence h₀ h₂ n]
  norm_num at hhalf
