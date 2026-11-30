import OMAReductions.R_oeis_a332541_R2

/-!
The exact polynomial moments give the reciprocal formula for Gregory coefficients.
A finite logarithm identity at two supplies the required congruences for the scaled
coefficients. The resulting denominator valuation gives the prime-factor bound.
-/


open Finset
open OMA.S_oeis_a332541

namespace GregoryDenominatorSupport

private def Supported (N : ℕ) (x : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x.den → p ≤ N

private lemma supported_mono {N M : ℕ} {x : ℚ} (h : Supported N x) (hm : N ≤ M) :
    Supported M x := fun p hp hd => (h p hp hd).trans hm

private lemma supported_int (N : ℕ) (x : ℤ) : Supported N (x : ℚ) := by
  intro p hp hd
  simp [Rat.den_intCast, hp.not_dvd_one] at hd

private lemma supported_add {N : ℕ} {x y : ℚ} (hx : Supported N x) (hy : Supported N y) :
    Supported N (x+y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd x y))).elim (hx p hp) (hy p hp)

private lemma supported_mul {N : ℕ} {x y : ℚ} (hx : Supported N x) (hy : Supported N y) :
    Supported N (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp (hd.trans (Rat.mul_den_dvd x y))).elim (hx p hp) (hy p hp)

private lemma supported_sum {α : Type*} (N : ℕ) (s : Finset α) (f : α → ℚ)
    (hf : ∀ i ∈ s, Supported N (f i)) : Supported N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supported_int N 0
  | insert a s ha ih =>
      rw [sum_insert ha]
      exact supported_add (hf a (mem_insert_self _ _))
        (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma int_div_nat_den_dvd (a : ℤ) (b : ℕ) : ((a : ℚ)/(b : ℚ)).den ∣ b := by
  have h := Rat.den_dvd a (b : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast] at h
  exact Int.natCast_dvd_natCast.mp h

private lemma supported_small_inv {N b : ℕ} (hb : 0 < b) (hBN : b ≤ N) :
    Supported N (b : ℚ)⁻¹ := by
  intro p hp hd
  rw [inv_eq_one_div] at hd
  have hh := hd.trans (by simpa using int_div_nat_den_dvd 1 b)
  exact (Nat.le_of_dvd hb hh).trans hBN

private lemma supported_factorial_inv (n : ℕ) : Supported n (n.factorial : ℚ)⁻¹ := by
  intro p hp hd
  rw [inv_eq_one_div] at hd
  exact hp.dvd_factorial.mp (hd.trans (by simpa using int_div_nat_den_dvd 1 n.factorial))

private lemma supported_g (n : ℕ) : Supported (n+1) (g n) := by
  unfold g
  rw [div_eq_mul_inv]
  refine supported_mul (supported_mul ?_ ?_) (supported_mono (supported_factorial_inv n) (by omega))
  · simpa only [Int.cast_neg, Int.cast_pow, Int.cast_one] using supported_int (n+1) (-(-1)^n)
  · apply supported_sum
    intro j hj
    have h := (mem_Icc.mp hj).2
    rw [div_eq_mul_inv, ← Nat.cast_add_one]
    exact supported_mul (supported_int _ (s n j)) (supported_small_inv (by omega) (by omega))

/-- Every prime in the nth denominator is at most n+3. -/
theorem prime_le {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ a n) : p ≤ n+3 := by
  unfold a at hd
  rw [if_neg hn.ne'] at hd
  have h : Supported (n+3) (2 * (∑ k ∈ Icc 1 n, g k * g (n + 2 - k)) / (n+1)) := by
    rw [div_eq_mul_inv, ← Nat.cast_add_one]
    refine supported_mul (supported_mul ?_ ?_) (supported_small_inv (by omega) (by omega))
    · simpa using supported_int (n+3) 2
    · apply supported_sum
      intro k hk
      have hkn := (mem_Icc.mp hk).2
      exact supported_mul (supported_mono (supported_g k) (by omega))
        (supported_mono (supported_g (n+2-k)) (by omega))
  exact h p hp hd

end GregoryDenominatorSupport



open Polynomial Finset
open OMA.S_oeis_a332541

namespace GregoryFallingMoment

noncomputable section

private lemma coeff_desc (n k : ℕ) : (descPochhammer ℚ n).coeff k = (s n k : ℚ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [s, Polynomial.coeff_one]
  | succ n ih =>
    cases k with
    | zero => simp [s, coeff_zero_eq_eval_zero]
    | succ k =>
      rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X,
        ← C_eq_natCast, coeff_mul_C, ih, ih, s]
      push_cast
      ring

private def moment : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun k => LinearMap.lsmul ℚ ℚ ((k+1 : ℚ)⁻¹)

private lemma moment_monomial (n : ℕ) (c : ℚ) :
    moment (monomial n c) = c / (n+1 : ℚ) := by
  simp [moment, Polynomial.lsum_apply, Polynomial.sum_monomial_index, div_eq_mul_inv, mul_comm]

private lemma moment_derivative (p : ℚ[X]) :
    moment p.derivative = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, map_add, hp, hq, eval_add, eval_add]
    ring
  | monomial n c =>
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_monomial, Nat.succ_sub_one, moment_monomial]
      simp only [eval_monomial, one_pow, mul_one, zero_pow n.succ_ne_zero,
        mul_zero, sub_zero, Nat.cast_succ]
      have h : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp

private def scale (n : ℕ) : ℚ := (-1)^n / (n.factorial : ℚ)
private def falling (n : ℕ) : ℚ[X] := C (scale n) * descPochhammer ℚ n

private lemma scale_step (n : ℕ) : ((n : ℚ)+1) * scale (n+1) = -scale n := by
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ)+1) ≠ 0 := by positivity
  unfold scale
  rw [Nat.factorial_succ]
  push_cast
  rw [pow_succ]
  field_simp

private lemma falling_step (n : ℕ) :
    C ((n : ℚ)+1) * falling (n+1) = (C (n : ℚ) - X) * falling n := by
  unfold falling
  rw [descPochhammer_succ_right]
  have h : C ((n : ℚ)+1) * C (scale (n+1)) = C (-scale n) := by
    rw [← C_mul, scale_step]
  calc
    _ = (C ((n : ℚ)+1) * C (scale (n+1))) * descPochhammer ℚ n * (X - C (n : ℚ)) := by
      rw [C_eq_natCast]
      ring
    _ = _ := by rw [h, map_neg]; ring

private lemma falling_coeff (n k : ℕ) : (falling n).coeff k = scale n * (s n k : ℚ) := by
  simp [falling, coeff_desc]

private def logConvolution (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range n, C (((n-k : ℕ) : ℚ)⁻¹) * falling k

private lemma convolution_succ (n : ℕ) :
    logConvolution (n+1) =
      (∑ k ∈ range n, C (((n-k : ℕ) : ℚ)⁻¹) * falling (k+1)) +
        C (((n : ℚ)+1)⁻¹) * falling 0 := by
  unfold logConvolution
  rw [sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.cast_add, Nat.cast_one]

private lemma convolution_term (n k : ℕ) (hk : k < n) :
    C ((n : ℚ)+1) * (C (((n-k : ℕ) : ℚ)⁻¹) * falling (k+1)) -
      (C (n : ℚ) - X) * (C (((n-k : ℕ) : ℚ)⁻¹) * falling k) =
        falling (k+1) - falling k := by
  have hcast : C ((n-k : ℕ) : ℚ) = C (n : ℚ) - C (k : ℚ) := by
    rw [Nat.cast_sub hk.le, map_sub]
  have hne : ((n-k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hk).ne'
  have hone : C (((n-k : ℕ) : ℚ)⁻¹) * C ((n-k : ℕ) : ℚ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hne, map_one]
  calc
    _ = C (((n-k : ℕ) : ℚ)⁻¹) *
        ((C ((k : ℚ)+1) * falling (k+1) - (C (k : ℚ)-X) * falling k) +
          C ((n-k : ℕ) : ℚ) * (falling (k+1) - falling k)) := by
      rw [hcast, map_add, map_add]
      ring
    _ = _ := by
      rw [falling_step, sub_self, zero_add, ← mul_assoc, hone, one_mul]

private lemma conv_telescopes (n : ℕ) :
    (∑ k ∈ range n, (falling (k+1) - falling k)) = falling n - falling 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

private lemma conv_step (n : ℕ) :
    C ((n : ℚ)+1) * logConvolution (n+1) - (C (n : ℚ)-X) * logConvolution n = falling n := by
  have hne : ((n : ℚ)+1) ≠ 0 := by positivity
  have hone : C ((n : ℚ)+1) * C (((n : ℚ)+1)⁻¹) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hne, map_one]
  rw [convolution_succ]
  conv_lhs => congr; rfl; rw [logConvolution]
  rw [mul_add, mul_sum, mul_sum, ← mul_assoc _ _ (falling 0), hone, one_mul]
  have hsum := sum_congr (s₁ := range n) rfl fun k hk => convolution_term n k (mem_range.mp hk)
  rw [sum_sub_distrib, conv_telescopes] at hsum
  linear_combination hsum

private lemma falling_derivative (n : ℕ) :
    (falling n).derivative = -logConvolution n := by
  induction n with
  | zero => simp [falling, scale, logConvolution]
  | succ n ih =>
    have h := congrArg derivative (falling_step n)
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X,
      zero_sub, neg_mul, one_mul, ih] at h
    apply mul_left_cancel₀ (a := C ((n : ℚ)+1)) (C_ne_zero.mpr (by positivity))
    rw [h, mul_neg]
    have hc := conv_step n
    linear_combination hc

private lemma moment_logConvolution (n : ℕ) :
    moment (logConvolution n) = (falling n).eval 0 - (falling n).eval 1 := by
  have h := moment_derivative (falling n)
  rw [falling_derivative, map_neg] at h
  linear_combination -h

private lemma falling_eval (n k : ℕ) : (falling n).eval (k : ℚ) = scale n * (k.descFactorial n : ℚ) := by
  rw [falling, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]

private lemma moment_conv_value (n : ℕ) :
    moment (logConvolution n) = if n = 1 then 1 else 0 := by
  rw [moment_logConvolution]
  cases n with
  | zero => simp [falling, scale]
  | succ n =>
    cases n with
    | zero => norm_num [falling, scale, descPochhammer_one]
    | succ n =>
      have h0 : 0 < n+1+1 := by omega
      have h1 : 1 < n+1+1 := by omega
      have h0' := falling_eval (n+1+1) 0
      have h1' := falling_eval (n+1+1) 1
      push_cast at h0' h1'
      rw [h0', h1', Nat.descFactorial_of_lt h0, Nat.descFactorial_of_lt h1]
      simp

/-- The positive logarithm coefficients, i.e. the coefficients of `-log(1-X)`. -/
def positiveLog : PowerSeries ℚ := PowerSeries.mk fun n => ((n : ℚ)⁻¹)

/-- The coefficient series of the moments of the signed falling factorials. -/
def gregory : PowerSeries ℚ := PowerSeries.mk fun n => moment (falling n)

theorem gregory_mul_log : gregory * positiveLog = (PowerSeries.X : PowerSeries ℚ) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_X, ← moment_conv_value n]
  simp only [gregory, positiveLog, PowerSeries.coeff_mk]
  rw [sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, inv_zero, mul_zero, add_zero]
  unfold logConvolution
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

private lemma falling_natDegree_le (n : ℕ) : (falling n).natDegree ≤ n := by
  unfold falling
  exact Polynomial.natDegree_mul_le.trans (by simp [descPochhammer_natDegree])

/-- The moments recover the coefficients in the exact OEIS definition. -/
theorem gregory_coeff {n : ℕ} (hn : 0 < n) : PowerSeries.coeff n gregory = -g n := by
  have hsize : (falling n).natDegree < n+1 := Nat.lt_succ_of_le (falling_natDegree_le n)
  unfold gregory
  rw [PowerSeries.coeff_mk]
  change (falling n).sum (fun k q => (k+1 : ℚ)⁻¹ * q) = _
  rw [Polynomial.sum_over_range' _ (by simp) _ hsize]
  simp only [falling_coeff]
  have hsub : Icc 1 n ⊆ range (n+1) := fun i hi => mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
  have hsum : (∑ k ∈ Icc 1 n, (k+1 : ℚ)⁻¹ * (scale n * (s n k : ℚ))) =
      ∑ k ∈ range (n+1), (k+1 : ℚ)⁻¹ * (scale n * (s n k : ℚ)) := by
    apply sum_subset hsub
    intro k hk hnot
    have h0 : k = 0 := by
      have hk' := mem_range.mp hk
      simp only [mem_Icc, not_and_or] at hnot
      omega
    subst k
    cases n with
    | zero => omega
    | succ n => simp [s]
  rw [← hsum]
  have heach (k : ℕ) : (k+1 : ℚ)⁻¹ * (scale n * (s n k : ℚ)) =
      scale n * ((s n k : ℚ) / (k+1 : ℚ)) := by
    rw [div_eq_mul_inv]
    ring
  simp_rw [heach]
  rw [← mul_sum]
  unfold scale g
  ring

@[simp] theorem gregory_coeff_zero : PowerSeries.coeff 0 gregory = 1 := by
  rw [gregory, PowerSeries.coeff_mk]
  have h : falling 0 = monomial 0 1 := by simp [falling, scale, monomial_zero_left]
  rw [h, moment_monomial]
  norm_num

private abbrev PSX : PowerSeries ℚ := PowerSeries.X
private abbrev PSderiv := PowerSeries.derivative ℚ

private lemma positiveLog_derivative_coeff (n : ℕ) :
    PowerSeries.coeff n (PSderiv positiveLog) = 1 := by
  rw [PowerSeries.coeff_derivative, positiveLog, PowerSeries.coeff_mk]
  rw [Nat.cast_add, Nat.cast_one]
  exact inv_mul_cancel₀ (by positivity)

private lemma coeff_X_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n+1) (PSX * f) = PowerSeries.coeff n f := by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul f 1 n

private lemma coeff_X_zero (f : PowerSeries ℚ) : PowerSeries.coeff 0 (PSX * f) = 0 := by
  simp [PSX, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma positiveLog_derivative_mul : (1-PSX) * PSderiv positiveLog = 1 := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, coeff_X_zero, positiveLog_derivative_coeff, sub_zero]
    simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_X_succ, positiveLog_derivative_coeff,
      positiveLog_derivative_coeff, sub_self]
    simp [PowerSeries.coeff_one]

theorem gregory_square : gregory ^ 2 = (1-PSX) * (gregory - PSX * PSderiv gregory) := by
  have h := congrArg PSderiv gregory_mul_log
  rw [Derivation.leibniz, PowerSeries.derivative_X] at h
  simp only [smul_eq_mul] at h
  calc
    _ = gregory ^ 2 * ((1-PSX) * PSderiv positiveLog) := by rw [positiveLog_derivative_mul, mul_one]
    _ = (1-PSX) * (gregory * (gregory * PSderiv positiveLog + positiveLog * PSderiv gregory)
          - PSX * PSderiv gregory) := by
      have hl : gregory * positiveLog = PSX := gregory_mul_log
      rw [← hl]
      ring
    _ = _ := by rw [h, mul_one]

private lemma coeff_differential (m : ℕ) :
    PowerSeries.coeff (m+1) ((1-PSX) * (gregory - PSX * PSderiv gregory)) =
      (1 - ((m+1 : ℕ) : ℚ)) * PowerSeries.coeff (m+1) gregory -
        (1 - (m : ℚ)) * PowerSeries.coeff m gregory := by
  rw [sub_mul, one_mul, map_sub, coeff_X_succ, map_sub, map_sub, coeff_X_succ,
    PowerSeries.coeff_derivative]
  cases m with
  | zero => rw [coeff_X_zero]; norm_num
  | succ m => rw [coeff_X_succ, PowerSeries.coeff_derivative]; push_cast; ring

private lemma gregory_one : g 1 = 1/2 := by
  norm_num [g, s, Finset.Icc_self]

theorem gregory_diagonal {n : ℕ} (hn : 0 < n) :
    2 * (∑ k ∈ Icc 1 n, g k * g (n+2-k)) / ((n : ℚ)+1) =
      (2 * ((n : ℚ)+3) * g (n+2) - (2 * (n : ℚ)+1) * g (n+1)) / ((n : ℚ)+1) := by
  have hsq := congrArg (PowerSeries.coeff (n+2)) gregory_square
  rw [coeff_differential, pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hsq
  rw [sum_range_succ, sum_range_succ] at hsq
  let f := fun k : ℕ => PowerSeries.coeff k gregory * PowerSeries.coeff (n+2-k) gregory
  have h0 : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  have hs : (range (n+1)).erase 0 = Icc 1 n := by
    ext k
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  have hsplit : (∑ k ∈ range (n+1), f k) = (∑ k ∈ Icc 1 n, f k) + f 0 := by
    rw [← hs]
    exact (sum_erase_add _ f h0).symm
  have hl : (∑ k ∈ Icc 1 n, f k) = ∑ k ∈ Icc 1 n, g k * g (n+2-k) := by
    apply sum_congr rfl
    intro k hk
    have hkl := (mem_Icc.mp hk).1
    have hku := (mem_Icc.mp hk).2
    dsimp [f]
    rw [gregory_coeff (by omega : 0 < k), gregory_coeff (by omega : 0 < n+2-k)]
    ring
  change (∑ k ∈ range (n+1), f k) + f (n+1) + f (n+2) = _ at hsq
  rw [hsplit, hl] at hsq
  dsimp [f] at hsq
  have ht : n+2-(n+1) = 1 := by omega
  simp only [Nat.sub_self, ht, gregory_coeff_zero] at hsq
  rw [gregory_coeff (by omega : 0 < n+2), gregory_coeff (by omega : 0 < n+1),
    gregory_coeff (by decide : 0 < 1), gregory_one] at hsq
  push_cast at hsq
  congr 1
  linear_combination 2 * hsq

end

end GregoryFallingMoment



open Finset

namespace GregoryBinaryValuation

private instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Divisibility by a power of two in the rationals integral at two. -/
def Divisible (r : ℕ) (x : ℚ) : Prop := x = 0 ∨ (r : ℤ) ≤ padicValRat 2 x

@[simp] theorem zero (r : ℕ) : Divisible r 0 := Or.inl rfl

theorem lower {r s : ℕ} {x : ℚ} (h : Divisible r x) (hrs : s ≤ r) : Divisible s x :=
  h.imp_right fun hx => (by exact_mod_cast hrs : (s : ℤ) ≤ r).trans hx

theorem neg {r : ℕ} {x : ℚ} (h : Divisible r x) : Divisible r (-x) := by
  rcases h with (rfl | hx)
  · simp
  · exact Or.inr (by simpa using hx)

theorem add {r : ℕ} {x y : ℚ} (hx : Divisible r x) (hy : Divisible r y) :
    Divisible r (x+y) := by
  rcases hx with (rfl | hx)
  · simpa using hy
  rcases hy with (rfl | hy)
  · rw [add_zero]
    exact Or.inr hx
  by_cases hxy : x+y = 0
  · exact Or.inl hxy
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

theorem sub {r : ℕ} {x y : ℚ} (hx : Divisible r x) (hy : Divisible r y) :
    Divisible r (x-y) := by
  rw [sub_eq_add_neg]
  exact add hx (neg hy)

theorem mul {r s : ℕ} {x y : ℚ} (hx : Divisible r x) (hy : Divisible s y) :
    Divisible (r+s) (x*y) := by
  by_cases ex : x = 0
  · simp [ex]
  by_cases ey : y = 0
  · simp [ey]
  right
  rw [padicValRat.mul ex ey, Nat.cast_add]
  exact add_le_add (hx.resolve_left ex) (hy.resolve_left ey)

theorem sum {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, Divisible r (f i)) : Divisible r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem of_nat (n : ℕ) : Divisible 0 (n : ℚ) := by
  right
  simp

private lemma v_two : padicValRat 2 (2 : ℚ) = 1 := by
  exact padicValRat.self (by decide : 1 < (2 : ℕ))

theorem power_two (r : ℕ) : Divisible r ((2:ℚ)^r) :=
  Or.inr (by simp [padicValRat.pow, v_two])

theorem eq_valuation {r : ℕ} {x z : ℚ} (h : Divisible r (x-z)) (hz : z ≠ 0)
    (hlt : padicValRat 2 z < r) : x ≠ 0 ∧ padicValRat 2 x = padicValRat 2 z := by
  have hxn : x ≠ 0 := by
    intro hx
    subst x
    rcases h with (hh | hh)
    · exact hz (by simpa using hh)
    · rw [zero_sub, padicValRat.neg] at hh
      exact (not_lt_of_ge hh) hlt
  refine ⟨hxn, ?_⟩
  rcases h with (he | he)
  · rw [sub_eq_zero.mp he]
  · by_cases heq : x-z = 0
    · rw [sub_eq_zero.mp heq]
    have hsum : z+(x-z) = x := by ring
    calc
      padicValRat 2 x = padicValRat 2 (z+(x-z)) := congrArg (padicValRat 2) hsum.symm
      _ = padicValRat 2 z := padicValRat.add_eq_of_lt (by rw [hsum]; exact hxn) hz heq (hlt.trans_le he)

theorem denominator_lower (x : ℚ) (r : ℕ) (h : padicValRat 2 x ≤ -(r : ℤ)) :
    r ≤ padicValNat 2 x.den := by
  rw [padicValRat_def] at h
  have hn := Int.natCast_nonneg (padicValInt 2 x.num)
  omega

end GregoryBinaryValuation


open Polynomial Finset

namespace GregoryFiniteLog

noncomputable section

private def finiteLog (n : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ range n, C (((k : ℚ)+1)⁻¹) * p^(k+1)

private lemma derivative_finiteLog (n : ℕ) (p : ℚ[X]) :
    (finiteLog n p).derivative = (∑ k ∈ range n, p^k) * p.derivative := by
  rw [finiteLog, derivative_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [derivative_C_mul, derivative_pow_succ]
  have hn : ((k : ℚ)+1) ≠ 0 := by positivity
  have heq : C (((k : ℚ)+1)⁻¹) * C ((k:ℚ)+1) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hn, map_one]
  rw [← mul_assoc, ← mul_assoc, heq, one_mul]

private def x₂ : ℚ[X] := C 2 * X
private def x₄ : ℚ[X] := C 4 * X * (1-X)
private def delta (n : ℕ) : ℚ[X] := finiteLog n x₄ - C 2 * finiteLog n x₂

private lemma one_sub_x₄ : 1 - x₄ = (1-x₂)^2 := by
  unfold x₂ x₄
  simp only [map_ofNat]
  ring

private lemma derivative_delta (n : ℕ) :
    (1-x₂) * (delta n).derivative = C 4 * (x₂^n - x₄^n) := by
  have hx₂ : x₂.derivative = C 2 := by simp [x₂]
  have hx₄ : x₄.derivative = C 4 * (1-x₂) := by
    unfold x₂ x₄
    simp only [derivative_mul, derivative_X, derivative_sub, derivative_one,
      mul_one, zero_sub]
    simp only [map_ofNat, derivative_ofNat, zero_mul, zero_add]
    ring
  rw [delta, derivative_sub, derivative_C_mul, derivative_finiteLog, derivative_finiteLog, hx₄, hx₂]
  calc
    _ = C 4 * (((∑ k ∈ range n, x₄ ^ k) * (1 - x₂) ^ 2) -
        ((∑ k ∈ range n, x₂ ^ k) * (1-x₂))) := by simp only [map_ofNat]; ring
    _ = _ := by
      rw [← one_sub_x₄, geom_sum_mul_neg, geom_sum_mul_neg]
      ring

private lemma shiftedMonomials (n m : ℕ) (h : m < n) :
    (C 4 * (x₂^n - x₄^n)).coeff m = 0 := by
  have h₂ : x₂^n = X^n * (C 2)^n := by rw [x₂, mul_pow, mul_comm]
  have h₄ : x₄^n = X^n * (C 4 * (1-X))^n := by
    unfold x₄
    rw [show C (4 : ℚ) * X * (1-X) = X * (C 4 * (1-X)) by ring, mul_pow]
  simp only [coeff_C_mul, coeff_sub, h₂, h₄, coeff_X_pow_mul', if_neg h.not_ge,
    sub_self, mul_zero]

private lemma delta_derivative_zero (n m : ℕ) (h : m < n) :
    (delta n).derivative.coeff m = 0 := by
  have equation (j : ℕ) (hj : j < n) :
      (delta n).derivative.coeff j - 2 * (X * (delta n).derivative).coeff j = 0 := by
    have heq := congrArg (fun p : ℚ[X] => p.coeff j) (derivative_delta n)
    change ((1-x₂) * (delta n).derivative).coeff j = (C 4 * (x₂^n - x₄^n)).coeff j at heq
    rwa [shiftedMonomials n j hj, sub_mul, one_mul, coeff_sub, x₂, mul_assoc, coeff_C_mul] at heq
  induction m with
  | zero =>
    have heq := equation 0 h
    have Hz : (X * (delta n).derivative).coeff 0 = 0 := by simp [coeff_zero_eq_eval_zero]
    rwa [Hz, mul_zero, sub_zero] at heq
  | succ m ih =>
    have heq := equation (m+1) h
    rwa [coeff_X_mul, ih (Nat.lt_of_succ_lt h), mul_zero, sub_zero] at heq

/-- The coefficients through degree `n` of the finite logarithm difference vanish. -/
theorem delta_low (n m : ℕ) (h : m ≤ n) : (delta n).coeff m = 0 := by
  cases m with
  | zero =>
    rw [coeff_zero_eq_eval_zero]
    simp [delta, finiteLog, x₂, x₄, eval_finsetSum, zero_pow]
  | succ m =>
    have hval := delta_derivative_zero n m (Nat.lt_of_succ_le h)
    rw [coeff_derivative] at hval
    exact (mul_eq_zero.mp hval).resolve_right (by positivity)

open GregoryBinaryValuation

private instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma v₂ : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide)
private lemma v₄ : padicValRat 2 (4:ℚ) = 2 := by
  have ht : (4:ℚ) = 2^2 := by norm_num
  rw [ht, padicValRat.pow, v₂]
  norm_num

private lemma four_power_over_self (j : ℕ) (hj : 0 < j) :
    Divisible (j+1) (4^j / (j : ℚ)) := by
  have hj₀ : (j:ℚ) ≠ 0 := by positivity
  have h4 : (4:ℚ)^j ≠ 0 := by positivity
  have ht := (padicValNat_le_nat_log (p := 2) j).trans_lt (Nat.log_lt_self 2 hj.ne')
  right
  rw [padicValRat.div h4 hj₀, padicValRat.pow, v₄, padicValRat.of_nat, Nat.cast_add, Nat.cast_one]
  omega

private def basePoly : ℚ[X] := X*(1-X)

private lemma degree_base : basePoly.natDegree ≤ 2 := by
  have h : (1-X : ℚ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  exact natDegree_mul_le.trans (by simpa [basePoly] using Nat.add_le_add_left h 1)

private lemma base_coeff_integral (j m : ℕ) :
    Divisible 0 ((basePoly^j).coeff m) := by
  let p : ℤ[X] := (X*(1-X))^j
  have hm : p.map (Int.castRingHom ℚ) = basePoly^j := by simp [p, basePoly]
  rw [← hm, coeff_map]
  right
  change (0 : ℤ) ≤ padicValRat 2 ((p.coeff m : ℤ) : ℚ)
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private lemma coeff_log₂_high (n m : ℕ) (h : n < m) : (finiteLog n x₂).coeff m = 0 := by
  unfold finiteLog
  rw [Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro k hk
  have hk := mem_range.mp hk
  rw [coeff_C_mul, x₂, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, if_neg (by omega),
    mul_zero, mul_zero]

private lemma coeff_log₄_high (n m : ℕ) (h : n < m) :
    Divisible ((n+2)/2+1) ((finiteLog n x₄).coeff m) := by
  unfold finiteLog
  rw [Polynomial.finsetSum_coeff]
  apply GregoryBinaryValuation.sum
  intro k hk
  have hx : x₄ = C 4 * basePoly := by unfold x₄ basePoly; ring
  rw [coeff_C_mul, hx, mul_pow, ← map_pow, coeff_C_mul, ← mul_assoc]
  by_cases high : 2*(k+1) < m
  · have hdegree : (basePoly^(k+1)).natDegree < m :=
      (natDegree_pow_le_of_le _ degree_base).trans_lt (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hdegree, mul_zero]
    exact zero _
  · have hpos : 0 < k+1 := by omega
    have h₄ := four_power_over_self (k+1) hpos
    push_cast at h₄
    rw [div_eq_mul_inv, mul_comm] at h₄
    have combined := GregoryBinaryValuation.mul h₄ (base_coeff_integral (k+1) m)
    exact GregoryBinaryValuation.lower combined (by omega)

private lemma delta_high (n m : ℕ) (h : n < m) :
    Divisible ((n+2)/2+1) ((delta n).coeff m) := by
  rw [delta, coeff_sub, coeff_C_mul, coeff_log₂_high n m h, mul_zero, sub_zero]
  exact coeff_log₄_high n m h

private lemma delta_at_one (n : ℕ) : Divisible ((n+2)/2+1) ((delta n).eval 1) := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  apply GregoryBinaryValuation.sum
  intro m hm
  by_cases hl : m ≤ n
  · rw [delta_low n m hl]; exact zero _
  · exact delta_high n m (by omega)

/-- The sum of the first `n` positive coefficients of `-log(1-2X)` is divisible by
`2 ^ ((n+2)/2)` in the rationals integral at two. -/
theorem logarithm_sum (n : ℕ) :
    Divisible ((n+2)/2) (∑ k ∈ range n, (2:ℚ)^(k+1) / ((k:ℚ)+1)) := by
  let s := ∑ k ∈ range n, (2:ℚ)^(k+1) / ((k:ℚ)+1)
  have h : (delta n).eval 1 = -2*s := by
    simp only [delta, finiteLog, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_pow, x₂, x₄,
      eval_X, mul_one, eval_one, sub_self, mul_zero, zero_pow (Nat.succ_ne_zero _), sum_const_zero,
      zero_sub, neg_mul]
    apply congrArg (fun x : ℚ => -(2*x))
    apply sum_congr rfl
    intro k hk
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have hh := delta_at_one n
  rw [h] at hh
  change Divisible _ s
  by_cases he : s = 0
  · rw [he]; exact zero _
  · have h₂ : (-2:ℚ) ≠ 0 := by norm_num
    right
    have hh := hh.resolve_left (mul_ne_zero h₂ he)
    rw [padicValRat.mul h₂ he, padicValRat.neg, v₂, Nat.cast_add, Nat.cast_one] at hh
    omega

end

end GregoryFiniteLog

open Finset
open OMA.S_oeis_a332541
open GregoryBinaryValuation

namespace GregoryCapacity

private instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def scaled (n : ℕ) : ℚ := (2 : ℚ)^n * g n

private def numerator (n : ℕ) : ℚ :=
  ((n : ℚ)+3)*scaled (n+2) - (2*(n : ℚ)+1)*scaled (n+1)

private def original (n : ℕ) : ℚ := (2 * (∑ k ∈ Icc 1 n, g k * g (n+2-k)))/((n : ℚ)+1)

private lemma original_eq {n : ℕ} (hn : 0 < n) :
    original n = numerator n / ((2 : ℚ)^(n+1)*((n : ℚ)+1)) := by
  rw [original, GregoryFallingMoment.gregory_diagonal hn]
  unfold numerator scaled
  have h₂ : (2 : ℚ)^(n+2) = (2 : ℚ)^(n+1)*2 := pow_succ _ _
  rw [h₂]
  have h₁ : (n : ℚ)+1 ≠ 0 := by positivity
  have hp : (2 : ℚ)^(n+1) ≠ 0 := by positivity
  field_simp

private lemma num_congruence (n : ℕ)
    (h : ∀ j : ℕ, 0 < j → Divisible ((j+2)/2) (scaled j+1)) :
    Divisible ((n+3)/2) (numerator n - ((n : ℚ)-2)) := by
  let r := (n+3)/2
  have h₁ : Divisible r (scaled (n+1)+1) := h (n+1) (by omega)
  have h₂ : Divisible r (scaled (n+2)+1) := GregoryBinaryValuation.lower (h (n+2) (by omega)) (by dsimp [r]; omega)
  have hA : Divisible 0 ((n : ℚ)+3) := by
    exact_mod_cast GregoryBinaryValuation.of_nat (n+3)
  have hB : Divisible 0 (2*(n : ℚ)+1) := by
    exact_mod_cast GregoryBinaryValuation.of_nat (2*n+1)
  have hcong := GregoryBinaryValuation.sub (GregoryBinaryValuation.mul hA h₂)
    (GregoryBinaryValuation.mul hB h₁)
  simp only [zero_add] at hcong
  convert hcong using 1
  unfold numerator
  ring

private lemma twice_le_power_two (k : ℕ) : 2*k ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k hk =>
    rw [pow_succ]
    by_cases h : k = 0
    · norm_num [h]
    · omega

private lemma example_two : a 2 = 54 := by
  have h1 : Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h2 : Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  have h3 : Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  norm_num [a, g, s, h1, h2, h3]

/-- The desired prime capacity follows from the two-adic congruences for the scaled coefficients. -/
theorem capacity (h : ∀ j : ℕ, 0 < j → Divisible ((j+2)/2) (scaled j+1)) :
    ∀ n q : ℕ, 0 < n → q.Prime → Odd q → q ∣ a n → q ≤ 2 ^ (padicValNat 2 (a n) + 1) - 1 := by
  intro n q hn hq hodd hd
  have hp := GregoryDenominatorSupport.prime_le hn hq hd
  by_cases hn₂ : n = 2
  · subst n
    have hv : padicValNat 2 54 = 1 := by
      apply le_antisymm
      · by_contra! hbad
        have hh : (2:ℕ)^2 ∣ 54 := (padicValNat_dvd_iff_le (by decide)).mpr (by omega)
        norm_num at hh
      · exact (padicValNat_dvd_iff_le (by decide)).mp (by decide : (2:ℕ)^1 ∣54)
    rw [example_two] at hd ⊢
    rw [hv]
    have hqle : q ≤ 3 := by
      by_contra! hlarge
      have hcases : q = 4 ∨ q = 5 := by omega
      rcases hcases with rfl | rfl <;> norm_num at hd
    exact hqle.trans (by norm_num)
  let e := padicValNat 2 ((n : ℤ)-2).natAbs
  have he : 2*e ≤ n-2 := by
    by_cases hn' : 2 ≤ n
    · have habs : ((n : ℤ)-2).natAbs = n-2 := by
        have hh : ((n-2:ℕ):ℤ) = (n:ℤ) - (2:ℕ) := Int.ofNat_sub hn'
        exact (congrArg Int.natAbs hh).symm
      have hz : 0 < ((n : ℤ)-2).natAbs := by rw [habs]; omega
      exact (twice_le_power_two e).trans (habs ▸ Nat.le_of_dvd hz pow_padicValNat_dvd)
    · have h1 : n = 1 := by omega
      subst n
      norm_num [e, padicValInt]
  have hsmall : padicValRat 2 ((n : ℚ)-2) = (e : ℤ) := by
    rw [show (n : ℚ)-2 = (((n : ℤ)-2 : ℤ) : ℚ) by push_cast; rfl, padicValRat.of_int]
    rfl
  have hnonzero : (n : ℚ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn₂)
  have hlt : padicValRat 2 ((n : ℚ)-2) < (((n+3)/2 : ℕ) : ℤ) := by
    rw [hsmall]
    exact_mod_cast (show e < (n+3)/2 by omega)
  obtain ⟨hnum, hv⟩ := GregoryBinaryValuation.eq_valuation (num_congruence n h) hnonzero hlt
  let r := n+1-e
  have hdenom : padicValRat 2 (original n) ≤ -(r : ℤ) := by
    have htwo : (2 : ℚ)^(n+1) ≠ 0 := by positivity
    have hden : (n : ℚ)+1 ≠ 0 := by positivity
    have hV : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
    rw [original_eq hn, padicValRat.div hnum (mul_ne_zero htwo hden),
      padicValRat.mul htwo hden, padicValRat.pow, hV, mul_one, hv, hsmall,
      ← Nat.cast_add_one, padicValRat.of_nat]
    dsimp [r]
    omega
  have hval : r ≤ padicValNat 2 (a n) := by
    have h := denominator_lower (original n) r hdenom
    simpa [original, a, hn.ne'] using h
  have hpowers : 2 ^ (r+1) ≤ (2 : ℕ) ^ (padicValNat 2 (a n)+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have htwice := twice_le_power_two (r+1)
  have haux : n+4 ≤ 2*(r+1) := by dsimp [r]; omega
  have hbound : n+4 ≤ 2^(r+1) := haux.trans htwice
  omega

end GregoryCapacity

open Finset
open GregoryBinaryValuation

namespace GregoryScaledReciprocal

noncomputable section

private instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def f (n : ℕ) : ℚ := (2:ℚ)^n / ((n:ℚ)+1)
private def h (n : ℕ) : ℚ := ∑ k ∈ range (n+1), f k
private def partialH (n : ℕ) : ℚ := ∑ k ∈ range (n+1), h k
private def F : PowerSeries ℚ := PowerSeries.mk f
private def H : PowerSeries ℚ := PowerSeries.mk h
private def B : PowerSeries ℚ := PowerSeries.rescale 2 GregoryFallingMoment.gregory
private abbrev Xr : PowerSeries ℚ := PowerSeries.X
private def inverseSeries : PowerSeries ℚ := (1-Xr)*B
private def c (n : ℕ) : ℚ := PowerSeries.coeff n inverseSeries

private lemma coeff_X_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n+1) (Xr * f) = PowerSeries.coeff n f := by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul f 1 n

private lemma coeff_X_zero (f : PowerSeries ℚ) : PowerSeries.coeff 0 (Xr * f) = 0 := by
  simp [Xr, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma h_succ (n : ℕ) : h (n+1) = h n + f (n+1) := sum_range_succ _ _
private lemma h_zero : h 0 = 1 := by norm_num [h, f]

private lemma H_mul : (1-Xr)*H = F := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [coeff_X_zero, H, F, PowerSeries.coeff_mk, h_zero, f]
  | succ n =>
    rw [coeff_X_succ]
    simp only [H, F, PowerSeries.coeff_mk]
    rw [h_succ]
    ring

private lemma log_rescale :
    PowerSeries.rescale 2 GregoryFallingMoment.positiveLog = (PowerSeries.C 2 * Xr)*F := by
  ext n
  rw [PowerSeries.coeff_rescale, GregoryFallingMoment.positiveLog, PowerSeries.coeff_mk,
    mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero => rw [coeff_X_zero]; norm_num
  | succ n =>
    rw [coeff_X_succ]
    rw [F, PowerSeries.coeff_mk]
    rw [f, pow_succ, Nat.cast_succ, div_eq_mul_inv]
    ring

private lemma B_inverse : B*F = 1 := by
  have he := congrArg (PowerSeries.rescale (2:ℚ)) GregoryFallingMoment.gregory_mul_log
  rw [map_mul, PowerSeries.rescale_X, log_rescale] at he
  have hnon : (PowerSeries.C (2:ℚ) * Xr) ≠ 0 := by
    intro hz
    have ht := congrArg (PowerSeries.coeff 1) hz
    norm_num [Xr, PowerSeries.coeff_C_mul] at ht
  apply mul_right_cancel₀ hnon
  calc
    B * F * (PowerSeries.C 2 * Xr) = B * ((PowerSeries.C 2 * Xr)*F) := by ring
    _ = _ := by simpa [B] using he

private lemma H_inverse : H*inverseSeries = 1 := by
  unfold inverseSeries
  calc
    _ = B*((1-Xr)*H) := by ring
    _ = _ := by rw [H_mul, B_inverse]

private lemma h_high (n : ℕ) : Divisible ((n+1)/2) (h n) := by
  have he : (∑ k ∈ range (n+1), (2 : ℚ)^(k+1)/((k:ℚ)+1)) = 2*h n := by
    unfold h f
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [pow_succ]
    ring
  have hh := GregoryFiniteLog.logarithm_sum (n+1)
  rw [he] at hh
  by_cases hz : h n = 0
  · rw [hz]; exact zero _
  · right
    have ht : (2:ℚ) ≠ 0 := by norm_num
    have hv : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide)
    have hh := hh.resolve_left (mul_ne_zero ht hz)
    rw [padicValRat.mul ht hz, hv] at hh
    omega

private lemma partialH_formula (n : ℕ) :
    partialH n = ((n:ℚ)+2)*h n - ((2:ℚ)^(n+1)-1) := by
  induction n with
  | zero => norm_num [partialH, h_zero]
  | succ n ih =>
    unfold partialH at ih ⊢
    rw [sum_range_succ, ih, h_succ]
    have hf : ((n:ℚ)+2) * f (n+1) = 2^(n+1) := by
      unfold f
      push_cast
      have hn : (n:ℚ)+1+1 ≠ 0 := by positivity
      field_simp
      ring
    rw [pow_succ (2:ℚ) (n+1)]
    push_cast
    linear_combination -hf

private lemma height_product (n : ℕ) : Divisible ((n+2)/2) (((n:ℚ)+2)*h n) := by
  let d := (n+2)/2-(n+1)/2
  have hall : (n+2)/2 = d+(n+1)/2 := by dsimp [d]; omega
  rw [hall]
  apply GregoryBinaryValuation.mul _ (h_high n)
  by_cases hd : d = 0
  · rw [hd, show (n:ℚ)+2 = ((n+2:ℕ):ℚ) by push_cast; rfl]
    exact GregoryBinaryValuation.of_nat (n+2)
  · have hd1 : d = 1 := by dsimp [d] at hd ⊢; omega
    have hn₂ : 2 ∣ n+2 := by dsimp [d] at hd; omega
    have hval : 1 ≤ padicValNat 2 (n+2) :=
      (padicValNat_dvd_iff_le (by omega)).mp (by simpa using hn₂)
    right
    rw [hd1, show (n : ℚ)+2 = ((n+2:ℕ):ℚ) by push_cast; rfl, padicValRat.of_nat]
    exact_mod_cast hval

private lemma partialH_congruence (n : ℕ) : Divisible ((n+2)/2) (partialH n - 1) := by
  rw [partialH_formula]
  have he : ((n:ℚ)+2)*h n - ((2:ℚ)^(n+1)-1) - 1 = ((n:ℚ)+2)*h n - (2:ℚ)^(n+1) := by ring
  rw [he]
  exact GregoryBinaryValuation.sub (height_product n)
    (GregoryBinaryValuation.lower (power_two (n+1)) (by omega))

private lemma coeff_product (n : ℕ) :
    (∑ k ∈ range (n+1), c k * h (n-k)) = if n = 0 then 1 else 0 := by
  have hp : inverseSeries * H = 1 := by rw [mul_comm, H_inverse]
  have hc := congrArg (PowerSeries.coeff n) hp
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one] at hc
  simpa only [c, H, PowerSeries.coeff_mk] using hc

private lemma c_zero : c 0 = 1 := by
  have hc := coeff_product 0
  simpa [h_zero] using hc

private lemma c_succ (n : ℕ) : c (n+1) = -∑ k ∈ range (n+1), c k * h (n+1-k) := by
  have hc := coeff_product (n+1)
  rw [sum_range_succ, Nat.sub_self, h_zero, mul_one, if_neg (Nat.succ_ne_zero n)] at hc
  linear_combination hc

private lemma c_high (n : ℕ) : Divisible ((n+1)/2) (c n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [c_zero]; right; norm_num
    | succ n =>
      rw [c_succ]
      apply GregoryBinaryValuation.neg
      apply GregoryBinaryValuation.sum
      intro k hk
      have hkn := mem_range.mp hk
      exact GregoryBinaryValuation.lower (GregoryBinaryValuation.mul (ih k hkn) (h_high _)) (by omega)

private lemma partialH_zero : partialH 0 = 1 := by simp [partialH, h_zero]

private def triangularSum (n : ℕ) : ℚ := ∑ k ∈ range (n+1), c k * partialH (n-k)

private lemma triangular_step (n : ℕ) : triangularSum (n+1) - triangularSum n = 0 := by
  have hp := coeff_product (n+1)
  rw [sum_range_succ, Nat.sub_self, h_zero, mul_one, if_neg (Nat.succ_ne_zero n)] at hp
  unfold triangularSum
  rw [sum_range_succ, Nat.sub_self, partialH_zero, mul_one]
  have hs : (∑ k ∈ range (n+1), c k * partialH (n+1-k)) -
      (∑ k ∈ range (n+1), c k * partialH (n-k)) =
      ∑ k ∈ range (n+1), c k * h (n+1-k) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hkn := mem_range.mp hk
    have hstep : partialH (n+1-k) = partialH (n-k) + h (n+1-k) := by
      rw [show n+1-k = (n-k)+1 by omega]
      exact sum_range_succ _ _
    rw [hstep]
    ring
  linear_combination hp + hs

private lemma triangular_one (n : ℕ) : triangularSum n = 1 := by
  induction n with
  | zero => simp [triangularSum, c_zero, partialH_zero]
  | succ n ih => exact (sub_eq_zero.mp (triangular_step n)).trans ih

private lemma sum_c_congruence (n : ℕ) : Divisible ((n+2)/2) ((∑ k ∈ range (n+1), c k) - 1) := by
  have he : (∑ k ∈ range (n+1), c k) - 1 =
      ∑ k ∈ range (n+1), c k * (1-partialH (n-k)) := calc
    _ = (∑ k ∈ range (n+1), c k) - triangularSum n := by rw [triangular_one]
    _ = _ := by simp [triangularSum, mul_sub, sum_sub_distrib]
  rw [he]
  apply GregoryBinaryValuation.sum
  intro k hk
  have hkn := mem_range.mp hk
  have hh := GregoryBinaryValuation.neg (partialH_congruence (n-k))
  rw [neg_sub] at hh
  exact GregoryBinaryValuation.lower (GregoryBinaryValuation.mul (c_high k) hh) (by omega)

private lemma c_to_B (n : ℕ) : (∑ k ∈ range (n+1), c k) = PowerSeries.coeff n B := by
  induction n with
  | zero => simp [c_zero, B, PowerSeries.coeff_rescale]
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold c inverseSeries
    rw [sub_mul, one_mul, map_sub, coeff_X_succ]
    ring

/-- The scaled Gregory coefficients are congruent to `-1` to the required precision. -/
theorem scaled_congruence (n : ℕ) (hn : 0 < n) :
    Divisible ((n+2)/2) ((2 : ℚ)^n * OMA.S_oeis_a332541.g n + 1) := by
  have h := sum_c_congruence n
  rw [c_to_B, B, PowerSeries.coeff_rescale, GregoryFallingMoment.gregory_coeff hn] at h
  have ht := GregoryBinaryValuation.neg h
  convert ht using 1
  ring

end

end GregoryScaledReciprocal

theorem OMA.solution : OMA.R_oeis_a332541_R2.H2 := by
  apply GregoryCapacity.capacity
  exact GregoryScaledReciprocal.scaled_congruence
