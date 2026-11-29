import OMAReductions.R_oeis_a203484_R1

/-! First occurrence of an odd prime in the cubic generalized factorials of
Shevelev and Moses. Von Staudt–Clausen isolates the possible Bernoulli pole,
and Lucas's theorem removes it in every earlier Faulhaber polynomial.
The Newton identity then forces the first pole via the leading coefficient. -/
open Finset PowerSeries
open scoped PowerSeries

namespace CubicFactorial

noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => c^n)

lemma geom_mul (c : ℚ) : geom c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc]
  cases n with
  | zero => simp [geom]
  | succ j => simp [coeff_succ_mul_X, geom, pow_succ]

lemma geom_deriv (c : ℚ) : derivative ℚ (geom c) = C c * geom c * geom c := by
  have h := congrArg (derivative ℚ) (geom_mul c)
  simp [Derivation.leibniz, smul_eq_mul] at h
  calc
    derivative ℚ (geom c) = (derivative ℚ (geom c) * (1 - C c * X)) * geom c := by
      rw [mul_assoc, mul_comm (1 - C c * X), geom_mul, mul_one]
    _ = _ := by linear_combination geom c * h

noncomputable def values (Q : ℕ → Polynomial ℚ) (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Q n).eval k

noncomputable def moments (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ i ∈ Icc 1 k, ((i : ℚ)^3)^(n+1)

lemma values_step (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (k : ℕ) :
    values Q (k+1) = values Q k * geom (((k+1 : ℕ) : ℚ)^3) := by
  let c : ℚ := ((k+1 : ℕ) : ℚ)^3
  have h : values Q (k+1) * (1 - C c * X) = values Q k := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc]
    cases n with
    | zero => simp [values, h0]
    | succ j =>
      simp only [map_sub, coeff_succ_mul_X, coeff_mul_C, values, coeff_mk]
      rw [hQ, hQ, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      dsimp [c]; ring
  change _ = _ * geom c
  rw [← h, mul_assoc, mul_comm (1 - C c * X), geom_mul, mul_one]

lemma moments_step (k : ℕ) :
    moments (k+1) = moments k + C (((k+1 : ℕ) : ℚ)^3) * geom (((k+1 : ℕ) : ℚ)^3) := by
  ext n
  simp only [map_add, coeff_C_mul, moments, geom, coeff_mk]
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), pow_succ]; ring

theorem newton_series (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (k : ℕ) :
    derivative ℚ (values Q k) = values Q k * moments k := by
  induction k with
  | zero =>
    have h : values Q 0 = 1 := by
      ext n
      cases n with
      | zero => simp [values, h0]
      | succ j => simpa [values] using hQ j 0
    have hm : moments 0 = 0 := by ext; simp [moments]
    rw [h, hm, mul_zero, derivative_one]
  | succ k ih =>
    rw [values_step Q h0 hQ, moments_step, Derivation.leibniz, ih, geom_deriv]
    simp only [smul_eq_mul]
    ring

noncomputable def powerSum (e : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (e+1), Polynomial.C (bernoulli' i * (e+1).choose i / (e+1)) *
    Polynomial.X^(e+1-i)

lemma eval_powerSum (k e : ℕ) : (powerSum e).eval (k : ℚ) = ∑ i ∈ Icc 1 k, (i : ℚ)^e := by
  have hset : Icc 1 k = Ico 1 (k+1) := by ext i; simp
  rw [hset, sum_Ico_pow]
  simp only [powerSum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply sum_congr rfl; intro i hi; ring

theorem newton_poly (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    Q (n+1) * Polynomial.C (n+1 : ℚ) =
      ∑ ab ∈ antidiagonal n, Q ab.1 * powerSum (3*(ab.2+1)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  have h := congrArg (PowerSeries.coeff n) (newton_series Q h0 hQ k)
  rw [coeff_derivative, coeff_mul] at h
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, eval_powerSum]
  simpa only [values, moments, coeff_mk, ← pow_mul] using h

/-- The denominator of each Bernoulli number contains any fixed prime at most once. -/
lemma integral_prime_bernoulli (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (p : ℚ) * bernoulli' j ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | hodd
  · rw [show j = 2*k by omega, bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k) with hI
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he, mul_sub, mul_sum]
    apply A.sub_mem (A.mul_mem (natCast_mem A _) (intCast_mem A _))
    apply A.sum_mem; intro q hq
    have hp : p.Prime := Fact.out
    have hqp := (Finset.mem_filter.mp hq).2.1
    by_cases h : p = q
    · subst q
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp [hne]
    · apply A.mul_mem (natCast_mem A _)
      apply Rat.padicValuation_le_one_iff.mpr
      rw [one_div, Rat.inv_natCast_den, if_neg hqp.ne_zero]
      exact fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd)
  · by_cases h1 : j = 1
    · subst j; rw [bernoulli'_one]
      by_cases h : p = 2
      · subst p; norm_num
      · apply A.mul_mem (natCast_mem A _)
        apply Rat.padicValuation_le_one_iff.mpr
        norm_num
        exact fun hd => h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    · rw [bernoulli'_eq_zero_of_odd hodd (by rcases hodd with ⟨k,hk⟩; omega), mul_zero]
      exact A.zero_mem

noncomputable def localPolys (p : ℕ) [Fact p.Prime] : Subring (Polynomial ℚ) :=
  (Polynomial.mapRingHom (Rat.padicValuation p).integer.subtype).range

lemma constant_local (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : a ∈ (Rat.padicValuation p).integer) : Polynomial.C a ∈ localPolys p :=
  ⟨Polynomial.C ⟨a,ha⟩, by simp⟩

lemma x_local (p : ℕ) [Fact p.Prime] : Polynomial.X ∈ localPolys p :=
  ⟨Polynomial.X, by simp⟩

lemma local_coeff (p : ℕ) [Fact p.Prime] {P : Polynomial ℚ} (hP : P ∈ localPolys p) (i : ℕ) :
    P.coeff i ∈ (Rat.padicValuation p).integer := by
  obtain ⟨P, rfl⟩ := hP
  simp

noncomputable def coeffDen (P : Polynomial ℚ) : ℕ :=
  (Finset.range (P.natDegree+1)).lcm (fun j => (P.coeff j).den)

lemma coeffDen_ne_zero (P : Polynomial ℚ) : coeffDen P ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)

lemma coeffDen_bound (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) (D : ℕ) (hD : D ≠ 0)
    (hP : Polynomial.C (D : ℚ) * P ∈ localPolys p) :
    (coeffDen P).factorization p ≤ D.factorization p := by
  rw [coeffDen, Finset.factorization_lcm (fun _ _ => Rat.den_nz _)]
  apply Finset.sup_le; intro i hi
  have hlocal := local_coeff p hP i
  rw [Polynomial.coeff_C_mul] at hlocal
  let c := P.coeff i
  have hunit : ¬ p ∣ ((D : ℚ) * c).den := Rat.padicValuation_le_one_iff.mp hlocal
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have he : ((D : ℚ) * c) * (D : ℚ)⁻¹ = c := by field_simp
  have hd := Rat.mul_den_dvd ((D : ℚ) * c) (D : ℚ)⁻¹
  rw [he, Rat.inv_natCast_den, if_neg hD] at hd
  have hf := (Nat.factorization_le_iff_dvd (Rat.den_nz c) (Nat.mul_ne_zero (Rat.den_nz _) hD)).mpr hd p
  simpa [Nat.factorization_mul (Rat.den_nz _) hD, Nat.factorization_eq_zero_of_not_dvd hunit] using hf

lemma inv_local (p q : ℕ) [Fact p.Prime] (hq : ¬p ∣ q) :
    (q : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer := by
  apply Rat.padicValuation_le_one_iff.mpr
  have h0 : q ≠ 0 := by rintro rfl; simp at hq
  rwa [Rat.inv_natCast_den, if_neg h0]

lemma good_bernoulli (p i : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hi : ¬(p-1) ∣ i) :
    bernoulli' i ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ho
  · have hik : i = 2*k := by omega
    rw [hik] at hi ⊢
    rw [bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k)
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he]
    apply A.sub_mem (intCast_mem A _); apply A.sum_mem; intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hq',hq''⟩
    rw [one_div]
    apply inv_local
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq Fact.out hq').mp hd
    exact hi (h ▸ hq'')
  · by_cases h : i = 1
    · subst i; rw [bernoulli'_one, one_div]
      exact inv_local p 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · rw [bernoulli'_eq_zero_of_odd ho (by rcases ho with ⟨a,ha⟩; omega)]
      exact A.zero_mem

lemma before_powerSum (p d j : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (hj : j < d) :
    powerSum (3*j) ∈ localPolys p := by
  let A := (Rat.padicValuation p).integer
  let N := 3*j+1
  have hN0 : 0 < N := by dsimp [N]; omega
  have hN : N < 2*p-1 := by dsimp [N]; omega
  have hnot : ¬p ∣ N := by
    rintro ⟨k,hk⟩
    have : k ≤ 1 := by by_contra! hh; have := Nat.mul_le_mul_left p hh; omega
    dsimp [N] at hk
    interval_cases k <;> simp_all <;> omega
  rw [powerSum]
  apply (localPolys p).sum_mem; intro i hi
  have hiN : i < N := mem_range.mp hi
  apply (localPolys p).mul_mem _ ((localPolys p).pow_mem (x_local p) _)
  apply constant_local
  rw [div_eq_mul_inv]
  apply A.mul_mem _ (by exact_mod_cast inv_local p N hnot)
  by_cases h0 : i=0
  · subst i; simp [bernoulli'_zero]
  by_cases hbad : (p-1) ∣ i
  · have he : i = p-1 := by
      obtain ⟨k,hk⟩ := hbad
      have hpos : k ≠ 0 := by rintro rfl; simp_all
      have hsmall : k ≤ 1 := by
        by_contra! hh
        have := Nat.mul_le_mul_left (p-1) hh
        omega
      have : k=1 := by omega
      simpa [this] using hk
    subst i
    have hNge : p ≤ N := by omega
    have hres : N % p < p-1 := by
      rw [Nat.mod_eq_sub_mod hNge, Nat.mod_eq_of_lt (by omega)]
      omega
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=N) (k:=p-1) (p:=p)
    rw [Nat.mod_eq_of_lt (by omega : p-1<p), Nat.choose_eq_zero_of_lt hres, zero_mul] at hl
    have hdiv : p ∣ N.choose (p-1) := Nat.modEq_zero_iff_dvd.mp hl
    obtain ⟨t,ht⟩ := hdiv
    change bernoulli' (p-1) * (N.choose (p-1) : ℚ) ∈ A
    rw [ht, Nat.cast_mul, ← mul_assoc, mul_comm (bernoulli' _)]
    exact A.mul_mem (integral_prime_bernoulli p _) (natCast_mem A _)
  · exact A.mul_mem (good_bernoulli p i hp hbad) (natCast_mem A _)

lemma local_before_Q (p d : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ))
    (k : ℕ) (hk : k<d) : Q k ∈ localPolys p := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [h0]; exact (localPolys p).one_mem
    | succ k =>
      have hunit : ¬p ∣ k+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hsum : Q (k+1) * Polynomial.C (k+1 : ℚ) ∈ localPolys p := by
        rw [newton_poly Q h0 hQ]
        apply (localPolys p).sum_mem; intro ab hab
        have he : ab.1+ab.2=k := by simpa using hab
        exact (localPolys p).mul_mem (ih ab.1 (by omega) (by omega))
          (before_powerSum p d _ hp hd (by omega))
      have hh := (localPolys p).mul_mem hsum
        (constant_local p _ (inv_local p (k+1) hunit))
      have hne : (k : ℚ)+1 ≠ 0 := by positivity
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, ← map_mul, mul_inv_cancel₀ hne,
        map_one, mul_one] using hh

lemma top_powerSum (e : ℕ) : (powerSum e).coeff (e+1) = ((e+1 : ℕ) : ℚ)⁻¹ := by
  simp only [powerSum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp [bernoulli'_zero, one_div]
  · intro i hi hne
    rw [if_neg (by omega : e+1 ≠ e+1-i), mul_zero]
  · simp

lemma local_iff_den (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    P ∈ localPolys p ↔ ¬p ∣ coeffDen P := by
  constructor
  · intro h hbad
    have hbound := coeffDen_bound p P 1 (by decide) (by simpa using h)
    have hpos := (Fact.out : p.Prime).factorization_pos_of_dvd (coeffDen_ne_zero P) hbad
    simp at hbound; omega
  · intro h
    rw [P.as_sum_support_C_mul_X_pow]
    apply (localPolys p).sum_mem; intro i hi
    have hle := Polynomial.le_natDegree_of_mem_supp i hi
    have hdiv : (P.coeff i).den ∣ coeffDen P :=
      Finset.dvd_lcm (f := fun k => (P.coeff k).den) (mem_range.mpr (by omega))
    exact (localPolys p).mul_mem
      (constant_local p _ (Rat.padicValuation_le_one_iff.mpr (fun hb => h (hb.trans hdiv))))
      ((localPolys p).pow_mem (x_local p) i)

theorem first_odd_den (p d : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) :
    p ∣ coeffDen (Q d) ∧ ∀ k < d, ¬p ∣ coeffDen (Q k) := by
  have hprev := local_before_Q p d hp hd Q h0 hQ
  refine ⟨?_, fun k hk => (local_iff_den p _).mp (hprev k hk)⟩
  by_contra hn
  have hcur := (local_iff_den p _).mpr hn
  obtain ⟨n, rfl⟩ : ∃ n, d=n+1 := ⟨d-1,by omega⟩
  have hrow := newton_poly Q h0 hQ n
  let F := fun ab : ℕ × ℕ => Q ab.1 * powerSum (3*(ab.2+1))
  have hs : (∑ ab ∈ antidiagonal n, F ab) ∈ localPolys p := by
    rw [show (∑ ab ∈ antidiagonal n, F ab) = _ from hrow.symm]
    exact (localPolys p).mul_mem hcur (constant_local p _ (by norm_cast; exact natCast_mem _ _))
  have hrest : (∑ ab ∈ (antidiagonal n).erase (0,n), F ab) ∈ localPolys p := by
    apply (localPolys p).sum_mem; intro ab hab
    have hne := (Finset.mem_erase.mp hab).1
    have he : ab.1+ab.2=n := by simpa using (Finset.mem_erase.mp hab).2
    have ha : 0 < ab.1 := by
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))
    exact (localPolys p).mul_mem (hprev _ (by omega)) (before_powerSum p _ _ hp hd (by omega))
  rw [← Finset.sum_erase_add _ F (by simp : (0,n) ∈ antidiagonal n)] at hs
  have hone : F (0,n) ∈ localPolys p := by
    convert (localPolys p).sub_mem hs hrest using 1 <;> abel
  have hpow : powerSum (3*(n+1)) ∈ localPolys p := by simpa [F,h0] using hone
  have hcoeff := local_coeff p hpow (3*(n+1)+1)
  rw [top_powerSum] at hcoeff
  have hnot := Rat.padicValuation_le_one_iff.mp hcoeff
  rw [Rat.inv_natCast_den, if_neg (by omega)] at hnot
  apply hnot
  rcases hd with h | h <;> rw [h] <;> simp

end CubicFactorial

theorem OMA.solution : OMA.R_oeis_a203484_R1.H3 := by
  intro Q hQ p d hp hp5 hd
  letI : Fact p.Prime := ⟨hp⟩
  exact CubicFactorial.first_odd_den p d hp5 hd Q hQ.1 hQ.2
