import OMAReductions.R_oeis_a203484_R1

/-! Cubic generalized factorials of Shevelev and Moses. The leading coefficient gives the lower bound for the binary valuation. Newton identities and Bernoulli denominators give the matching upper bound. -/
section

open Polynomial Finset

namespace CubicFactorial

noncomputable def delta (P : ℚ[X]) := taylor 1 P - P

lemma delta_top (P : ℚ[X]) (d : ℕ) (hd : P.natDegree = d + 1) :
    (delta P).natDegree = d ∧
    (delta P).leadingCoeff = (d + 1 : ℕ) * P.leadingCoeff := by
  have hc : (delta P).coeff d = (d + 1 : ℕ) * P.leadingCoeff := by
    have hdeg := natDegree_hasseDeriv_le P d
    rw [hd] at hdeg
    rw [delta, coeff_sub, taylor_coeff, eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, Nat.add_comm 1 d,
      Nat.choose_succ_self_right, leadingCoeff, hd]
  have hn : P ≠ 0 := by intro h; simp [h] at hd
  have hz : (delta P).coeff d ≠ 0 := by
    rw [hc]; exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hn)
  have hle : (delta P).natDegree ≤ d := by
    by_contra! h
    have hb : (delta P).natDegree ≤ d+1 := by
      simpa [delta, hd] using natDegree_sub_le (taylor 1 P) P
    have he : (delta P).natDegree = P.natDegree := by omega
    have hh : (delta P).coeff P.natDegree = 0 := by rw [delta, coeff_sub, coeff_taylor_natDegree, coeff_natDegree, sub_self]
    rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hh
    simp [hh] at h
  have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle hz
  exact ⟨hnd, by rw [← coeff_natDegree, hnd, hc]⟩

lemma cubic_delta (Q : ℕ → ℚ[X]) (n : ℕ)
    (hQ : ∀ k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) :
    delta (Q (n+1)) = taylor 1 (X^3 * Q n) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, delta, eval_sub, taylor_eval, eval_mul, eval_pow, eval_X]
  rw [← Nat.cast_succ, hQ, hQ, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
  ring

theorem degree_and_lead (Q : ℕ → ℚ[X]) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    (Q n).natDegree = 4*n ∧ (Q n).leadingCoeff * (4^n * n.factorial : ℚ) = 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hne : Q n ≠ 0 := by intro h; simp [h] at ih
    have hR := cubic_delta Q n (hQ n)
    have hdR : (delta (Q (n+1))).natDegree = 3 + 4*n := by
      rw [hR, natDegree_taylor, natDegree_mul (by simp) hne]; simp [ih.1]
    obtain ⟨d, hd⟩ : ∃ d, (Q (n+1)).natDegree = d+1 := by
      by_contra! he
      have hz : (Q (n+1)).natDegree = 0 := by
        cases h : (Q (n+1)).natDegree with
        | zero => rfl
        | succ j => exact (he j h).elim
      have hconst := eq_C_of_natDegree_eq_zero hz
      rw [hconst] at hdR
      simp [delta] at hdR
      omega
    obtain ⟨hdeg,hc⟩ := delta_top _ _ hd
    have hd' : d = 3+4*n := by omega
    rw [hR, leadingCoeff_taylor, leadingCoeff_mul] at hc
    simp only [leadingCoeff_pow, leadingCoeff_X, one_pow, one_mul] at hc
    constructor
    · omega
    · rw [Nat.factorial_succ, pow_succ]; push_cast
      rw [hd'] at hc
      push_cast at hc
      linear_combination ih.2 - (4 ^ n * (n.factorial : ℚ)) * hc
/-- The leading coefficient supplies a divisor of the full coefficient denominator. -/
theorem factorial_dvd (Q : ℕ → ℚ[X]) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    4^n * n.factorial ∣ (Finset.range ((Q n).natDegree + 1)).lcm
      (fun j => ((Q n).coeff j).den) := by
  let D : ℕ := 4^n * n.factorial
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hlead : (Q n).leadingCoeff = (D : ℚ)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (by exact_mod_cast hD : (D : ℚ) ≠ 0)).2
    simpa [D] using (degree_and_lead Q h0 hQ n).2
  have hden : ((Q n).coeff (Q n).natDegree).den = D := by
    rw [coeff_natDegree, hlead, Rat.inv_natCast_den]; simp [hD]
  change D ∣ _
  rw [← hden]
  exact Finset.dvd_lcm (f := fun j => ((Q n).coeff j).den) (Finset.mem_range.mpr (Nat.lt_succ_self _))
end CubicFactorial

end

section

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

/-- Clear the Newton factorials once for any coefficient subring. -/
theorem scaled_mem (A : Subring (Polynomial ℚ)) (Q : ℕ → Polynomial ℚ)
    (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ))
    (hs : ∀ j : ℕ, (4 : Polynomial ℚ)^(j+1) * powerSum (3*(j+1)) ∈ A) (n : ℕ) :
    (4 : Polynomial ℚ)^n * (n.factorial : Polynomial ℚ) * Q n ∈ A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      have h := newton_poly Q h0 hQ n
      have he : (4 : Polynomial ℚ)^(n+1) * ((n+1).factorial : Polynomial ℚ) * Q (n+1) =
          ((4 : Polynomial ℚ)^(n+1) * (n.factorial : Polynomial ℚ)) *
            (Q (n+1) * Polynomial.C (n+1 : ℚ)) := by
        rw [Nat.factorial_succ, map_add, map_one, Polynomial.C_eq_natCast]; push_cast; ring
      rw [he, h, mul_sum]
      apply A.sum_mem; intro ab hab
      have hab' : ab.1 + ab.2 = n := by simpa using hab
      obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial (show ab.1 ≤ n by omega)
      have hrep : ((4 : Polynomial ℚ)^(n+1) * (n.factorial : Polynomial ℚ)) *
            (Q ab.1 * powerSum (3*(ab.2+1))) =
          (4^ab.1 * (ab.1.factorial : Polynomial ℚ) * Q ab.1) *
            (4^(ab.2+1) * powerSum (3*(ab.2+1))) * (t : Polynomial ℚ) := by
        rw [ht, show n+1=ab.1+(ab.2+1) by omega, pow_add, Nat.cast_mul]; ring
      rw [hrep]
      exact A.mul_mem (A.mul_mem (ih ab.1 (by omega)) (hs ab.2)) (natCast_mem A t)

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

lemma dyadic_scalar (j : ℕ) (hj : 2 ≤ j) :
    (4^j / (2*(3*(j : ℚ)+1)) : ℚ) ∈ (Rat.padicValuation 2).integer := by
  have hsmall : 3*j+1 < 4^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd (show 3*j+1 ≠ 0 by omega)
  have hmpos : 0 < m := by rcases hm with ⟨a,ha⟩; omega
  have hk : k < 2*j := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    calc
      2^k ≤ 2^k*m := Nat.le_mul_of_pos_right _ hmpos
      _ = 3*j+1 := hkm.symm
      _ < 2^(2*j) := by simpa [pow_mul] using hsmall
  have he : (4^j / (2*(3*(j : ℚ)+1)) : ℚ) = 2^(2*j-k-1) * (m : ℚ)⁻¹ := by
    have h' : 3*(j : ℚ)+1 = 2^k * m := by exact_mod_cast hkm
    have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast hmpos.ne'
    rw [h']; field_simp
    have hexp : 2*j = (2*j-k-1) + k + 1 := by omega
    calc
      (4 : ℚ)^j = 2^(2*j) := by rw [pow_mul]; norm_num
      _ = _ := by
        conv_lhs => rw [hexp, pow_succ, pow_add]
        ring
  rw [he]
  apply Subring.mul_mem
  · exact Subring.pow_mem _ (by norm_num) _
  · apply Rat.padicValuation_le_one_iff.mpr
    rw [Rat.inv_natCast_den, if_neg hmpos.ne']
    exact hm.not_two_dvd_nat

lemma dyadic_powerSum (j : ℕ) (hj : 0 < j) :
    (4 : Polynomial ℚ)^j * powerSum (3*j) ∈ localPolys 2 := by
  by_cases h1 : j = 1
  · subst j
    have h : (4 : Polynomial ℚ)^1 * powerSum (3*1) = Polynomial.X^2 * (Polynomial.X+1)^2 := by
      apply Polynomial.funext; intro x
      norm_num [powerSum, Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one,
        bernoulli'_two, bernoulli'_three, Nat.choose, Polynomial.eval_finsetSum]
      ring
    rw [h]
    exact (localPolys 2).mul_mem ((localPolys 2).pow_mem (x_local 2) _)
      ((localPolys 2).pow_mem ((localPolys 2).add_mem (x_local 2) (localPolys 2).one_mem) _)
  · have hs := dyadic_scalar j (by omega)
    rw [powerSum, mul_sum]
    apply (localPolys 2).sum_mem; intro i hi
    have hC : (4 : Polynomial ℚ)^j *
        (Polynomial.C (bernoulli' i * (3*j+1).choose i / (↑(3*j)+1)) *
        Polynomial.X^(3*j+1-i)) =
        Polynomial.C ((4^j/(2*(3*(j : ℚ)+1))) * (2*bernoulli' i) * ((3*j+1).choose i)) *
        Polynomial.X^(3*j+1-i) := by
      rw [← mul_assoc, show (4 : Polynomial ℚ)^j = Polynomial.C ((4 : ℚ)^j) by rw [map_pow, Polynomial.C_ofNat], ← map_mul]
      congr 2
      push_cast
      field_simp
    rw [hC]
    exact (localPolys 2).mul_mem (constant_local 2 _ (((Rat.padicValuation 2).integer.mul_mem
      ((Rat.padicValuation 2).integer.mul_mem hs (integral_prime_bernoulli 2 i))
      (natCast_mem _ _)))) ((localPolys 2).pow_mem (x_local 2) _)

theorem dyadic_scaled (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    (4 : Polynomial ℚ)^n * (n.factorial : Polynomial ℚ) * Q n ∈ localPolys 2 :=
  scaled_mem _ Q h0 hQ (fun j => dyadic_powerSum (j+1) (by omega)) n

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

end CubicFactorial

end

namespace OMA.S_oeis_a203484
open CubicFactorial

theorem dyadic_gfact {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q) (n : ℕ) :
    padicValNat 2 (gfact Q n) = padicValNat 2 (4^n * n.factorial) := by
  let D := 4^n * n.factorial
  have hn : D ≠ 0 := by dsimp [D]; positivity
  have hmul : Polynomial.C (D : ℚ) * Q n ∈ localPolys 2 := by
    have h := dyadic_scaled Q hQ.1 hQ.2 n
    simpa [D, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, Polynomial.C_ofNat,
      Polynomial.C_eq_natCast] using h
  rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two]
  exact le_antisymm (coeffDen_bound _ _ D hn hmul)
    ((Nat.factorization_le_iff_dvd hn (coeffDen_ne_zero (Q n))).mpr
      (factorial_dvd Q hQ.1 hQ.2 n) 2)

end OMA.S_oeis_a203484

theorem OMA.solution : OMA.R_oeis_a203484_R1.H1 := fun Q hQ n => OMA.S_oeis_a203484.dyadic_gfact hQ n
