import OMAReductions.R_mo_306760_R1

/- Divisor-product bijection adapted from upstream
Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2 at 95a11934fd. -/
namespace NonunitaryFormula

open Finset Nat
open scoped ArithmeticFunction.sigma

private lemma prod_primePow_dvd_self {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ (n.factorization p)) * (∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)) = n := by
  have hpart : T ∪ (n.primeFactors \ T) = n.primeFactors := Finset.union_sdiff_of_subset hT
  have hdisj : Disjoint T (n.primeFactors \ T) := Finset.disjoint_sdiff
  rw [← Finset.prod_union hdisj, hpart]
  have hfac := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using hfac

private lemma prime_dvd_prod_primePow_iff {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) {q : ℕ} (hq : q.Prime) :
    q ∣ ∏ p ∈ T, p ^ (n.factorization p) ↔ q ∈ T := by
  constructor
  · intro hdvd
    obtain ⟨p, hpT, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hqp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hT hpT)
    have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hq_dvd_p
    exact hEq ▸ hpT
  · intro hqT
    have hq_pos : 0 < n.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq
        (Nat.mem_primeFactors.mp (hT hqT)).2.2
        (Nat.dvd_of_mem_primeFactors (hT hqT))
    exact dvd_trans (dvd_pow_self q hq_pos.ne') (Finset.dvd_prod_of_mem _ hqT)

private lemma unitary_divisors_sum_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)) := by
  classical
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ (n.factorization p)) ?_ ?_ ?_ ?_
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hmul := prod_primePow_dvd_self hn.ne' hTsub
    set d := ∏ p ∈ T, p ^ (n.factorization p)
    set e := ∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨e, hmul.symm⟩
    have hd_le : d ≤ n := Nat.le_of_dvd hn hd_dvd
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
    have hcop : d.Coprime (n / d) := by
      rw [hdiv]
      refine Nat.coprime_of_dvd fun q hq hqd hqe => ?_
      have hqT : q ∈ T := (prime_dvd_prod_primePow_iff hTsub hq).mp hqd
      have hqS : q ∈ n.primeFactors \ T :=
        (prime_dvd_prod_primePow_iff Finset.sdiff_subset hq).mp hqe
      exact (Finset.mem_sdiff.mp hqS).2 hqT
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_dvd, hcop⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hsub1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₁
    have hsub2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₂
    ext q
    constructor
    · intro hq1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub1 hq1)
      have hdvd1 : q ∣ ∏ p ∈ T₁, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub1 hq_prime).mpr hq1
      rw [hEq] at hdvd1
      exact (prime_dvd_prod_primePow_iff hsub2 hq_prime).mp hdvd1
    · intro hq2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub2 hq2)
      have hdvd2 : q ∣ ∏ p ∈ T₂, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub2 hq_prime).mpr hq2
      rw [← hEq] at hdvd2
      exact (prime_dvd_prod_primePow_iff hsub1 hq_prime).mp hdvd2
  · intro d hd
    obtain ⟨hdIcc, hd_dvd, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
    let T := n.primeFactors.filter (fun p => p ∣ d)
    refine ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hd_fac := Nat.prod_factorization_pow_eq_self hd_pos.ne'
    have hpf_eq : d.primeFactors = T := by
      ext p
      simp only [T, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        exact ⟨⟨hp, dvd_trans hpd hd_dvd, hn.ne'⟩, hpd⟩
      · rintro ⟨⟨hp, _, _⟩, hpd⟩
        exact ⟨hp, hpd, hd_pos.ne'⟩
    have hval_eq : ∀ p ∈ T, n.factorization p = d.factorization p := by
      intro p hpT
      obtain ⟨hpn, hpd⟩ := Finset.mem_filter.mp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hnot : ¬ p ∣ n / d := fun hpq =>
        hp_prime.not_dvd_one (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpq)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hq_ne : n / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
      rw [← hmul, Nat.factorization_mul hd_pos.ne' hq_ne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    rw [← hd_fac]
    simpa [Finsupp.prod, Nat.support_factorization, hpf_eq] using
      Finset.prod_congr rfl fun p hp => by rw [hval_eq p hp]
  · intro _ _; rfl

/-- Nonunitary perfection in terms of ordinary and unitary divisor products. -/
theorem product_identity {n : ℕ} (hn : 0 < n)
    (h : ∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d = n) :
    ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i =
      n + ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdn, hcop⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hdn, Nat.divisor_le hdn⟩, Nat.dvd_of_mem_divisors hdn, hcop⟩
    · intro hd
      obtain ⟨_, hdiv, hcop⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn.ne'⟩, hcop⟩
  have he := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d.Coprime (n / d)) id
  simp only [id_eq] at he
  rw [hset, unitary_divisors_sum_eq_prod hn, h] at he
  have hex := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k:=1) hn.ne'
  rw [ArithmeticFunction.sigma_one_apply] at hex
  simp only [mul_one] at hex
  rw [← hex, ← he]
  exact Nat.add_comm _ _

end NonunitaryFormula

open Finset
open scoped ArithmeticFunction.sigma

namespace NonunitaryEven

theorem lift_identity {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (ho : Odd m)
    (h : ∑ d ∈ (2^a*m).divisors.filter (fun d => ¬ d.Coprime ((2^a*m) / d)), d = 2^a*m) :
    let U := ∏ p ∈ m.primeFactors, (1 + p^(m.factorization p))
    (2:ℤ)^a * (2*(σ 1 m : ℤ) - (U : ℤ) - (m : ℤ)) = (σ 1 m : ℤ) + (U : ℤ) := by
  let U := ∏ p ∈ m.primeFactors, (1 + p^(m.factorization p))
  change (2:ℤ)^a * (2*(σ 1 m : ℤ) - (U : ℤ) - (m : ℤ)) = (σ 1 m : ℤ) + (U : ℤ)
  have h2m := ho.not_two_dvd_nat
  have hpow : 0 < (2:ℕ)^a := by positivity
  have hn : 0 < 2^a*m := Nat.mul_pos hpow hm
  have hcop : (2^a).Coprime m := (Nat.prime_two.coprime_iff_not_dvd.mpr h2m).pow_left a
  have hgeom (b : ℕ) : (∑ i ∈ Finset.range (b+1), (2:ℕ)^i) + 1 = 2 * 2^b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hOrd : σ 1 (2^a*m) = (2*2^a-1) * σ 1 m := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    congr 1
    have hsum := hgeom a
    omega
  have hnot : 2 ∉ m.primeFactors := fun hp => h2m (Nat.dvd_of_mem_primeFactors hp)
  have hfactor : (2^a*m).primeFactors = insert 2 m.primeFactors := by
    rw [Nat.primeFactors_mul hpow.ne' hm.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
      Finset.singleton_union]
  have hvalTwo : (2^a*m).factorization 2 = a := by
    rw [Nat.factorization_mul hpow.ne' hm.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2m, add_zero]
  have hval (p : ℕ) (hp : p ∈ m.primeFactors) : (2^a*m).factorization p = m.factorization p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun he => hnot (he ▸ hp)
    have hpd : ¬ p ∣ (2:ℕ)^a := fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hd))
    rw [Nat.factorization_mul hpow.ne' hm.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd, zero_add]
  have hUnit :
      (∏ p ∈ (2^a*m).primeFactors, (1+p^((2^a*m).factorization p))) = (1+2^a)*U := by
    rw [hfactor, Finset.prod_insert hnot, hvalTwo]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hval p hp]
  have heq := NonunitaryFormula.product_identity hn h
  have hSigmaProduct := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k:=1) hn.ne'
  simp only [mul_one] at hSigmaProduct
  rw [← hSigmaProduct, hOrd, hUnit] at heq
  have h2Pow : 1 ≤ 2*(2:ℕ)^a := by omega
  have hZ : (↑((2*2^a-1) * σ 1 m) : ℤ) =
      (2:ℤ)^a * (m:ℤ) + (1+(2:ℤ)^a)*(U:ℤ) := by exact_mod_cast heq
  push_cast [Nat.cast_sub h2Pow] at hZ
  linear_combination hZ

end NonunitaryEven

namespace NonunitaryEven

/-- An even nonunitary-perfect number cannot have a proper power of one odd
prime as its odd part. This is the arithmetic obstruction after expanding the
two divisor sums. -/
theorem no_prime_power_lift (p t : ℤ) (e : ℕ) (hp : 3 ≤ p) (he : 2 ≤ e)
    (h : t * (2 * p^e - p - 1) = (2*p-1)*p^e + p - 2) : False := by
  let x := p^e
  let D := 2*x-p-1
  let N := (2*p-1)*x+p-2
  change t*D = N at h
  have hp0 : 0 ≤ p := by omega
  have hpp : p ≤ p^2 := by nlinarith [mul_nonneg hp0 (show 0 ≤ p-1 by omega)]
  have hsq : p^2 ≤ x := pow_le_pow_right₀ (by omega) he
  have hD : 0 < D := by dsimp [D]; nlinarith only [hpp, hsq, hp]
  by_cases heq : e = 2
  · have hx : x = p^2 := by simp [x,heq]
    have hl : p*D < N := by
      dsimp only [D,N]
      rw [hx]
      nlinarith only [hp]
    have hr : N < (p+1)*D := by
      dsimp only [D,N]
      rw [hx]
      nlinarith only [hp, hpp]
    rw [← h] at hl hr
    have hlt := lt_of_mul_lt_mul_right hl hD.le
    have hgt := lt_of_mul_lt_mul_right hr hD.le
    omega
  · have he3 : 3 ≤ e := by omega
    have hcu : p^3 ≤ x := pow_le_pow_right₀ (by omega) he3
    have h3pp : 3*p^2 ≤ p^3 :=
      by nlinarith only [mul_nonneg (show 0 ≤ p-3 by omega) (sq_nonneg p)]
    have hl : (p-1)*D < N := by
      dsimp only [D,N]
      nlinarith only [hp,hpp,hsq]
    have hr : N < p*D := by
      dsimp only [D,N]
      nlinarith only [hp,hpp,hcu,h3pp]
    rw [← h] at hl hr
    have hlt := lt_of_mul_lt_mul_right hl hD.le
    have hgt := lt_of_mul_lt_mul_right hr hD.le
    omega

theorem no_prime_power_from_sums (p t : ℤ) (e : ℕ) (hp : 3 ≤ p) (he : 2 ≤ e)
    (h : t * (2*(∑ i ∈ Finset.range (e+1), p^i) - (1+p^e) - p^e) =
      (∑ i ∈ Finset.range (e+1), p^i) + (1+p^e)) : False := by
  have hsum := geom_sum_mul p (e+1)
  rw [pow_succ] at hsum
  apply no_prime_power_lift p t e hp he
  linear_combination (p-1)*h - (2*t-1)*hsum

end NonunitaryEven

open Finset
open scoped ArithmeticFunction.sigma

namespace NonunitaryEven

theorem no_proper_odd_prime_power {a p e : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 2 ≤ e) :
    (∑ d ∈ (2^a*p^e).divisors.filter (fun d => ¬ d.Coprime ((2^a*p^e) / d)), d)
      ≠ 2^a*p^e := by
  intro h
  have hp3 : (3:ℤ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hE := lift_identity ha (pow_pos hp.pos e) ((hp.odd_of_ne_two hp2).pow) h
  dsimp only at hE
  rw [Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp, Finset.prod_singleton,
    Nat.factorization_pow_self hp, ArithmeticFunction.sigma_one_apply_prime_pow hp] at hE
  push_cast at hE
  exact no_prime_power_from_sums p ((2:ℤ)^a) e hp3 he hE

theorem three_dvd_of_lift_two {m : ℕ} (hm : 0 < m) (ho : Odd m)
    (h : ∑ d ∈ (2*m).divisors.filter (fun d => ¬ d.Coprime ((2*m) / d)), d = 2*m) :
    3 ∣ m := by
  have h' := lift_identity (a:=1) (by decide) hm ho (by simpa using h)
  dsimp only at h'
  rw [pow_one] at h'
  let U := ∏ p ∈ m.primeFactors, (1+p^(m.factorization p))
  have hz : (3:ℤ) ∣ (m:ℤ) := by
    refine ⟨2*((σ 1 m : ℤ)-(U:ℤ))-(m:ℤ), ?_⟩
    change (2:ℤ)*(2*(σ 1 m : ℤ)-(U:ℤ)-(m:ℤ)) = (σ 1 m : ℤ)+(U:ℤ) at h'
    linarith only [h']
  exact_mod_cast hz

theorem unique_positive_lift {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (ho : Odd m)
    (hA : ∑ d ∈ (2^a*m).divisors.filter (fun d => ¬ d.Coprime ((2^a*m) / d)), d = 2^a*m)
    (hB : ∑ d ∈ (2^b*m).divisors.filter (fun d => ¬ d.Coprime ((2^b*m) / d)), d = 2^b*m) :
    a = b := by
  have hA' := lift_identity ha hm ho hA
  have hB' := lift_identity hb hm ho hB
  let U := ∏ p ∈ m.primeFactors, (1+p^(m.factorization p))
  let D := (2*(σ 1 m : ℤ)-(U:ℤ)-(m:ℤ))
  let N := (σ 1 m : ℤ)+(U:ℤ)
  change (2:ℤ)^a*D = N at hA'
  change (2:ℤ)^b*D = N at hB'
  have hpos : 0 < U := Finset.prod_pos fun _ _ => by omega
  have hs : (0:ℤ) < (U:ℤ) := by exact_mod_cast hpos
  have hN : 0 < N := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs
  have hD : D ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hA'
    omega
  have hp := (mul_left_inj' hD).mp (hA'.trans hB'.symm)
  exact (pow_right_injective₀ (by decide : (0:ℤ) < 2) (by decide : (2:ℤ) ≠ 1)) hp

end NonunitaryEven

open scoped BigOperators ArithmeticFunction.sigma

namespace NonunitaryFour

/-- Adjoining factors whose ordinary local sum dominates their unitary local sum
cannot bring a normalized difference above one back down to one. -/
theorem pruneAbove {sLo uHi s u S U : ℚ}
    (hs : sLo ≤ s) (hu : u ≤ uHi) (hn : 0 ≤ u)
    (hU : 1 ≤ U) (hSU : U ≤ S) (hcut : 1 < sLo - uHi) :
    1 < s * S - u * U := by
  have hdiff : 1 < s - u := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ U := by linarith
  calc
    1 < s - u := hdiff
    _ ≤ (s - u) * U := le_mul_of_one_le_right (by linarith) hU
    _ = s * U - u * U := by ring
    _ ≤ s * S - u * U := sub_le_sub_right (mul_le_mul_of_nonneg_left hSU hs0) _

/-- For a fixed number of remaining factors, a uniform ordinary ratio bound
gives an upper bound on the normalized difference. -/
theorem pruneBelow {sHi uLo s u S U K : ℚ}
    (hs : s ≤ sHi) (hs0 : 0 ≤ s) (hu : uLo ≤ u) (hu0 : 0 ≤ u)
    (hS : S ≤ K) (hK : 0 ≤ K) (hU : 1 ≤ U)
    (hcut : sHi * K - uLo < 1) : s * S - u * U < 1 := by
  have hs' : s * S ≤ sHi * K := (mul_le_mul_of_nonneg_left hS hs0).trans
    (mul_le_mul_of_nonneg_right hs hK)
  have hu' : uLo ≤ u * U := hu.trans (le_mul_of_one_le_right hu0 hU)
  linarith

theorem tailRatio {p q : ℚ} (hp : 1 < p) (hpq : p ≤ q) :
    q / (q - 1) ≤ p / (p - 1) := by
  have hq : 1 < q := hp.trans_le hpq
  apply (div_le_div_iff₀ (by linarith : 0 < q - 1)
    (by linarith : 0 < p - 1)).mpr
  linarith only [hpq, show q * (p - 1) - p * (q - 1) = p - q by ring]

theorem localRatios {p x : ℚ} (hp : 1 < p) (hx0 : 0 ≤ x) (hx : x ≤ 1/p^2) :
    1 ≤ 1 + x ∧ 1 + x ≤ (p - x)/(p - 1) ∧ (p - x)/(p - 1) ≤ p/(p - 1) := by
  refine ⟨by linarith, ?_, ?_⟩
  · apply (le_div_iff₀ (by linarith : 0 < p - 1)).mpr
    have hpp : 0 < p := by linarith
    have hpp' : 0 < p^2 := by positivity
    have hx' := (le_div_iff₀ hpp').mp hx
    nlinarith [mul_nonneg (show 0 ≤ p - 1 by linarith) (mul_nonneg hpp.le hx0)]
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem remainingBounds {ι : Type} (t : Finset ι) {s u : ι → ℚ} {K : ℚ}
    (hu : ∀ i ∈ t, 1 ≤ u i) (hs : ∀ i ∈ t, u i ≤ s i)
    (hK : ∀ i ∈ t, s i ≤ K) :
    1 ≤ ∏ i ∈ t, u i ∧ (∏ i ∈ t, u i) ≤ ∏ i ∈ t, s i ∧
      (∏ i ∈ t, s i) ≤ K^t.card := by
  have hu0 (i : ι) (hi : i ∈ t) : 0 ≤ u i := zero_le_one.trans (hu i hi)
  have hu' : (∏ _i ∈ t, (1 : ℚ)) ≤ ∏ i ∈ t, u i :=
    Finset.prod_le_prod (fun _ _ => zero_le_one) hu
  refine ⟨by simpa using hu', Finset.prod_le_prod hu0 hs, ?_⟩
  simpa using Finset.prod_le_prod (fun i hi => (hu0 i hi).trans (hs i hi)) hK

end NonunitaryFour

namespace NonunitaryFour

/-- In a sorted list, the discarded suffix satisfies the stopping predicate. -/
theorem memPrefixOrStop {l : List ℕ} {x : ℕ} (f : ℕ → Bool)
    (hmono : ∀ a b : ℕ, 3 ≤ a → a ≤ b → f a = true → f b = true)
    (hs : l.Pairwise (· ≤ ·)) (hlo : ∀ a ∈ l, 3 ≤ a) (hx : x ∈ l) :
    x ∈ l.takeWhile (fun a => !f a) ∨ f x = true := by
  induction l with
  | nil => simp at hx
  | cons head tail ih =>
    have ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    cases he : f head with
    | false =>
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact Or.inl (by simp [List.takeWhile, he])
      · rcases ih ht (fun a ha => hlo a (List.mem_cons_of_mem _ ha)) hxt with hm | hf
        · exact Or.inl (by simp [List.takeWhile, he, hm])
        · exact Or.inr hf
    | true =>
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact Or.inr he
      · exact Or.inr (hmono head x (hlo head (List.mem_cons_self)) (hh x hxt) he)


theorem tooSmallMonotone {sHi uLo : ℚ} {r a b : ℕ}
    (hS : 0 ≤ sHi) (ha : 3 ≤ a) (hab : a ≤ b)
    (h : sHi*((a:ℚ)/((a:ℚ)-1))^r-uLo < 1) :
    sHi*((b:ℚ)/((b:ℚ)-1))^r-uLo < 1 := by
  have haq : (1:ℚ) < a := by exact_mod_cast (show 1 < a by omega)
  have habq : (a:ℚ) ≤ b := by exact_mod_cast hab
  have hbq := haq.trans_le habq
  have hb0 : (0:ℚ) ≤ b := Nat.cast_nonneg b
  have hdiv := tailRatio haq habq
  exact (sub_le_sub_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hb0 (sub_nonneg.mpr hbq.le)) hdiv _) hS)
    _).trans_lt h

end NonunitaryFour

namespace NonunitaryFourFixed

theorem lowerRound {scale a m d : ℕ} (hs : 0 < scale) (hd : 0 < d)
    {x y : ℚ} (hx : (a:ℚ)/scale ≤ x) (hy : (m:ℚ)/d ≤ y)
    (hx0 : 0 ≤ x) : (↑(a*m/d) : ℚ)/scale ≤ x*y := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hquot : (↑(a*m/d) : ℚ) ≤ (a:ℚ)*m/d := by
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self (a*m) d
  calc
    _ ≤ ((a:ℚ)*m/d)/scale := div_le_div_of_nonneg_right hquot hs'.le
    _ = ((a:ℚ)/scale)*((m:ℚ)/d) := by field_simp
    _ ≤ x*y := mul_le_mul hx hy (by positivity) hx0

theorem upperRound {scale a m d : ℕ} (hs : 0 < scale) (hd : 0 < d)
    {x y : ℚ} (hx : x ≤ (a:ℚ)/scale) (hy : y ≤ (m:ℚ)/d)
    (hy0 : 0 ≤ y) : x*y ≤ (↑(a*m/d+1) : ℚ)/scale := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hquot : (a:ℚ)*m/d ≤ (↑(a*m/d+1) : ℚ) := by
    apply (div_le_iff₀ hd').mpr
    exact_mod_cast (Nat.lt_mul_div_succ (a*m) hd).le.trans_eq (Nat.mul_comm _ _)
  calc
    _ ≤ ((a:ℚ)/scale)*((m:ℚ)/d) := mul_le_mul hx hy hy0 (by positivity)
    _ = ((a:ℚ)*m/d)/scale := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hquot hs'.le

theorem belowIff {scale a u r p : ℕ} (hs : 0 < scale) (hp : 3 ≤ p) :
    a*p^r < (scale+u)*(p-1)^r ↔
      (a:ℚ)/scale*((p:ℚ)/((p:ℚ)-1))^r-(u:ℚ)/scale < 1 := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hp' : (1:ℚ) < p := by exact_mod_cast (show 1<p by omega)
  have hpc : (↑(p-1) : ℚ) = (p:ℚ)-1 := by
    simpa using (Nat.cast_sub (by omega : 1≤p) : (↑(p-1):ℚ) = (p:ℚ)-(1:ℕ))
  have hden : (0:ℚ) < ((p:ℚ)-1)^r := pow_pos (sub_pos.mpr hp') _
  rw [div_pow, sub_lt_iff_lt_add]
  have hl : (a:ℚ)/scale*((p:ℚ)^r/((p:ℚ)-1)^r) =
      ((a:ℚ)*(p:ℚ)^r/((p:ℚ)-1)^r)/scale := by field_simp
  have hr : 1 + (u:ℚ)/scale = ((scale:ℚ)+u)/scale := by field_simp
  rw [hl, hr, div_lt_div_iff_of_pos_right hs', div_lt_iff₀ hden, ← hpc]
  norm_cast

theorem aboveCorrect {scale a u : ℕ} (hs : 0 < scale) (hc : scale+u<a) :
    1 < (a:ℚ)/scale-(u:ℚ)/scale := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hc' : (scale:ℚ)+(u:ℚ)<a := by exact_mod_cast hc
  apply (lt_sub_iff_add_lt).mpr
  have he : 1 + (u:ℚ)/scale = ((scale:ℚ)+u)/scale := by field_simp
  rw [he]
  exact div_lt_div_of_pos_right hc' hs'


theorem ordinaryCoefficient {p P k : ℕ} (hp : 1 < p) (hP : 0 < P) (hk : k ≤ 1) :
    (↑(p*P-k) : ℚ) / ↑((p-1)*P) = ((p:ℚ)-(k:ℚ)/P)/((p:ℚ)-1) := by
  have h1p : 1≤p := hp.le
  have hle : k ≤ p*P := hk.trans (by
    have := Nat.mul_le_mul (show 1≤p by omega) (show 1≤P by omega)
    simpa using this)
  simp only [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub h1p, Nat.cast_one]
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  field_simp

theorem unitaryCoefficient {P k : ℕ} (hP : 0 < P) :
    (↑(P+k) : ℚ)/(P:ℚ) = 1+(k:ℚ)/P := by
  push_cast
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  field_simp

end NonunitaryFourFixed

open Finset
open scoped ArithmeticFunction.sigma

namespace NonunitaryEvenTwo

private theorem geomRatio (p : ℚ) (hp : 1 < p) (e : ℕ) :
    (∑ i ∈ range (e+1), p^i)/p^e = (p-1/p^e)/(p-1) := by
  have hh := geom_sum_mul p (e+1)
  rw [pow_succ] at hh
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  nlinarith only [hh]

theorem normalized_two {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (h : ∑ d ∈ (2*n).divisors.filter (fun d => ¬ d.Coprime (2*n / d)), d = 2*n) :
    (∏ p ∈ n.primeFactors, (((p : ℕ) : ℚ) - 1/((p : ℕ) : ℚ)^(n.factorization p))/(((p : ℕ) : ℚ)-1)) -
    (∏ p ∈ n.primeFactors, (1 + 1/((p : ℕ) : ℚ)^(n.factorization p))) = (2:ℚ)/3 := by
  have hprod (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod' : (n : ℚ) = ∏ p ∈ n.primeFactors, (((p : ℕ) : ℚ)^(n.factorization p)) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hσ := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) hn.ne'
  simp only [mul_one] at hσ
  have hnormalizedS :
      (↑(σ 1 n) : ℚ) / ↑n =
        ∏ p ∈ n.primeFactors, (((p : ℕ) : ℚ)-1/((p : ℕ) : ℚ)^(n.factorization p))/(((p : ℕ) : ℚ)-1) := by
    rw [hprod', hσ, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [Nat.cast_sum, Nat.cast_pow]
    exact geomRatio _ (hprod p hp) _
  have hnormalizedU :
      (↑(∏ p ∈ n.primeFactors, (1 + p^(n.factorization p))) : ℚ) / ↑n =
        ∏ p ∈ n.primeFactors, (1 + 1/((p : ℕ) : ℚ)^(n.factorization p)) := by
    rw [hprod']
    simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (0 : ℚ) < (p : ℚ) := (by norm_num : (0:ℚ) < 1).trans (hprod p hp)
    rw [add_div, div_self (pow_ne_zero _ hp0.ne'), add_comm]
  rw [← hnormalizedS, ← hnormalizedU, ← sub_div]
  let U := ∏ p ∈ n.primeFactors, (1+p^(n.factorization p))
  have h' := NonunitaryEven.lift_identity (a:=1) (by decide) hn ho (by simpa using h)
  change ((2:ℤ)^1)*(2*(σ 1 n : ℤ)-(U:ℤ)-(n:ℤ)) = (σ 1 n : ℤ)+(U:ℤ) at h'
  norm_num at h'
  have hz : (3:ℤ)*((σ 1 n : ℤ)-(U:ℤ)) = 2*(n:ℤ) := by linarith only [h']
  have hq : (3:ℚ)*((σ 1 n : ℚ)-(U:ℚ)) = 2*(n:ℚ) := by exact_mod_cast hz
  apply (div_eq_iff hn0).mpr
  change (σ 1 n : ℚ)-(U:ℚ) = ((2:ℚ)/3)*(n:ℚ)
  linarith only [hq]

end NonunitaryEvenTwo

namespace NonunitaryEvenTwo

theorem belowIffTarget {scale K a u r p : ℕ} (hs : 0 < scale) (hp : 3 ≤ p) :
    a*p^r < (K+u)*(p-1)^r ↔
      (a:ℚ)/scale*((p:ℚ)/((p:ℚ)-1))^r-(u:ℚ)/scale < (K:ℚ)/scale := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hp' : (1:ℚ) < p := by exact_mod_cast (show 1<p by omega)
  have hpc : (↑(p-1) : ℚ) = (p:ℚ)-1 := by
    simpa using (Nat.cast_sub (by omega : 1≤p) : (↑(p-1):ℚ) = (p:ℚ)-(1:ℕ))
  have hden : (0:ℚ) < ((p:ℚ)-1)^r := pow_pos (sub_pos.mpr hp') _
  rw [div_pow, sub_lt_iff_lt_add]
  have hl : (a:ℚ)/scale*((p:ℚ)^r/((p:ℚ)-1)^r) =
      ((a:ℚ)*(p:ℚ)^r/((p:ℚ)-1)^r)/scale := by field_simp
  have hr : (K:ℚ)/scale + (u:ℚ)/scale = ((K:ℚ)+u)/scale := by field_simp
  rw [hl, hr, div_lt_div_iff_of_pos_right hs', div_lt_iff₀ hden, ← hpc]
  norm_cast

theorem aboveTarget {scale K a u : ℕ} (hs : 0 < scale) (hc : K+u<a) :
    (K:ℚ)/scale < (a:ℚ)/scale-(u:ℚ)/scale := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hc' : (K:ℚ)+(u:ℚ)<a := by exact_mod_cast hc
  apply (lt_sub_iff_add_lt).mpr
  have he : (K:ℚ)/scale + (u:ℚ)/scale = ((K:ℚ)+u)/scale := by field_simp
  rw [he]
  exact div_lt_div_of_pos_right hc' hs'


theorem pruneAboveTarget {T sLo uHi s u S U : ℚ} (hT : 0 ≤ T)
    (hs : sLo ≤ s) (hu : u ≤ uHi) (hn : 0 ≤ u)
    (hU : 1 ≤ U) (hSU : U ≤ S) (hcut : T < sLo - uHi) :
    T < s * S - u * U := by
  have hdiff : T < s - u := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ U := by linarith
  calc
    T < s - u := hdiff
    _ ≤ (s - u) * U := le_mul_of_one_le_right (by linarith) hU
    _ = s * U - u * U := by ring
    _ ≤ s * S - u * U := sub_le_sub_right (mul_le_mul_of_nonneg_left hSU hs0) _

/-- For a fixed number of remaining factors, a uniform ordinary ratio bound
gives an upper bound on the normalized difference. -/
theorem pruneBelowTarget {T sHi uLo s u S U K : ℚ}
    (hs : s ≤ sHi) (hs0 : 0 ≤ s) (hu : uLo ≤ u) (hu0 : 0 ≤ u)
    (hS : S ≤ K) (hK : 0 ≤ K) (hU : 1 ≤ U)
    (hcut : sHi * K - uLo < T) : s * S - u * U < T := by
  have hs' : s * S ≤ sHi * K := (mul_le_mul_of_nonneg_left hS hs0).trans
    (mul_le_mul_of_nonneg_right hs hK)
  have hu' : uLo ≤ u * U := hu.trans (le_mul_of_one_le_right hu0 hU)
  linarith

theorem tooSmallMonotoneTarget {T sHi uLo : ℚ} {r a b : ℕ}
    (hS : 0 ≤ sHi) (ha : 3 ≤ a) (hab : a ≤ b)
    (h : sHi*((a:ℚ)/((a:ℚ)-1))^r-uLo < T) :
    sHi*((b:ℚ)/((b:ℚ)-1))^r-uLo < T := by
  have haq : (1:ℚ) < a := by exact_mod_cast (show 1 < a by omega)
  have habq : (a:ℚ) ≤ b := by exact_mod_cast hab
  have hbq := haq.trans_le habq
  have hb0 : (0:ℚ) ≤ b := Nat.cast_nonneg b
  have hdiv := NonunitaryFour.tailRatio haq habq
  exact (sub_le_sub_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hb0 (sub_nonneg.mpr hbq.le)) hdiv _) hS)
    _).trans_lt h


end NonunitaryEvenTwo

namespace NonunitaryEvenTwo

open Finset
open scoped BigOperators

private theorem enclose {q : ℚ} (hq : 1 < q) {e cap : ℕ} (hc : 0 < cap)
    (he : 0 < e) :
    ∃ i < cap, (if i + 1 < cap then 1/q^(i+1) else 0) ≤ 1/q^e ∧
      1/q^e ≤ 1/q^(i+1) ∧ (i+1 < cap → e = i+1) := by
  by_cases h : e < cap
  · have hi : e-1+1 < cap := by omega
    have hh : e-1+1 = e := by omega
    exact ⟨e-1, by omega, by rw [if_pos hi, hh], by rw [hh], fun _ => hh.symm⟩
  · have hi : ¬ cap-1+1 < cap := by omega
    refine ⟨cap-1, by omega, ?_, ?_, fun hlt => (hi hlt).elim⟩
    · rw [if_neg hi]
      positivity
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq.le (by omega))

private theorem ratBox {q x lo hi : ℚ} (hq : 1 < q) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    (q-hi)/(q-1) ≤ (q-x)/(q-1) ∧ (q-x)/(q-1) ≤ (q-lo)/(q-1) ∧
      1+lo ≤ 1+x ∧ 1+x ≤ 1+hi := by
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by linarith),
    div_le_div_of_nonneg_right (by linarith) (by linarith), by linarith, by linarith⟩

private theorem target_scale : ((2000000000000:ℕ):ℚ)/(3000000000000:ℕ) = (2:ℚ)/3 := by norm_num

private theorem scale_pos : 0 < (3000000000000:ℕ) := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem no_lift_two_small_support {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (hcard : n.primeFactors.card ≤ 3)
    (h : ∑ d ∈ (2*n).divisors.filter (fun d => ¬ d.Coprime (2*n / d)), d = 2*n) : False := by
  let ordinary (p e : ℕ) : ℚ := ((p:ℚ)-1/(p:ℚ)^e)/((p:ℚ)-1)
  let unitary (p e : ℕ) : ℚ := 1 + 1/(p:ℚ)^e

  /- Bounds for any positive exponent. The upper ordinary ratio is strict. -/

  let primes : List ℕ := [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
    43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
    293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
    373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
    443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
    521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
    601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
    673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
    757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
    839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
    929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
    1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
    1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
    1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259,
    1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
    1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447,
    1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
    1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597]

  let cap (p : ℕ) : ℕ := if p = 3 then 11 else 4

  let extend (b : (ℕ × ℕ × ℕ × ℕ)) (p i : ℕ) : (ℕ × ℕ × ℕ × ℕ) :=
    let power := p^(i+1)
    let low := if i+1 < cap p then 1 else 0
    let denom := (p-1)*power
    (b.1*(p*power-1)/denom, b.2.1*(p*power-low)/denom+1,
     b.2.2.1*(power+low)/power, b.2.2.2*(power+1)/power+1)

  let below (b : (ℕ × ℕ × ℕ × ℕ)) (r p : ℕ) : Bool :=
    decide (b.2.1*p^r < (2000000000000+b.2.2.1)*(p-1)^r)

  let asymptotic : List (ℕ × ℕ) → Bool := fun trail =>
    match trail with
    | [(r,_),(q,k),(p,i)] => decide ((p=3 ∧ i=2 ∧ q=11 ∧ r=23) ∨ (p=3 ∧ q=7 ∧ k=0 ∧ r=19))
    | _ => false

  let certificate (r : ℕ) : ℕ → (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Bool :=
    Nat.rec (motive := fun _ => ℕ → (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Bool)
      (fun _ b history => decide (2000000000000+b.2.2.2 < b.1) || below b 0 1601 || asymptotic history)
      (fun k prev minimum b history => decide (2000000000000+b.2.2.2 < b.1) ||
        (below b (k+1) 1601 &&
          (primes.takeWhile (fun q => !(below b (k+1) q))).all
            (fun q => decide (q < minimum) || (List.range (cap q)).all (fun i =>
              prev (q+1) (extend b q i) ((q,i)::history)))))
      r


  have factor_bounds {p e : ℕ} (hp : 3 ≤ p) (he : 0 < e) :
      1 ≤ unitary p e ∧ unitary p e ≤ ordinary p e ∧ ordinary p e < (p:ℚ)/((p:ℚ)-1) := by
    have hp' : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have hpp : (0:ℚ) < p := by linarith
    have hpd : (0:ℚ) < (p:ℚ)-1 := by linarith
    have hx : 0 < (1:ℚ)/(p:ℚ)^e := by positivity
    have hx' : (1:ℚ)/(p:ℚ)^e ≤ 1/(p:ℚ) := by
      exact one_div_le_one_div_of_le hpp
        (by simpa only [pow_one] using pow_le_pow_right₀ hp'.le (show 1≤e by omega))
    have hmul : (1/(p:ℚ)^e)*p ≤ 1 := (le_div_iff₀ hpp).mp hx'
    unfold ordinary unitary
    refine ⟨by linarith, ?_, div_lt_div_of_pos_right (by linarith) hpd⟩
    apply (le_div_iff₀ hpd).mpr
    nlinarith only [hmul]

  have limit_3_11_23 (b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
      ordinary 23 c * (ordinary 11 b * ordinary 3 3) -
        unitary 23 c * (unitary 11 b * unitary 3 3) < (2:ℚ)/3 := by
    obtain ⟨hu23, hs23, h23⟩ := factor_bounds (p:=23) (by decide) hc
    obtain ⟨hu11, hs11, h11⟩ := factor_bounds (p:=11) (by decide) hb
    have h11pos : 0 < ordinary 11 b := zero_lt_one.trans_le (hu11.trans hs11)
    have hS3 : ordinary 3 3 = (40:ℚ)/27 := by norm_num [ordinary]
    have hU3 : unitary 3 3 = (28:ℚ)/27 := by norm_num [unitary]
    rw [hS3,hU3]
    have h23' : ordinary 23 c < (23/22:ℚ) := by
      calc
        ordinary 23 c < (23:ℚ)/(23-1) := h23
        _ = _ := by norm_num
    have h11' : ordinary 11 b ≤ (11/10:ℚ) := by
      calc
        ordinary 11 b ≤ (11:ℚ)/(11-1) := h11.le
        _ = _ := by norm_num
    have hS :
        ordinary 23 c * (ordinary 11 b * ((40:ℚ)/27)) <
          (23/22:ℚ) * ((11/10:ℚ) * ((40:ℚ)/27)) := by
      calc
        _ < (23/22:ℚ) * (ordinary 11 b * ((40:ℚ)/27)) :=
          mul_lt_mul_of_pos_right h23' (mul_pos h11pos (by norm_num))
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h11' (by norm_num : (0:ℚ) ≤ 40/27))
          (by norm_num : (0:ℚ) ≤ 23/22)
    have hU : (28:ℚ)/27 ≤ unitary 23 c*(unitary 11 b*((28:ℚ)/27)) := by
      have h : (1:ℚ)*(1*(28/27)) ≤ unitary 23 c*(unitary 11 b*(28/27)) :=
        mul_le_mul hu23 (mul_le_mul_of_nonneg_right hu11 (by norm_num : (0:ℚ) ≤ 28/27))
          (by norm_num : (0:ℚ) ≤ 1*(28/27)) (zero_le_one.trans hu23)
      simpa using h
    linarith only [hS,hU]

  have limit_3_7_19 (a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
      ordinary 19 c * (ordinary 7 1 * ordinary 3 a) -
        unitary 19 c * (unitary 7 1 * unitary 3 a) < (2:ℚ)/3 := by
    obtain ⟨hu19, hs19, h19⟩ := factor_bounds (p:=19) (by decide) hc
    obtain ⟨hu3, hs3, h3⟩ := factor_bounds (p:=3) (by decide) ha
    have h3pos : 0 < ordinary 3 a := zero_lt_one.trans_le (hu3.trans hs3)
    have hS7 : ordinary 7 1 = (8:ℚ)/7 := by norm_num [ordinary]
    have hU7 : unitary 7 1 = (8:ℚ)/7 := by norm_num [unitary]
    rw [hS7,hU7]
    have h19' : ordinary 19 c < (19/18:ℚ) := by
      calc
        ordinary 19 c < (19:ℚ)/(19-1) := h19
        _ = _ := by norm_num
    have h3' : ordinary 3 a ≤ (3/2:ℚ) := by
      calc
        ordinary 3 a ≤ (3:ℚ)/(3-1) := h3.le
        _ = _ := by norm_num
    have hS :
        ordinary 19 c * (((8:ℚ)/7) * ordinary 3 a) <
          (19/18:ℚ) * (((8:ℚ)/7) * (3/2:ℚ)) := by
      calc
        _ < (19/18:ℚ) * (((8:ℚ)/7) * ordinary 3 a) :=
          mul_lt_mul_of_pos_right h19' (mul_pos (by norm_num) h3pos)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3' (by norm_num : (0:ℚ) ≤ 8/7))
          (by norm_num : (0:ℚ) ≤ 19/18)
    have hU : (8:ℚ)/7 ≤ unitary 19 c*(((8:ℚ)/7)*unitary 3 a) := by
      have h : (1:ℚ)*((8/7)*1) ≤ unitary 19 c*((8/7)*unitary 3 a) :=
        mul_le_mul hu19 (mul_le_mul_of_nonneg_left hu3 (by norm_num : (0:ℚ) ≤ 8/7))
          (by norm_num : (0:ℚ) ≤ (8/7)*1) (zero_le_one.trans hu19)
      simpa using h
    linarith only [hS,hU]

  let validHistory (e : ℕ → ℕ) (history : List (ℕ × ℕ)) : Prop :=
    ∀ item ∈ history, 3 ≤ item.1 ∧ 0 < e item.1 ∧ (item.2+1 < cap item.1 → e item.1 = item.2+1)

  let ordinaryHistory (e : ℕ → ℕ) (history : List (ℕ × ℕ)) : ℚ :=
    (history.map fun item => ordinary item.1 (e item.1)).prod

  let unitaryHistory (e : ℕ → ℕ) (history : List (ℕ × ℕ)) : ℚ :=
    (history.map fun item => unitary item.1 (e item.1)).prod

  have asymptotic_safe {e : ℕ → ℕ} {history : List (ℕ × ℕ)}
      (hok : validHistory e history) (hcert : asymptotic history = true) :
      ordinaryHistory e history - unitaryHistory e history < (2:ℚ)/3 := by
    rcases history with _ | ⟨⟨r,j⟩,history⟩
    · simp [asymptotic] at hcert
    rcases history with _ | ⟨⟨q,k⟩,history⟩
    · simp [asymptotic] at hcert
    rcases history with _ | ⟨⟨p,i⟩,history⟩
    · simp [asymptotic] at hcert
    cases history with
    | cons item tail => simp [asymptotic] at hcert
    | nil =>
      simp only [asymptotic, decide_eq_true_eq] at hcert
      rcases hcert with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
      · have hc := (hok (23,j) (by simp)).2.1
        have hb := (hok (11,k) (by simp)).2.1
        have ha : e 3 = 3 := (hok (3,2) (by simp)).2.2 (by decide)
        simpa [ordinaryHistory, unitaryHistory, ha] using limit_3_11_23 (e 11) (e 23) hb hc
      · have hc := (hok (19,j) (by simp)).2.1
        have hp := (hok (3,i) (by simp)).2.1
        have hq : e 7 = 1 := (hok (7,0) (by simp)).2.2 (by decide)
        simpa [ordinaryHistory, unitaryHistory, hq] using limit_3_7_19 (e 3) (e 19) hp hc

  have prime_in_candidates {p : ℕ} (hp3 : 3 ≤ p) (hp1600 : p ≤ 1600) (hp : p.Prime) : p ∈ primes := by
    have hs : primes = (List.range' 3 1598).filter (fun q =>
        ([2,3,5,7,11,13,17,19,23,29,31,37] : List ℕ).all (fun d => decide (q ≤ d ∨ q % d ≠ 0))) := by
      decide +kernel
    rw [hs, List.mem_filter, List.mem_range']
    refine ⟨⟨p-3, by omega, by omega⟩, List.all_eq_true.mpr ?_⟩
    intro d hd
    apply decide_eq_true
    by_cases hdq : p ≤ d
    · exact Or.inl hdq
    · right
      intro hz
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with hd1 | he
      · subst d
        simp at hd
      · exact hdq he.ge

  have sorted_candidates : primes.Pairwise (· ≤ ·) := by decide +kernel

  have candidates_at_least_three : ∀ i ∈ primes, 3 ≤ i := by
    have hs : (primes.all (fun i => decide (3 ≤ i))) = true := by decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp hs i hi)

  have extendBounds (b : (ℕ × ℕ × ℕ × ℕ)) {p : ℕ} (hp : 3 ≤ p) {e i : ℕ} (he : 0 < e)
      (hlo : (if i + 1 < cap p then 1/(p:ℚ)^((i+1)) else 0) ≤ 1/(p:ℚ)^e)
      (hhi : 1/(p:ℚ)^e ≤ 1/(p:ℚ)^((i+1)))
      {s u : ℚ} (hs0 : 0 ≤ s) (hu0 : 0 ≤ u)
      (hsLo : (b.1:ℚ)/(3000000000000:ℕ) ≤ s) (hsHi : s ≤ (b.2.1:ℚ)/(3000000000000:ℕ))
      (huLo : (b.2.2.1:ℚ)/(3000000000000:ℕ) ≤ u) (huHi : u ≤ (b.2.2.2:ℚ)/(3000000000000:ℕ)) :
      let x := 1/(p:ℚ)^e
      let so := ((p:ℚ)-x)/((p:ℚ)-1)
      let un := 1+x
      let c := extend b p i
      (c.1:ℚ)/(3000000000000:ℕ) ≤ s*so ∧ s*so ≤ (c.2.1:ℚ)/(3000000000000:ℕ) ∧
        (c.2.2.1:ℚ)/(3000000000000:ℕ) ≤ u*un ∧ u*un ≤ (c.2.2.2:ℚ)/(3000000000000:ℕ) := by
    let power : ℕ := p^((i+1))
    let low : ℕ := if i + 1 < cap p then 1 else 0
    have hp1 : 1 < p := by omega
    have hpR : (1:ℚ) < p := by exact_mod_cast hp1
    have hP : 0 < power := pow_pos (by omega) _
    have hD : 0 < (p-1)*power := Nat.mul_pos (by omega) hP
    have hlow : low ≤ 1 := by dsimp [low]; split_ifs <;> decide
    have heq1 : (power:ℚ) = (p:ℚ)^((i+1)) := by simp [power]
    have heqL : (low:ℚ)/power = (if i + 1 < cap p then 1/(p:ℚ)^((i+1)) else 0) := by
      dsimp [low]
      rw [heq1]
      split_ifs <;> simp
    have hloc := factor_bounds hp he
    have hs0' : 0 ≤ ((p:ℚ)-1/(p:ℚ)^e)/((p:ℚ)-1) := by
      exact zero_le_one.trans (hloc.1.trans hloc.2.1)
    have hu0' : 0 ≤ 1 + 1/(p:ℚ)^e := by exact zero_le_one.trans hloc.1
    have hbox := ratBox hpR hlo hhi
    have hsL := NonunitaryFourFixed.ordinaryCoefficient (P:=power) (k:=1) hp1 hP le_rfl
    have hsH := NonunitaryFourFixed.ordinaryCoefficient (P:=power) hp1 hP hlow
    have huL := NonunitaryFourFixed.unitaryCoefficient (k:=low) hP
    have huH := NonunitaryFourFixed.unitaryCoefficient (k:=1) hP
    have huH' : (↑(power+1):ℚ)/(power:ℚ) = 1 + 1/(p:ℚ)^((i+1)) := by
      calc
        _ = 1 + (1:ℚ)/(power:ℚ) := by simpa only [Nat.cast_one] using huH
        _ = _ := by rw [heq1]
    rw [Nat.cast_one, heq1] at hsL
    rw [heqL] at hsH huL
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact NonunitaryFourFixed.lowerRound scale_pos hD hsLo (hsL.trans_le hbox.1) hs0
    · exact NonunitaryFourFixed.upperRound scale_pos hD hsHi (hbox.2.1.trans_eq hsH.symm) hs0'
    · exact NonunitaryFourFixed.lowerRound scale_pos hP huLo (huL.trans_le hbox.2.2.1) hu0
    · exact NonunitaryFourFixed.upperRound scale_pos hP huHi (hbox.2.2.2.trans_eq huH'.symm) hu0'

  have append_sound : ∀ (r p : ℕ) (b : (ℕ × ℕ × ℕ × ℕ)) (history : List (ℕ × ℕ))
      (hc : certificate r p b history = true) (t : Finset ℕ) (ht : t.card = r)
      (hp : 3 ≤ p) (htp : ∀ q ∈ t, p ≤ q ∧ q.Prime)
      (e : ℕ → ℕ) (he : ∀ q ∈ t, 0 < e q) (hvalid : validHistory e history)
      (s u : ℚ) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u)
      (hsh : s = ordinaryHistory e history) (huh : u = unitaryHistory e history)
      (hsLo : (b.1:ℚ)/(3000000000000:ℕ) ≤ s) (hsHi : s ≤ (b.2.1:ℚ)/(3000000000000:ℕ))
      (huLo : (b.2.2.1:ℚ)/(3000000000000:ℕ) ≤ u) (huHi : u ≤ (b.2.2.2:ℚ)/(3000000000000:ℕ)),
      s * (∏ q ∈ t, ordinary q (e q)) - u * (∏ q ∈ t, unitary q (e q)) ≠ (2:ℚ)/3 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro p b history hc t ht hp htp e he hvalid s u hs0 hu0 hsh huh hsLo hsHi huLo huHi
      have hloc (q : ℕ) (hq : q ∈ t) := factor_bounds (hp.trans (htp q hq).1) (he q hq)
      have above (hcut : 2000000000000+b.2.2.2 < b.1) :
          (2:ℚ)/3 < s * (∏ q ∈ t, ordinary q (e q)) - u * (∏ q ∈ t, unitary q (e q)) := by
        have hUq := NonunitaryFour.remainingBounds t (fun q hq => (hloc q hq).1)
          (fun q hq => (hloc q hq).2.1) (fun q hq => (hloc q hq).2.2.le.trans
            (NonunitaryFour.tailRatio (by norm_num : (1:ℚ) < 3)
              (by exact_mod_cast hp.trans (htp q hq).1)))
        have hcutQ := aboveTarget scale_pos hcut
        rw [target_scale] at hcutQ
        exact pruneAboveTarget (by norm_num) hsLo huHi hu0 hUq.1 hUq.2.1 hcutQ
      have too_small (q : ℕ) (h3q : 3 ≤ q) (hq : ∀ v ∈ t, q ≤ v) (hlt : below b r q = true) :
          s * (∏ v ∈ t, ordinary v (e v)) - u * (∏ v ∈ t, unitary v (e v)) < (2:ℚ)/3 := by
        have hq1 : (1:ℚ) < q := by exact_mod_cast (show 1 < q by omega)
        have hUq := NonunitaryFour.remainingBounds t (fun v hv => (hloc v hv).1)
          (fun v hv => (hloc v hv).2.1) (fun v hv => (hloc v hv).2.2.le.trans
            (NonunitaryFour.tailRatio hq1 (by exact_mod_cast hq v hv)))
        rw [ht] at hUq
        have hcutQ := (belowIffTarget (K:=2000000000000) scale_pos h3q).mp (of_decide_eq_true hlt)
        rw [target_scale] at hcutQ
        exact pruneBelowTarget hsHi hs0 huLo hu0 hUq.2.2
          (pow_nonneg (div_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hq1.le)) _) hUq.1 hcutQ
      cases r with
      | zero =>
        change (decide (2000000000000+b.2.2.2 < b.1) || below b 0 1601 || asymptotic history) = true at hc
        rw [Bool.or_eq_true, Bool.or_eq_true] at hc
        rcases hc with (habove | hbelow) | hspecial
        · exact ne_of_gt (above (of_decide_eq_true habove))
        · have hempty := Finset.card_eq_zero.mp ht
          exact ne_of_lt (too_small 1601 (by decide) (by simp [hempty]) hbelow)
        · have hempty := Finset.card_eq_zero.mp ht
          simpa [hempty,hsh,huh] using ne_of_lt (asymptotic_safe hvalid hspecial)
      | succ r =>
        change (decide (2000000000000+b.2.2.2 < b.1) ||
          (below b (r+1) 1601 &&
            (primes.takeWhile (fun q => !(below b (r+1) q))).all
              (fun q => decide (q < p) || (List.range (cap q)).all (fun i =>
                certificate r (q+1) (extend b q i) ((q,i)::history))))) = true at hc
        rw [Bool.or_eq_true] at hc
        rcases hc with habove | hc
        · exact ne_of_gt (above (of_decide_eq_true habove))
        · rw [Bool.and_eq_true] at hc
          obtain ⟨hlarge, hall⟩ := hc
          have hnon : t.Nonempty := Finset.card_pos.mp (by omega)
          let q := t.min' hnon
          have hqT : q ∈ t := Finset.min'_mem _ _
          have hq (v : ℕ) (hv : v ∈ t) : q ≤ v := Finset.min'_le _ _ hv
          by_cases hqLarge : 1601 ≤ q
          · exact ne_of_lt (too_small 1601 (by decide) (fun v hv => hqLarge.trans (hq v hv)) hlarge)
          · have hq3 := hp.trans (htp q hqT).1
            have hqP : q ∈ primes := prime_in_candidates hq3 (by omega) (htp q hqT).2
            have kept := NonunitaryFour.memPrefixOrStop (below b (r+1))
              (fun a v ha hav hLT => decide_eq_true <|
                (belowIffTarget (K:=2000000000000) scale_pos (ha.trans hav)).mpr <|
                  tooSmallMonotoneTarget (hs0.trans hsHi) ha hav
                    ((belowIffTarget (K:=2000000000000) scale_pos ha).mp (of_decide_eq_true hLT)))
              sorted_candidates candidates_at_least_three hqP
            rcases kept with hkeep | hcut
            · have hstep := List.all_eq_true.mp hall q hkeep
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
              rcases hstep with hqp | hnext
              · exact False.elim ((Nat.not_lt_of_ge (htp q hqT).1) hqp)
              · have hq' : (1:ℚ) < q := by exact_mod_cast (htp q hqT).2.one_lt
                have hcap : 0 < cap q := by dsimp [cap]; split_ifs <;> decide
                obtain ⟨i, hi, hlo, hhi, hiexact⟩ := enclose hq' hcap (he q hqT)
                have hchild := List.all_eq_true.mp hnext i (List.mem_range.mpr hi)
                have hp' : 3 ≤ q+1 := by omega
                have hcard : (t.erase q).card = r := by rw [Finset.card_erase_of_mem hqT, ht]; omega
                have ht' (v : ℕ) (hv : v ∈ t.erase q) : q+1 ≤ v ∧ v.Prime := by
                  obtain ⟨hne,hvT⟩ := Finset.mem_erase.mp hv
                  exact ⟨by have := hq v hvT; omega, (htp v hvT).2⟩
                have he' (v : ℕ) (hv : v ∈ t.erase q) : 0 < e v := he v (Finset.mem_of_mem_erase hv)
                have hvalid' : validHistory e ((q,i)::history) := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact ⟨hq3, he q hqT, hiexact⟩
                  · exact hvalid x hx
                have hs' : 0 ≤ s * ordinary q (e q) := mul_nonneg hs0
                  (zero_le_one.trans ((hloc q hqT).1.trans (hloc q hqT).2.1))
                have hu' : 0 ≤ u * unitary q (e q) := mul_nonneg hu0 (zero_le_one.trans (hloc q hqT).1)
                have hsh' : s * ordinary q (e q) = ordinaryHistory e ((q,i)::history) := by
                  simp [ordinaryHistory, hsh, mul_comm]
                have huh' : u * unitary q (e q) = unitaryHistory e ((q,i)::history) := by
                  simp [unitaryHistory, huh, mul_comm]
                have hb := extendBounds b hq3 (he q hqT) hlo hhi hs0 hu0 hsLo hsHi huLo huHi
                have hne := ih r (Nat.lt_succ_self r) (q+1) (extend b q i) ((q,i)::history) hchild (t.erase q)
                  hcard hp' ht' e he' hvalid' (s*ordinary q (e q)) (u*unitary q (e q)) hs' hu'
                  hsh' huh' hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
                rw [← Finset.mul_prod_erase t (fun q => ordinary q (e q)) hqT,
                  ← Finset.mul_prod_erase t (fun q => unitary q (e q)) hqT]
                simpa only [mul_assoc] using hne
            · exact ne_of_lt (too_small q hq3 hq hcut)

  have certificate_verified :
      (List.range 3).all (fun r => (List.range 11).all (fun i => certificate r 4
        (extend (3000000000000,3000000000000,3000000000000,3000000000000) 3 i) [(3,i)])) = true := by
    decide +kernel
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, NonunitaryEven.three_dvd_of_lift_two hn ho h, hn.ne'⟩
  let t := n.primeFactors.erase 3
  let e := n.factorization
  have hpos (q : ℕ) (hq : q ∈ n.primeFactors) : 0 < e q :=
    (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨i, hi, hlo, hhi, hiexact⟩ := enclose (by norm_num : (1:ℚ)<3)
    (by decide : 0 < cap 3) (hpos 3 h3)
  let b : (ℕ × ℕ × ℕ × ℕ) := (3000000000000,3000000000000,3000000000000,3000000000000)
  have hct : t.card < 3 := by dsimp [t]; rw [Finset.card_erase_of_mem h3]; omega
  have hcert := List.all_eq_true.mp certificate_verified t.card (List.mem_range.mpr hct)
  have hi11 : i < 11 := by simpa [cap] using hi
  have hrun := List.all_eq_true.mp hcert i (List.mem_range.mpr hi11)
  have htail (q : ℕ) (hq : q ∈ t) : 4 ≤ q ∧ q.Prime := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have h2 : q ≠ 2 := fun hq2 => ho.not_two_dvd_nat (hq2 ▸ Nat.dvd_of_mem_primeFactors hmem)
    exact ⟨by have := hprime.two_le; omega,hprime⟩
  have hvalid : validHistory e [(3,i)] := by
    intro x hx
    have heq : x = (3,i) := by simpa using hx
    subst x
    exact ⟨le_rfl,hpos 3 h3,hiexact⟩
  have hOne : ((3000000000000:ℕ):ℚ)/(3000000000000:ℕ) = 1 := by norm_num
  have hb := extendBounds b (p:=3) le_rfl (hpos 3 h3) hlo hhi zero_le_one zero_le_one
    hOne.le hOne.ge hOne.le hOne.ge
  simp only [one_mul] at hb
  have hs := factor_bounds (p:=3) le_rfl (hpos 3 h3)
  have hx := append_sound t.card 4 (extend b 3 i) [(3,i)] hrun t rfl (by decide)
    htail e (fun q hq => hpos q (Finset.mem_of_mem_erase hq)) hvalid
    (ordinary 3 (e 3)) (unitary 3 (e 3)) (zero_le_one.trans (hs.1.trans hs.2.1))
    (zero_le_one.trans hs.1) (by simp [ordinaryHistory]) (by simp [unitaryHistory])
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  rw [Finset.mul_prod_erase n.primeFactors (fun p => ordinary p (e p)) h3,
    Finset.mul_prod_erase n.primeFactors (fun p => unitary p (e p)) h3] at hx
  exact hx (normalized_two hn ho h)

end NonunitaryEvenTwo

namespace OMA.R_mo_306760_R1_H2_R1

open Finset OMA.S_mo_306760

/-- The factor of two has exponent at least two, and at least two odd primes occur. -/
def H1 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → 0 < m → Odd m → 2 ≤ m.primeFactors.card →
    (∃ p : ℕ, p.Prime ∧ p*p ∣ m) →
    nonunitaryDivisorSum (2^a*m) ≠ 2^a*m

/-- The factor of two has exponent one, and at least four odd primes occur. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → 3 ∣ m → 4 ≤ m.primeFactors.card →
    (∃ p : ℕ, p.Prime ∧ p*p ∣ m) →
    nonunitaryDivisorSum (2*m) ≠ 2*m

theorem main : H1 → H2 → OMA.R_mo_306760_R1.H2 := by
  intro higher one n hn hev hs hperfect
  obtain ⟨a,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m=0 := by omega
    simp [hm0] at hn
  have ha : 0 < a := by
    by_contra! h
    have ha0 : a=0 := by omega
    have hev' : Even m := by simpa [ha0] using hev
    exact ho.not_two_dvd_nat hev'.two_dvd
  obtain ⟨p,hp,hp2,hpd⟩ := hs
  have hpC : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have hpowC : (p^2).Coprime (2^a) := (hpC.pow_left 2).pow_right a
  have hpdm : p^2 ∣ m := hpowC.dvd_of_dvd_mul_left (by simpa only [sq] using hpd)
  have hnrep : ∃ q : ℕ, q.Prime ∧ q*q ∣ m := ⟨p,hp,by simpa only [sq] using hpdm⟩
  by_cases ha1 : a=1
  · subst a
    simp only [pow_one] at hperfect
    by_cases hs : m.primeFactors.card ≤ 3
    · exact (NonunitaryEvenTwo.no_lift_two_small_support hm ho hs hperfect).elim
    · exact (one m hm ho (NonunitaryEven.three_dvd_of_lift_two hm ho hperfect)
        (by omega) hnrep hperfect).elim
  · have ha2 : 2 ≤ a := by omega
    by_cases hcard : 2 ≤ m.primeFactors.card
    · exact (higher a m ha2 hm ho hcard hnrep hperfect).elim
    · have hmem : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpdm, hm.ne'⟩
      have hOne : m.primeFactors.card = 1 := by
        have hh := Finset.card_pos.mpr ⟨p,hmem⟩
        omega
      obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hOne
      have hpq : p=q := by simpa [hq] using hmem
      subst q
      have hm_eq : m = p^m.factorization p := by
        calc
          m = ∏ r ∈ m.primeFactors, r^m.factorization r :=
            Nat.prod_primeFactors_pow_factorization hm.ne'
          _ = _ := by simp [hq]
      have he := (hp.pow_dvd_iff_le_factorization hm.ne').mp hpdm
      exact (NonunitaryEven.no_proper_odd_prime_power ha hp hp2 he (by
        change nonunitaryDivisorSum (2^a*p^m.factorization p) = 2^a*p^m.factorization p
        rw [← hm_eq]
        exact hperfect)).elim

end OMA.R_mo_306760_R1_H2_R1
