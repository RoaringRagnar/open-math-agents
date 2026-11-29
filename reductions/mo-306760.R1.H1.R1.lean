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



namespace NonunitaryThree

theorem ratio_antitone {p q r x y z x' y' z' : ℚ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x' ≤ 1) (hy' : y' ≤ 1) (hz' : z' ≤ 1)
    (he₁ : x ≤ x') (he₂ : y ≤ y') (he₃ : z ≤ z') :
    (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) p q r x' y' z' ≤ (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) p q r x y z := by
  have ha (v t : ℚ) (hv : 1 < v) (ht : t ≤ 1) : 0 ≤ (v-t)/(v-1) :=
    div_nonneg (by linarith) (by linarith)
  have hcomp (v t u : ℚ) (hv : 1 < v) (htu : t ≤ u) :
      (v-u)/(v-1) ≤ (v-t)/(v-1) :=
    (div_le_div_iff_of_pos_right (by linarith)).mpr (by linarith)
  apply sub_le_sub
  · exact mul_le_mul
      (mul_le_mul (hcomp p x x' hp he₁) (hcomp q y y' hq he₂)
        (ha q y' hq hy') (ha p x hp (he₁.trans hx')))
      (hcomp r z z' hr he₃) (ha r z' hr hz')
      (mul_nonneg (ha p x hp (he₁.trans hx')) (ha q y hq (he₂.trans hy')))
  · exact mul_le_mul
      (mul_le_mul (show 1+x ≤ 1+x' by linarith) (show 1+y ≤ 1+y' by linarith)
        (by linarith) (by linarith))
      (show 1+z ≤ 1+z' by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))


private theorem enclosure {p : ℚ} (hp : 1 < p) {e : ℕ}
    (he : Even e) (h2 : 2 ≤ e) : ∃ i : Fin 3, (fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) p i ≤ 1 / p^e ∧ 1 / p^e ≤ (fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) p i := by
  have hr : e=2 ∨ e=4 ∨ 6≤e := by
    obtain ⟨k,hk⟩ := he
    omega
  rcases hr with rfl | rfl | h6
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · refine ⟨2, by norm_num; positivity, ?_⟩
    change (1:ℚ) / p^e ≤ 1 / p^6
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp.le h6)

private theorem low_nonneg {p : ℚ} (hp : 1 < p) (i : Fin 3) : 0 ≤ (fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) p i := by
  dsimp only
  split <;> positivity

private theorem high_le_one {p : ℚ} (hp : 1 < p) (i : Fin 3) : (fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) p i ≤ 1 := by
  have hn : (1:ℚ) ≤ p ^ (2 * (i.val + 1)) := one_le_pow₀ hp.le
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hn)

set_option maxRecDepth 10000 in
private theorem certificate : ∀ a i j k : Fin 3,
    (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) 3 5 ((![7, 11, 13] : Fin 3 → ℚ) a) ((fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) 3 i) ((fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) 5 j) ((fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) ((![7, 11, 13] : Fin 3 → ℚ) a) k) < 1 ∨
    1 < (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) 3 5 ((![7, 11, 13] : Fin 3 → ℚ) a) ((fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) 3 i) ((fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) 5 j) ((fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) ((![7, 11, 13] : Fin 3 → ℚ) a) k) := by decide +kernel

theorem excludes_three_prime_boxes (a : Fin 3) {e f g : ℕ}
    (he : Even e) (hf : Even f) (hg : Even g)
    (he2 : 2 ≤ e) (hf2 : 2 ≤ f) (hg2 : 2 ≤ g) :
    (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) 3 5 ((![7, 11, 13] : Fin 3 → ℚ) a) (1/3^e) (1/5^f) (1/((![7, 11, 13] : Fin 3 → ℚ) a)^g) ≠ 1 := by
  have h3 : (1:ℚ) < 3 := by decide
  have h5 : (1:ℚ) < 5 := by decide
  have ht : (1:ℚ) < (![7, 11, 13] : Fin 3 → ℚ) a := (by decide : ∀ a : Fin 3, 1 < (![7, 11, 13] : Fin 3 → ℚ) a) a
  obtain ⟨i, hei, hie⟩ := enclosure h3 he he2
  obtain ⟨j, hfj, hjf⟩ := enclosure h5 hf hf2
  obtain ⟨k, hgk, hkg⟩ := enclosure ht hg hg2
  have hle := ratio_antitone h3 h5 ht (low_nonneg h3 i) (low_nonneg h5 j) (low_nonneg ht k)
    (hie.trans (high_le_one h3 i)) (hjf.trans (high_le_one h5 j)) (hkg.trans (high_le_one ht k))
    hei hfj hgk
  have hge := ratio_antitone h3 h5 ht ((low_nonneg h3 i).trans hei) ((low_nonneg h5 j).trans hfj)
    ((low_nonneg ht k).trans hgk) (high_le_one h3 i) (high_le_one h5 j) (high_le_one ht k)
    hie hjf hkg
  intro heq
  rcases certificate a i j k with h | h
  · rw [heq] at hle
    exact (not_lt_of_ge hle) h
  · rw [heq] at hge
    exact (not_lt_of_ge hge) h




open Finset
open NonunitaryFormula
open scoped ArithmeticFunction.sigma

private theorem geom_ratio (p : ℚ) (hp : 1 < p) (e : ℕ) :
    (∑ i ∈ range (e+1), p^i)/p^e = (p-1/p^e)/(p-1) := by
  have hh := geom_sum_mul p (e+1)
  rw [pow_succ] at hh
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p-1 ≠ 0 := by linarith
  field_simp [hp0,hp1]
  linarith only [hh]

theorem no_perfect_three_named_primes {n r : ℕ} (a : Fin 3) (hr : (r : ℚ) = (![7, 11, 13] : Fin 3 → ℚ) a)
    (hn : 0 < n) (hset : n.primeFactors = {3, 5, r})
    (he : Even (n.factorization 3)) (hf : Even (n.factorization 5))
    (hg : Even (n.factorization r)) :
    (∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d) ≠ n := by
  intro h
  have hr3 : r ≠ 3 := by
    intro heq
    subst r
    fin_cases a <;> norm_num at hr
  have hr5 : r ≠ 5 := by
    intro heq
    subst r
    fin_cases a <;> norm_num at hr
  have hpR : 1 < (r:ℚ) := hr ▸ (by decide : ∀ a : Fin 3, 1 < (![7, 11, 13] : Fin 3 → ℚ) a) a
  let e := n.factorization 3
  let f := n.factorization 5
  let g := n.factorization r
  have he2 : 2 ≤ e := by
    have hm : 3 ∈ n.primeFactors := by rw [hset]; simp
    have he' : 0 < e := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hm) hn.ne' (Nat.dvd_of_mem_primeFactors hm)
    obtain ⟨v,hv⟩ := he
    change e=v+v at hv
    omega
  have hf2 : 2 ≤ f := by
    have hm : 5 ∈ n.primeFactors := by rw [hset]; simp
    have hf' : 0 < f := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hm) hn.ne' (Nat.dvd_of_mem_primeFactors hm)
    obtain ⟨v,hv⟩ := hf
    change f=v+v at hv
    omega
  have hg2 : 2 ≤ g := by
    have hm : r ∈ n.primeFactors := by rw [hset]; simp
    have hg' : 0 < g := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hm) hn.ne' (Nat.dvd_of_mem_primeFactors hm)
    obtain ⟨v,hv⟩ := hg
    change g=v+v at hv
    omega
  have expand (F : ℕ → ℕ) : ∏ p ∈ n.primeFactors, F p = F 3 * (F 5 * F r) := by
    rw [hset, Finset.prod_insert (by simp [hr3.symm]), Finset.prod_insert (by simp [hr5.symm]),
      Finset.prod_singleton]
  have hn' : n = 3^e * (5^f * r^g) := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne', expand]
  have hnq : (n:ℚ) = 3^e * (5^f * (r:ℚ)^g) := by exact_mod_cast hn'
  have heq := product_identity hn h
  simp only [expand] at heq
  change (∑ i ∈ range (e+1), 3^i) * ((∑ i ∈ range (f+1), 5^i) *
    ∑ i ∈ range (g+1), r^i) = n + (1+3^e)*((1+5^f)*(1+r^g)) at heq
  have hq : (∑ i ∈ range (e+1), (3:ℚ)^i) * ((∑ i ∈ range (f+1), (5:ℚ)^i) *
    ∑ i ∈ range (g+1), (r:ℚ)^i) = (n:ℚ) + (1+3^e)*((1+5^f)*(1+(r:ℚ)^g)) := by
    exact_mod_cast heq
  have hnormalize (p : ℚ) (hp : 1 < p) (t : ℕ) : (1+p^t)/p^t = 1+1/p^t := by
    rw [add_div, div_self (pow_ne_zero _ (by linarith))]
    ring
  have hdiv := congrArg (fun u : ℚ => u / (3^e * (5^f * (r:ℚ)^g))) hq
  rw [add_div, ← hnq, div_self (by positivity : (n:ℚ) ≠ 0), hnq] at hdiv
  simp only [mul_div_mul_comm] at hdiv
  rw [geom_ratio 3 (by norm_num), geom_ratio 5 (by norm_num), geom_ratio _ hpR] at hdiv
  rw [hnormalize 3 (by norm_num), hnormalize 5 (by norm_num), hnormalize _ hpR] at hdiv
  have hcert := excludes_three_prime_boxes a he hf hg he2 hf2 hg2
  apply hcert
  rw [← hr]
  linarith only [hdiv]

private theorem sum_powers_bound {b p : ℕ} (hb : 1 ≤ b) (hp : b ≤ p) (e : ℕ) :
    (b - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) ≤ b * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hm := Nat.mul_le_mul_left (p ^ e) hp
    calc
      _ ≤ b * p ^ e + (b - 1) * (p ^ e * p) := Nat.add_le_add_right ih _
      _ ≤ (p ^ e * p) + (b - 1) * (p ^ e * p) := Nat.add_le_add_right (by simpa [Nat.mul_comm] using hm) _
      _ = b * (p ^ e * p) := by rw [← one_add_mul, show 1 + (b - 1) = b by omega]

private theorem pri_ge_five {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) (h3 : p ≠ 3) :
    5 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hpo := (Nat.odd_iff.mp (hpp.odd_of_ne_two hp2))
  have ht := hpp.two_le
  omega


private theorem sigma_bound_three {n q r B C : ℕ} (hn : 0 < n)
    (hset : n.primeFactors = {3,q,r}) (hq3 : q ≠ 3) (hr3 : r ≠ 3) (hqr : q ≠ r)
    (hb : 1 ≤ B) (hc : 1 ≤ C) (hqB : B ≤ q) (hrC : C ≤ r) :
    (2*(B-1)*(C-1)) * σ 1 n ≤ (3*B*C) * n := by
  let a := fun p : ℕ => σ 1 (p ^ n.factorization p)
  let b := fun p : ℕ => p ^ n.factorization p
  have expand (F : ℕ → ℕ) : ∏ p ∈ n.primeFactors, F p = F 3 * (F q * F r) := by
    rw [hset, Finset.prod_insert (by simp [hq3.symm,hr3.symm]),
      Finset.prod_insert (by simp [hqr]), Finset.prod_singleton]
  have hσ : σ 1 n = a 3 * (a q * a r) := by
    calc
      _ = ∏ p ∈ n.primeFactors, a p :=
        ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn.ne'
      _ = _ := expand a
  have hn' : n = b 3 * (b q * b r) := by
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').trans (expand b)
  have h3 : 2*a 3 ≤ 3*b 3 := by
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
    exact sum_powers_bound (b:=3) (p:=3) (by decide) (by decide) _
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hq : (B-1)*a q ≤ B*b q := by
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hqp]
    exact sum_powers_bound hb hqB _
  have hr : (C-1)*a r ≤ C*b r := by
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hrp]
    exact sum_powers_bound hc hrC _
  calc
    _ = (2*a 3)*(((B-1)*a q)*((C-1)*a r)) := by rw [hσ]; ring
    _ ≤ (3*b 3)*((B*b q)*(C*b r)) := Nat.mul_le_mul h3 (Nat.mul_le_mul hq hr)
    _ = _ := by rw [hn']; ring

private theorem contradiction_sigma {n : ℕ} (hn : 0 < n)
    (h : ∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d = n)
    (hσ : σ 1 n < 2*n) : False := by
  have hsub : n.divisors.filter (fun d => ¬ d.Coprime (n / d)) ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdv, hdnc⟩ := Finset.mem_filter.mp hd
    have hne : d ≠ n := by
      rintro rfl
      rw [Nat.div_self hn] at hdnc
      exact hdnc (by simp)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hdv,
      lt_of_le_of_ne (Nat.divisor_le hdv) hne⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hσ
  omega

theorem no_odd_three_primes {n : ℕ} (hn : 0 < n) (ho : Odd n) (hsq : IsSquare n)
    (hthree : 3 ∈ n.primeFactors) (hcard : n.primeFactors.card = 3) :
    (∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d) ≠ n := by
  intro hnPerfect
  have hcard2 : (n.primeFactors.erase 3).card = 2 := by
    rw [Finset.card_erase_of_mem hthree, hcard]
  obtain ⟨x,y,hxy,hpair⟩ := Finset.card_eq_two.mp hcard2
  have hsorted : ∃ q r : ℕ, q < r ∧ n.primeFactors.erase 3 = {q,r} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x,y,h,hpair⟩
    · exact ⟨y,x,h,by simpa only [Finset.pair_comm] using hpair⟩
  obtain ⟨q,r,hqr,hpair⟩ := hsorted
  have hqmem : q ∈ n.primeFactors.erase 3 := by rw [hpair]; simp
  have hrmem : r ∈ n.primeFactors.erase 3 := by rw [hpair]; simp
  have hq3 : q ≠ 3 := (Finset.mem_erase.mp hqmem).1
  have hr3 : r ≠ 3 := (Finset.mem_erase.mp hrmem).1
  have hqS := (Finset.mem_erase.mp hqmem).2
  have hrS := (Finset.mem_erase.mp hrmem).2
  have hq5 := pri_ge_five ho hqS hq3
  have hr5 := pri_ge_five ho hrS hr3
  have hset : n.primeFactors = {3,q,r} := by
    rw [← hpair, Finset.insert_erase hthree]
  have hrprime := Nat.prime_of_mem_primeFactors hrS
  have hqprime := Nat.prime_of_mem_primeFactors hqS
  by_cases hq' : q = 5
  · subst q
    by_cases hr17 : 17 ≤ r
    · apply contradiction_sigma hn hnPerfect
      have hb := sigma_bound_three hn hset hq3 hr3 hqr.ne
        (B:=5) (C:=17) (by decide) (by decide) le_rfl hr17
      norm_num at hb
      omega
    · have hrk : r=7 ∨ r=11 ∨ r=13 := by
        interval_cases r <;> norm_num at hrprime <;> norm_num
      have heven (p : ℕ) : Even (n.factorization p) := by
        obtain ⟨m,hm⟩ := hsq
        have hm0 : m ≠ 0 := by
          intro hz
          simp [hz] at hm
          omega
        have hfac : n.factorization p = m.factorization p + m.factorization p := by
          rw [hm,Nat.factorization_mul hm0 hm0,Finsupp.add_apply]
        exact ⟨m.factorization p,hfac⟩
      rcases hrk with rfl | rfl | rfl
      · exact no_perfect_three_named_primes 0 (by decide) hn hset (heven 3) (heven 5) (heven 7) hnPerfect
      · exact no_perfect_three_named_primes 1 (by decide) hn hset (heven 3) (heven 5) (heven 11) hnPerfect
      · exact no_perfect_three_named_primes 2 (by decide) hn hset (heven 3) (heven 5) (heven 13) hnPerfect
  · have hq7 : 7 ≤ q := by
      by_contra! ht
      have hq6 : q = 6 := by omega
      subst q
      exact (by decide : ¬ Nat.Prime 6) hqprime
    have hr11 : 11 ≤ r := by
      by_contra! ht
      interval_cases r <;> (norm_num at hrprime <;> omega)
    apply contradiction_sigma hn hnPerfect
    have hb := sigma_bound_three hn hset hq3 hr3 hqr.ne
      (B:=7) (C:=11) (by decide) (by decide) hq7 hr11
    norm_num at hb
    omega

end NonunitaryThree



/-!
An odd nonunitary-perfect number must be a square, by pairing each
nonunitary divisor with its complementary divisor modulo 2. An upper
bound on the divisor sum excludes small prime supports. For the three
remaining prime triples, interval bounds and exact rational comparisons
exclude every choice of positive even exponents.
-/

namespace OMA.R_mo_306760_R1_H1_R1

open Finset OMA.S_mo_306760
open scoped ArithmeticFunction.sigma


theorem square_of_odd_perfect {n : ℕ} (ho : Odd n)
    (h : nonunitaryDivisorSum n = n) : IsSquare n := by
  classical
  have hn : 0 < n := by obtain ⟨a, ha⟩ := ho; omega
  by_contra hsq
  let D := n.divisors.filter (fun d => ¬ d.Coprime (n / d))
  have hpair (d : ℕ) (hd : d ∈ D) :
      d * (n / d) = n ∧ n / (n / d) = d ∧ n / d ∈ D := by
    obtain ⟨hdm, hdc⟩ := Finset.mem_filter.mp hd
    have hdv := Nat.dvd_of_mem_divisors hdm
    have he := Nat.mul_div_cancel' hdv
    have hnd : 0 < n / d := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
      omega
    have hrev : n / (n / d) = d := by
      have hx : n / d * d = n := by simpa only [Nat.mul_comm] using he
      calc
        n / (n / d) = ((n / d) * d) / (n / d) := congrArg (· / (n / d)) hx.symm
        _ = d := Nat.mul_div_cancel_left _ hnd
    refine ⟨he, hrev, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩, ?_⟩⟩
    · exact ⟨d, by simpa only [Nat.mul_comm] using he.symm⟩
    · rw [hrev, Nat.coprime_comm]
      exact hdc
  have hodd (d : ℕ) (hd : d ∈ D) : (d : ZMod 2) = 1 := by
    have hd' := (Nat.odd_mul.mp (show Odd (d * (n / d)) by
      rw [(hpair d hd).1]; exact ho)).1
    obtain ⟨a, ha⟩ := hd'
    rw [ha]
    simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
  have hzero : ∑ d ∈ D, (d : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun d _ => n / d)
    · intro d hd
      rw [hodd d hd, hodd _ (hpair d hd).2.2]
      decide
    · intro d hd _
      intro he
      apply hsq
      exact ⟨d, by simpa [he] using (hpair d hd).1.symm⟩
    · exact fun d hd => (hpair d hd).2.2
    · exact fun d hd => (hpair d hd).2.1
  change ∑ d ∈ D, d = n at h
  have hcast := congrArg (fun a : ℕ => (a : ZMod 2)) h
  rw [Nat.cast_sum, hzero] at hcast
  obtain ⟨a, ha⟩ := ho
  rw [ha] at hcast
  simpa [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide] using hcast



private theorem sum_powers_bound {b p : ℕ} (hb : 1 ≤ b) (hp : b ≤ p) (e : ℕ) :
    (b - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) ≤ b * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hm := Nat.mul_le_mul_left (p ^ e) hp
    calc
      _ ≤ b * p ^ e + (b - 1) * (p ^ e * p) := Nat.add_le_add_right ih _
      _ ≤ (p ^ e * p) + (b - 1) * (p ^ e * p) := Nat.add_le_add_right (by simpa [Nat.mul_comm] using hm) _
      _ = b * (p ^ e * p) := by rw [← one_add_mul, show 1 + (b - 1) = b by omega]

private theorem pri_ge_five {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) (h3 : p ≠ 3) :
    5 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hpo := (Nat.odd_iff.mp (hpp.odd_of_ne_two hp2))
  have ht := hpp.two_le
  omega

theorem sigma_lt_double {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (hc : if 3 ∈ n.primeFactors then n.primeFactors.card ≤ 2 else n.primeFactors.card ≤ 3) :
    σ 1 n < 2 * n := by
  let S := n.primeFactors
  let a := fun p : ℕ => σ 1 (p ^ n.factorization p)
  let b := fun p : ℕ => p ^ n.factorization p
  have hσ : σ 1 n = ∏ p ∈ S, a p := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn.ne']
    rfl
  have hnprod : n = ∏ p ∈ S, b p := Nat.prod_primeFactors_pow_factorization hn.ne'
  have hprod (T : Finset ℕ) (hT : T ⊆ S) (h3 : 3 ∉ T) :
      4 ^ T.card * (∏ p ∈ T, a p) ≤ 5 ^ T.card * ∏ p ∈ T, b p := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have hpS : p ∈ S := hT hp
    have hpprime := Nat.prime_of_mem_primeFactors hpS
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hpprime]
    exact sum_powers_bound (by decide) (pri_ge_five ho hpS hp3) _
  by_cases h3 : 3 ∈ S
  · have hc' : S.card ≤ 2 := by simpa [S, h3] using hc
    let T := S.erase 3
    have hT : T.card ≤ 1 := by
      change (S.erase 3).card ≤ 1
      rw [Finset.card_erase_of_mem h3]
      omega
    have hrest := hprod T (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    have hunif : 4 * (∏ p ∈ T, a p) ≤ 5 * ∏ p ∈ T, b p := by
      rcases (show T.card = 0 ∨ T.card = 1 by omega) with hz | hw
      · simp only [hz, pow_zero, one_mul] at hrest
        calc
          _ ≤ 4 * (∏ p ∈ T, b p) := Nat.mul_le_mul_left _ hrest
          _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
      · simpa [hw] using hrest
    have h3bound : 2 * a 3 ≤ 3 * b 3 := by
      dsimp [a,b]
      rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
      exact sum_powers_bound (b:=3) (p:=3) (by decide) (by decide) _
    have hh := Nat.mul_le_mul h3bound hunif
    have hs : 8 * σ 1 n ≤ 15 * n := by
      rw [hσ, hnprod, ← Finset.mul_prod_erase S a h3, ← Finset.mul_prod_erase S b h3]
      simpa only [T, Nat.mul_mul_mul_comm, show 2 * 4 = 8 by decide, show 3 * 5 = 15 by decide] using hh
    omega
  · have hc' : S.card ≤ 3 := by simpa [S,h3] using hc
    have hh := hprod S Subset.rfl h3
    rw [← hσ, ← hnprod] at hh
    generalize he : S.card = m at hh hc'
    interval_cases m <;> norm_num at hh <;> omega

theorem not_nonunitary_perfect_of_small_support {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (hc : if 3 ∈ n.primeFactors then n.primeFactors.card ≤ 2 else n.primeFactors.card ≤ 3) :
    (∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d) ≠ n := by
  intro h
  have hsub : n.divisors.filter (fun d => ¬ d.Coprime (n / d)) ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdv, hdnc⟩ := Finset.mem_filter.mp hd
    have hne : d ≠ n := by
      rintro rfl
      rw [Nat.div_self hn] at hdnc
      exact hdnc (by simp)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hdv,
      lt_of_le_of_ne (Nat.divisor_le hdv) hne⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
  have hh := sigma_lt_double hn ho hc
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hh
  omega


/-- Odd squares divisible by three with at least four distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → IsSquare n → 3 ∈ n.primeFactors →
    4 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

/-- Odd squares coprime to three with at least four distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → IsSquare n → 3 ∉ n.primeFactors →
    4 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

theorem main : H1 → H2 → OMA.R_mo_306760_R1.H1 := by
  intro withThree withoutThree n hn ho _ hnPerfect
  have hs := square_of_odd_perfect ho hnPerfect
  have hlarge : ¬ (if 3 ∈ n.primeFactors then n.primeFactors.card ≤ 2
      else n.primeFactors.card ≤ 3) := by
    intro hsmall
    exact not_nonunitary_perfect_of_small_support hn ho hsmall hnPerfect
  by_cases h3 : 3 ∈ n.primeFactors
  · simp only [if_pos h3] at hlarge
    by_cases hexact : n.primeFactors.card = 3
    · exact NonunitaryThree.no_odd_three_primes hn ho hs h3 hexact hnPerfect
    · exact withThree n hn ho hs h3 (by omega) hnPerfect
  · simp only [if_neg h3] at hlarge
    exact withoutThree n hn ho hs h3 (by omega) hnPerfect

end OMA.R_mo_306760_R1_H1_R1
