import OMAReductions.R_mo_306760_R1

/-!
An odd nonunitary-perfect number must be a square, by pairing each
nonunitary divisor with its complementary divisor modulo 2. An upper
bound on the divisor sum excludes small prime supports.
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


/-- Odd squares divisible by three with at least three distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → IsSquare n → 3 ∈ n.primeFactors →
    3 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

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
    exact withThree n hn ho hs h3 (by omega) hnPerfect
  · simp only [if_neg h3] at hlarge
    exact withoutThree n hn ho hs h3 (by omega) hnPerfect

end OMA.R_mo_306760_R1_H1_R1
