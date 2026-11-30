import OMAReductions.R_oeis_a400171_R2
import Mathlib

namespace A400171Sparse

open OMA.S_oeis_a400171

theorem prime_power_forces_two {p e : ℕ} (hp : p.Prime)
    (hcap : ¬ p^p ∣ p^(e+1))
    (hdiv : primorialLog (p^(e+1)) ∣ arithmeticDerivative (p^(e+1))) :
    p = 2 ∧ e = 0 := by
  have hfac : (p ^ (e+1)).factorization p = e+1 := by
    simp [Nat.factorization_pow, hp.factorization_self]
  rw [arithmeticDerivative, primorialLog, Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,
    Finset.sum_singleton, Finset.sum_singleton, hfac, pow_succ, Nat.mul_div_cancel _ hp.pos] at hdiv
  have hd : primorial (p-1) ∣ p^e := Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos _) hdiv
  have hp2 : p = 2 := by
    by_contra hne
    have hpgt := hp.two_le
    have hd2 : 2 ∣ primorial (p-1) := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
    have hh := Nat.prime_two.dvd_of_dvd_pow (hd2.trans hd)
    rcases (Nat.dvd_prime hp).mp hh with h | h
    · omega
    · exact hne h.symm
  subst p
  refine ⟨rfl, ?_⟩
  by_contra he
  exact hcap (pow_dvd_pow 2 (by omega))


open Finset

private theorem lower_primorial {q : ℕ} (hq : 21 ≤ q) :
    3 * q^2 < primorial (q - 1) := by
  let half := (q - 1) / 2
  let quarter := half / 2
  have hhalf : 10 ≤ half := by dsimp [half]; omega
  have hquarter : 5 ≤ quarter := by dsimp [quarter]; omega
  obtain ⟨r, hr, hr₁, hr₂⟩ := Nat.bertrand half (by omega)
  obtain ⟨s, hs, hs₁, hs₂⟩ := Nat.bertrand quarter (by omega)
  have hrq : r ≤ q - 1 := by dsimp [half] at hr₂; omega
  have hsle : s ≤ half := by dsimp [quarter] at hs₂; omega
  have hsr : s < r := hsle.trans_lt hr₁
  have h5s : 5 < s := hquarter.trans_lt hs₁
  have h1 : q ≤ 2 * r := by dsimp [half] at hr₁; omega
  have h2 : q ≤ 4 * s := by dsimp [quarter,half] at hs₁; omega
  have hs' : s ≤ q-1 := hsr.le.trans hrq
  have hsub : ({2,3,5,s,r} : Finset ℕ) ⊆ (q-1).primesLE := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_three⟩
    · exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_five⟩
    · exact Nat.mem_primesLE.mpr ⟨hs', hs⟩
    · exact Nat.mem_primesLE.mpr ⟨hrq, hr⟩
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub
  have heq : (∏ x ∈ ({2,3,5,s,r} : Finset ℕ), x) = 30*(s*r) := by
    have h3s : 3 ≠ s := by omega
    have h3r : 3 ≠ r := by omega
    have h2s : 2 ≠ s := by omega
    have h2r : 2 ≠ r := by omega
    have h5s' : 5 ≠ s := by omega
    have h5r : 5 ≠ r := by omega
    simp [prod_insert, h2s, h2r, h3s, h3r, h5s', h5r, hsr.ne]; ring
  rw [heq, ← primorial_eq_prod_primesLE] at hprod
  have hd := hprod
  have hbound := Nat.le_of_dvd (primorial_pos _) hd
  have hm := Nat.mul_le_mul h1 h2
  have hq2 : 0 < q^2 := pow_pos (by omega) _
  nlinarith only [hm,hbound,hq2]

theorem sparse_large_excludes {k q : ℕ} (sf : Squarefree k)
    (hcard : k.primeFactors.card ≤ 3) (hq : q ∈ k.primeFactors)
    (hmax : ∀ p ∈ k.primeFactors, p ≤ q) (hlarge : 21 ≤ q) :
    ¬ primorialLog k ∣ arithmeticDerivative k := by
  intro hd
  have hk : 0 < k := Nat.pos_of_ne_zero sf.ne_zero
  have hfac (p : ℕ) (hp : p ∈ k.primeFactors) : k.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hval (p : ℕ) (hp : p ∈ k.primeFactors) : k/p ≤ q^2 := by
    have hp' := (Nat.prime_of_mem_primeFactors hp).pos
    have hp_prod := Finset.mul_prod_erase k.primeFactors (fun p => p) hp
    rw [Nat.prod_primeFactors_of_squarefree sf] at hp_prod
    have heq : k/p = ∏ r ∈ k.primeFactors.erase p, r := by
      calc
        k/p = (p * ∏ r ∈ k.primeFactors.erase p, r)/p := congrArg (· / p) hp_prod.symm
        _ = _ := Nat.mul_div_cancel_left _ hp'
    rw [heq]
    have hsmall : (k.primeFactors.erase p).card ≤ 2 := by
      have := Finset.card_erase_add_one hp
      omega
    exact (Finset.prod_le_pow_card _ (fun r => r) q fun r hr => hmax r (Finset.mem_of_mem_erase hr)).trans
      (Nat.pow_le_pow_right (by omega) hsmall)
  have hder : arithmeticDerivative k ≤ 3*q^2 := by
    unfold arithmeticDerivative
    calc
      _ ≤ k.primeFactors.card • (q^2) := Finset.sum_le_card_nsmul _ _ _ (fun p hp => by
        rw [hfac p hp, one_mul]
        exact hval p hp)
      _ ≤ 3*q^2 := by simp only [nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hcard
  have hlog : primorial (q-1) ≤ primorialLog k := by
    simpa only [primorialLog, hfac q hq, one_mul] using
      (Finset.single_le_sum (f := fun p => k.factorization p * primorial (p-1))
        (fun _ _ => Nat.zero_le _) hq)
  have hdpos : 0 < arithmeticDerivative k := by
    have hf := Finset.single_le_sum (f := fun p => k.factorization p * (k/p))
      (fun _ _ => Nat.zero_le _) hq
    rw [hfac q hq, one_mul] at hf
    exact (Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_primeFactors hq))
      (Nat.prime_of_mem_primeFactors hq).pos).trans_le hf
  exact (lower_primorial hlarge).not_ge (hlog.trans ((Nat.le_of_dvd hdpos hd).trans hder))

private def smallPrimes : Finset ℕ := {2,3,5,7,11,13,17,19}
private def supportDer (s : Finset ℕ) : ℕ := ∑ p ∈ s, ∏ r ∈ s.erase p, r
private def supportLog (s : Finset ℕ) : ℕ := ∑ p ∈ s, primorial (p-1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem smallSupportTable : ∀ s ∈ smallPrimes.powerset, s.Nonempty → s.card ≤ 3 →
    supportLog s ∣ supportDer s → (∏ p ∈ s, p) ∈ ({2,10,15} : Finset ℕ) ∧ supportDer s = supportLog s := by
  decide +kernel

theorem squarefree_sparse_classified {k : ℕ} (hk : 1 < k) (sf : Squarefree k)
    (hcard : k.primeFactors.card ≤ 3) (hd : primorialLog k ∣ arithmeticDerivative k) :
    k ∈ ({2,10,15} : Finset ℕ) ∧ arithmeticDerivative k = primorialLog k := by
  have hne : k.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Nat.primeFactors_eq_empty.mp h
    omega
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image k.primeFactors (fun p => p) hne
  have hqbound : q < 21 := by
    by_contra! h
    exact sparse_large_excludes sf hcard hq hmax h hd
  have hprimes : Nat.primesLE 20 = smallPrimes := by decide +kernel
  have hparts : k.primeFactors ⊆ smallPrimes := by
    rw [← hprimes]
    exact fun p hp => Nat.mem_primesLE.mpr ⟨by have := hmax p hp; omega,
      Nat.prime_of_mem_primeFactors hp⟩
  have hfac (p : ℕ) (hp : p ∈ k.primeFactors) : k.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hlog : primorialLog k = supportLog k.primeFactors := by
    unfold primorialLog supportLog
    exact Finset.sum_congr rfl (fun p hp => by rw [hfac p hp, one_mul])
  have hder : arithmeticDerivative k = supportDer k.primeFactors := by
    unfold arithmeticDerivative supportDer
    apply Finset.sum_congr rfl
    intro p hp
    rw [hfac p hp, one_mul]
    have hp_prod := Finset.mul_prod_erase k.primeFactors (fun p => p) hp
    rw [Nat.prod_primeFactors_of_squarefree sf] at hp_prod
    calc
      k/p = (p * ∏ r ∈ k.primeFactors.erase p, r)/p := congrArg (· / p) hp_prod.symm
      _ = _ := Nat.mul_div_cancel_left _ (Nat.prime_of_mem_primeFactors hp).pos
  rw [hlog, hder] at hd ⊢
  simpa only [Nat.prod_primeFactors_of_squarefree sf] using
    smallSupportTable k.primeFactors (Finset.mem_powerset.mpr hparts) hne hcard hd


end A400171Sparse

open OMA.S_oeis_a400171

theorem OMA.solution : OMA.R_oeis_a400171_R2.H1 := by
  intro k hk hcap hd hcases
  rcases hcases with hpow | ⟨hsf, hsmall⟩
  · obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).mp hpow
    cases a with
    | zero => simp at ha
    | succ e =>
      obtain ⟨rfl, rfl⟩ := A400171Sparse.prime_power_forces_two hp (hcap _ hp) hd
      change (2 : ℕ) ∈ ({2,10,15} : Finset ℕ) ∧
        arithmeticDerivative 2 / primorialLog 2 = 1 ∧ Squarefree (2 : ℕ)
      have hD : arithmeticDerivative 2 = 1 := by
        simp [arithmeticDerivative, Nat.prime_two, Nat.Prime.factorization_self]
      have hL : primorialLog 2 = 1 := by
        simp [primorialLog, Nat.prime_two, Nat.Prime.factorization_self]
      exact ⟨by decide, by simp [hD,hL], Nat.prime_two.squarefree⟩
  · obtain ⟨hm, hEq⟩ := A400171Sparse.squarefree_sparse_classified hk hsf hsmall hd
    have hL : 0 < primorialLog k := by
      obtain ⟨p, hp⟩ : k.primeFactors.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have := Nat.primeFactors_eq_empty.mp h
        omega
      have hf := Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
      have hb := Finset.single_le_sum (f := fun r => k.factorization r * primorial (r-1))
        (fun _ _ => Nat.zero_le _) hp
      rw [hf, one_mul] at hb
      exact (primorial_pos _).trans_le hb
    exact ⟨hm, by rw [hEq, Nat.div_self hL], hsf⟩
