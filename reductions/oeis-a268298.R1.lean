import OMAStatements.S_oeis_a268298

namespace OMA.R_oeis_a268298_R1
open OMA.S_oeis_a268298 Polynomial Finset


private def P (d e : ℕ) : ℤ := (-1 : ℤ)^(e-1) * ((3*d).choose (e-1) : ℤ)
private def M (d e : ℕ) : ℤ := (-1 : ℤ)^d * (e.choose (3*d-1) : ℤ)

private lemma coefficient_one_sub_X (k i : ℕ) :
    (((1-X) ^ k : ℤ[X]).coeff i) = (-1 : ℤ)^i * (k.choose i : ℤ) := by
  have h : ((1-X) ^ k : ℤ[X]) = C ((-1 : ℤ)^k) * (X + C (-1))^k := by
    rw [map_pow, ← mul_pow]
    congr 1
    simp [sub_eq_add_neg]
  rw [h,coeff_C_mul,coeff_X_add_C_pow]
  by_cases hi : i ≤ k
  · rw [← mul_assoc, ← pow_add, show k+(k-i)=i+2*(k-i) by omega, pow_add,pow_mul]
    norm_num
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]

private lemma positive_coefficient {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    ((X ^ d * (1-X^d)^(3*d) : ℤ[X]).coeff N) = if d ∣ N then P d (N/d) else 0 := by
  have he : (X ^ d * (1-X^d)^(3*d) : ℤ[X]) =
      expand ℤ d (X * (1-X)^(3*d)) := by
    simp [map_mul,map_sub,map_pow,expand_X]
  rw [he,coeff_expand hd]
  split_ifs with h
  · rw [← pow_one (X : ℤ[X]),coeff_X_pow_mul']
    have hpos : 1 ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdN)
    rw [if_pos hpos, pow_one, coefficient_one_sub_X]
    rfl
  · rfl

private def negativeTerm (d N : ℕ) : ℤ :=
  if 3 * d ^ 2 - d ≤ N ∧ d ∣ (N - (3 * d ^ 2 - d)) then
    (-1) ^ d * (Nat.choose (3*d + (N-(3*d^2-d))/d-1) ((N-(3*d^2-d))/d) : ℤ)
  else 0

private lemma negative_coefficient {d N : ℕ} (hd : 0 < d) :
    negativeTerm d N = if d ∣ N then M d (N/d) else 0 := by
  let T := 3*d^2-d
  have hT : T = d*(3*d-1) := by
    dsimp [T]
    rw [Nat.mul_sub_left_distrib,mul_one]
    congr 1
    ring
  have hTd : d ∣ T := hT ▸ dvd_mul_right _ _
  by_cases hD : d ∣ N
  · let e := N/d
    have he : N = d*e := (Nat.mul_div_cancel' hD).symm
    have hequiv : T ≤ N ↔ 3*d-1 ≤ e := by
      rw [hT,he]
      exact Nat.mul_le_mul_left_iff hd
    have hdiff : (N-T)/d = e-(3*d-1) := by
      rw [he,hT,← Nat.mul_sub_left_distrib, mul_comm d, Nat.mul_div_cancel _ hd]
    unfold negativeTerm
    change (if T ≤ N ∧ d ∣ N-T then (-1 : ℤ)^d * ((3*d+(N-T)/d-1).choose ((N-T)/d) : ℤ) else 0) = _
    rw [if_pos hD]
    by_cases h : T ≤ N
    · rw [if_pos ⟨h,Nat.dvd_sub hD hTd⟩,hdiff,show 3*d+(e-(3*d-1))-1=e by have := hequiv.mp h; omega]
      rw [Nat.choose_symm (hequiv.mp h)]
      rfl
    · have ht : e < 3*d-1 := Nat.lt_of_not_ge (fun hle => h (hequiv.mpr hle))
      rw [if_neg (fun hc => h hc.1)]
      simp [M,show N/d=e by rfl,Nat.choose_eq_zero_of_lt ht]
  · unfold negativeTerm
    rw [if_neg hD,if_neg]
    intro hex
    exact hD ((Nat.dvd_sub_iff_left hex.1 hTd).mp hex.2)

private lemma divisor_formula (N : ℕ) (hN : 0 < N) :
    a N = ∑ d ∈ N.divisors, (P d (N/d) + M d (N/d)) := by
  unfold a
  rw [if_neg hN.ne',zero_add,← Finset.sum_add_distrib]
  have hsub : N.divisors ⊆ Finset.Icc 1 N := by
    intro d hd
    have hD := (Nat.mem_divisors.mp hd).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hD hN,Nat.le_of_dvd hN hD⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro d hd
    have hdN := (Finset.mem_Icc.mp (hsub hd))
    have hD := (Nat.mem_divisors.mp hd).1
    rw [positive_coefficient hdN.1 hdN.2]
    change (if d ∣ N then P d (N/d) else 0) + negativeTerm d N = _
    rw [negative_coefficient hdN.1]
    simp only [if_pos hD]
  · intro d hd hnot
    have hdN := Finset.mem_Icc.mp hd
    have hnd : ¬ d ∣ N := fun h => hnot (Nat.mem_divisors.mpr ⟨h,hN.ne'⟩)
    rw [positive_coefficient hdN.1 hdN.2, if_neg hnd]
    change 0 + negativeTerm d N = _
    rw [negative_coefficient hdN.1, if_neg hnd, add_zero]

private def divisibleSector (N : ℕ) : Finset (ℕ × ℕ) :=
  N.divisorsAntidiagonal.filter fun b => 3 ∣ b.2

private def residualSector (N : ℕ) : Finset (ℕ × ℕ) :=
  N.divisorsAntidiagonal.filter fun b => ¬ 3 ∣ b.2

private def partner (b : ℕ × ℕ) : ℕ × ℕ := (b.2/3,3*b.1)

private lemma partner_mem {N : ℕ} {b : ℕ × ℕ} (hb : b ∈ divisibleSector N) :
    partner b ∈ divisibleSector N := by
  obtain ⟨hb₀,h3⟩ := Finset.mem_filter.mp hb
  obtain ⟨hprod,hN⟩ := Nat.mem_divisorsAntidiagonal.mp hb₀
  apply Finset.mem_filter.mpr
  refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hN⟩,dvd_mul_right _ _⟩
  change b.2/3*(3*b.1)=N
  calc
    b.2/3*(3*b.1) = b.1*(3*(b.2/3)) := by ring
    _ = b.1*b.2 := by rw [Nat.mul_div_cancel' h3]
    _ = N := hprod

private lemma partner_involutive {N : ℕ} {b : ℕ × ℕ} (hb : b ∈ divisibleSector N) :
    partner (partner b) = b := by
  have h3 := (Finset.mem_filter.mp hb).2
  apply Prod.ext
  · change (3*b.1)/3=b.1
    omega
  · exact Nat.mul_div_cancel' h3

private lemma sign_partner {N : ℕ} {b : ℕ × ℕ} (hb : b ∈ divisibleSector N) :
    P b.1 b.2 = - M (partner b).1 (partner b).2 := by
  obtain ⟨hb₀,h3⟩ := Finset.mem_filter.mp hb
  have hpos : 0 < b.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hb₀)
  have hm := Nat.mul_div_cancel' h3
  have he : (-1 : ℤ)^b.2 = (-1 : ℤ)^(b.2/3) := by
    calc
      (-1 : ℤ)^b.2 = (-1 : ℤ)^(3*(b.2/3)) := by rw [hm]
      _ = _ := by rw [pow_mul]; norm_num
  have hsign : (-1 : ℤ)^(b.2-1) = -((-1 : ℤ)^(b.2/3)) := by
    rw [← he]
    nth_rw 2 [show b.2 = (b.2-1)+1 by omega]
    rw [pow_succ]
    ring
  simp only [P,M,partner]
  rw [hm,hsign,neg_mul]

private lemma divisible_sector_zero (N : ℕ) :
    (∑ b ∈ divisibleSector N, (P b.1 b.2+M b.1 b.2)) = 0 := by
  have hp : (∑ b ∈ divisibleSector N, P b.1 b.2) = ∑ b ∈ divisibleSector N, -(M b.1 b.2) := by
    apply Finset.sum_bij' (fun b _ => partner b) (fun b _ => partner b)
      (fun _ hb => partner_mem hb) (fun _ hb => partner_mem hb)
      (fun _ hb => partner_involutive hb) (fun _ hb => partner_involutive hb)
    intro b hb
    exact sign_partner hb
  rw [Finset.sum_add_distrib,hp,Finset.sum_neg_distrib,neg_add_cancel]

/-- All terms in the sector with quotient divisible by three cancel in pairs. -/
theorem residual_formula (N : ℕ) (hN : 0 < N) :
    a N = ∑ b ∈ residualSector N, (P b.1 b.2 + M b.1 b.2) := by
  rw [divisor_formula N hN, ← Nat.sum_divisorsAntidiagonal (fun d e => P d e + M d e)]
  rw [← Finset.sum_filter_add_sum_filter_not N.divisorsAntidiagonal (fun b => 3 ∣ b.2)]
  change (∑ b ∈ divisibleSector N, (P b.1 b.2 + M b.1 b.2)) +
    (∑ b ∈ residualSector N, (P b.1 b.2 + M b.1 b.2)) = _
  rw [divisible_sector_zero,zero_add]

private lemma residual_three_pow (k : ℕ) : residualSector (3^k) = {(3^k,1)} := by
  ext b
  rcases b with ⟨d,e⟩
  simp only [residualSector,Finset.mem_filter,Nat.mem_divisorsAntidiagonal,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hprod,hN⟩,h3⟩
    have he : e ∣ 3^k := ⟨d,by rw [← hprod,mul_comm]⟩
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp he
    have h0 : j = 0 := by
      by_contra h
      exact h3 (dvd_pow_self 3 h)
    subst j
    simp_all
  · intro he
    rw [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    simp

/-- On powers of three, the only surviving divisor pair has quotient one. -/
theorem coefficient_three_pow (k : ℕ) : a (3^k) = 1 := by
  have hp : 0 < 3^k := pow_pos (by decide) _
  rw [residual_formula _ hp, residual_three_pow,Finset.sum_singleton]
  have hM : 1 < 3*3^k-1 := by omega
  simp [P,M,Nat.choose_eq_zero_of_lt hM]

private lemma residual_three_pow_mul_prime (k p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    residualSector (3^k*p) = {(3^k*p,1),(3^k,p)} := by
  have hN : 3^k*p ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne_zero
  have hn3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  ext b
  rcases b with ⟨d,e⟩
  simp only [residualSector,Finset.mem_filter,Nat.mem_divisorsAntidiagonal,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hprod,_⟩,h3⟩
    have he : e ∣ 3^k*p := ⟨d,by rw [← hprod,mul_comm]⟩
    have hc : Nat.Coprime e (3^k) := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right k
    have he' : e ∣ p := hc.dvd_of_dvd_mul_left he
    rcases (Nat.dvd_prime hp).mp he' with rfl | rfl
    · left
      simp only [mul_one] at hprod
      rw [hprod]
    · right
      have hd := Nat.eq_of_mul_eq_mul_right hp.pos hprod
      rw [hd]
  · rintro (h | h)
    · rw [Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp [hN]
    · rw [Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨⟨rfl,hN⟩,hn3⟩

private lemma unit_pair {d : ℕ} (hd : 0 < d) : P d 1 + M d 1 = 1 := by
  have hm : 1 < 3*d-1 := by omega
  simp [P,M,Nat.choose_eq_zero_of_lt hm]

/-- After the cancellation, a single nontrivial prime quotient leaves a
nonzero binomial contribution. -/
theorem coefficient_three_pow_mul_prime_ne_one (k p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    a (3^k*p) ≠ 1 := by
  have hd : 0 < 3^k := pow_pos (by decide) _
  have hN : 0 < 3^k*p := Nat.mul_pos hd hp.pos
  have hpair : (3^k*p,1) ∉ ({(3^k,p)} : Finset (ℕ × ℕ)) := by simp [hp.ne_one.symm]
  rw [residual_formula _ hN, residual_three_pow_mul_prime k p hp hp3,
    Finset.sum_insert hpair,Finset.sum_singleton,unit_pair hN]
  intro he
  have hz : P (3^k) p + M (3^k) p = 0 := by
    change (1 : ℤ) + (P (3^k) p + M (3^k) p) = 1 at he
    exact add_left_cancel (show (1 : ℤ) + (P (3^k) p + M (3^k) p) = 1+0 from by simpa using he)
  let d := 3^k
  change P d p + M d p = 0 at hz
  have hdpos : 0 < d := hd
  have hdodd : Odd d := (by decide : Odd (3 : ℕ)).pow
  have hsgn : (-1 : ℤ)^d = -1 := hdodd.neg_one_pow
  by_cases hp2 : p = 2
  · subst p
    simp [P,M,hsgn,Nat.choose_one_right] at hz
    have hlo : 0 < ((3*d : ℕ) : ℤ) := by positivity
    have hn : 0 ≤ ((Nat.choose 2 (3*d-1) : ℕ) : ℤ) := by positivity
    omega
  have hpodd := hp.odd_of_ne_two hp2
  have hDodd : Odd (3*d) := (by decide : Odd (3 : ℕ)).mul hdodd
  have hsignP : (-1 : ℤ)^(p-1)=1 := by
    obtain ⟨j,hj⟩ := hpodd
    have he : Even (p-1) := ⟨j,by omega⟩
    exact he.neg_one_pow
  have hneq : p ≠ 3*d := by
    intro he
    have hpD : 3 ∣ p := he.symm ▸ dvd_mul_right _ _
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hpD).symm
  simp [P,M,hsgn,hsignP] at hz
  obtain ⟨j,hj⟩ := hpodd
  obtain ⟨l,hl⟩ := hDodd
  by_cases h : p < 3*d
  · have hz₀ : p < 3*d-1 := by omega
    have hpos : 0 < (3*d).choose (p-1) := Nat.choose_pos (by omega)
    rw [Nat.choose_eq_zero_of_lt hz₀] at hz
    omega
  · have hz₀ : 3*d < p-1 := by omega
    have hpos : 0 < p.choose (3*d-1) := Nat.choose_pos (by omega)
    rw [Nat.choose_eq_zero_of_lt hz₀] at hz
    omega

/-- The signed binomial sum after pairing off the quotients divisible by
three and removing the contribution of `(N,1)`. -/
private def residual (N : ℕ) : ℤ :=
  ∑ b ∈ (residualSector N).erase (N,1), (P b.1 b.2 + M b.1 b.2)

/-- For even inputs with at least two prime factors counted with multiplicity
outside the power of three, the remaining signed sum is nonzero. -/
def H1 : Prop := ∀ N : ℕ, 0 < N → Even N →
  (¬ ∃ k p : ℕ, p.Prime ∧ p ≠ 3 ∧ N = 3^k*p) → residual N ≠ 0

/-- The corresponding nonvanishing condition on odd inputs. -/
def H2 : Prop := ∀ N : ℕ, 0 < N → Odd N → (¬ ∃ k, N = 3^k) →
  (¬ ∃ k p : ℕ, p.Prime ∧ p ≠ 3 ∧ N = 3^k*p) → residual N ≠ 0


section


private lemma coefficient_residual (N : ℕ) (hN : 0 < N) : a N = residual N + 1 := by
  have hpair : (N,1) ∈ residualSector N := by
    simp [residualSector,Nat.mem_divisorsAntidiagonal,hN.ne']
  rw [residual_formula N hN]
  unfold residual
  rw [← Finset.sum_erase_add _ _ hpair, unit_pair hN]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268298.main := by
  intro h₁ h₂ N hN
  constructor
  · intro h
    by_contra! hpow
    have hnot : ¬ ∃ k p : ℕ, p.Prime ∧ p ≠ 3 ∧ N = 3^k*p := by
      rintro ⟨k,p,hp,hp3,rfl⟩
      exact coefficient_three_pow_mul_prime_ne_one k p hp hp3 h
    have hres : residual N = 0 := by
      rw [coefficient_residual N hN] at h
      omega
    rcases Nat.even_or_odd N with he | ho
    · exact h₁ N hN he hnot hres
    · exact h₂ N hN ho (fun ⟨k,hk⟩ => hpow k hk) hnot hres
  · rintro ⟨k,rfl⟩
    exact coefficient_three_pow k

end
end OMA.R_oeis_a268298_R1
