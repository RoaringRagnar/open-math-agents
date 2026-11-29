import OMAReductions.R_oeis_a062854_R1

/-! The finite part of the multiplication-table increment inequality.

For small tables, test whether a divisor of a last-row product can occur
strictly between the multiplier and the new row. For the other inputs, group
nearby n so the same prime count and rational bound for log n apply across
an interval. Compute the prime-count increments on disjoint intervals.
-/

namespace OMA.A062854Finite
open OMA.S_oeis_a062854 OMA.R_oeis_a062854_R1 Finset Real

private lemma table_mono {n m : ℕ} (h : n ≤ m) :
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image fun p : ℕ × ℕ => p.1*p.2) ⊆
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).image fun p : ℕ × ℕ => p.1*p.2) := by
  apply Finset.image_subset_image
  exact Finset.product_subset_product (Finset.Icc_subset_Icc_right h) (Finset.Icc_subset_Icc_right h)


private lemma log_fraction_bound {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    2*(x-y)/(x+y) ≤ log x - log y := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have hsum : 0 < x+y := by positivity
  let t := (x-y)/(x+y)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hsum.le
  have htl : t<1 := (div_lt_one hsum).mpr (by linarith)
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_nonneg ht])
  have hfirst := h.summable.sum_le_tsum (Finset.range 1) (fun i _ => by positivity : ∀ i ∉ Finset.range 1, 0 ≤
      (2:ℝ)*(1/(2*(i:ℝ)+1))*t^(2*i+1))
  rw [h.tsum_eq] at hfirst
  simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero, mul_zero,zero_add,
    div_one,mul_one,pow_one] at hfirst
  have he : (1+t)/(1-t)=x/y := by
    dsimp [t]
    field_simp [ne_of_gt hsum,ne_of_gt hy]
    ring
  rw [← Real.log_div (by linarith) (by linarith),he,Real.log_div hx.ne' hy.ne'] at hfirst
  simpa only [t,mul_div_assoc] using hfirst

private lemma log_num_den (n e : ℕ) (hn : 0 < n) (hbn : 2^e ≤ n) :
    let b := 2^e
    let L := 693*e*(n+b)+2000*(n-b)
    let D := 1000*(n+b)
    (L:ℝ)/(D:ℝ) ≤ log (n:ℝ) := by
  let b := 2^e
  change b ≤ n at hbn
  have hb : 0 < b := by dsimp [b]; positivity
  have hx : 0 < (b:ℝ) := by exact_mod_cast hb
  have hxy : (b:ℝ) ≤ n := by exact_mod_cast hbn
  have h := log_fraction_bound hx hxy
  have hex : log (b:ℝ) = e*log 2 := by dsimp [b]; push_cast; rw [Real.log_pow]
  have hlog := mul_le_mul_of_nonneg_left (show (693:ℝ)/1000 ≤ log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg e)
  rw [hex] at h
  change ((↑(693*e*(n+b)+2000*(n-b)):ℝ))/(↑(1000*(n+b)):ℝ) ≤ log (n:ℝ)
  push_cast [Nat.cast_sub hbn]
  have he : ((693:ℝ)*↑e*(↑n+↑b)+2000*(↑n-↑b))/(1000*(↑n+↑b)) =
      (e:ℝ)*(693/1000)+2*(↑n-↑b)/(↑n+↑b) := by
    field_simp [ne_of_gt (show 0 < (n:ℝ)+(b:ℝ) by positivity)]
    ring
  rw [he]
  linarith

private def allowedMultiplier (n k : ℕ) : Bool :=
  (List.range (n-(k+1))).all fun i => decide (¬ (k+1+i) ∣ n*k)

private def certifiedSmallCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => allowedMultiplier n k = true)).card

private lemma certifiedSmallCount_le (n : ℕ) (hn : 0 < n) : certifiedSmallCount n ≤ a n := by
  let S := (Finset.Icc 1 n).filter (fun k => allowedMultiplier n k = true)
  let T := fun n => (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image fun p : ℕ × ℕ => p.1*p.2
  have hs : S.image (n * ·) ⊆ T n \ T (n-1) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    have hh := Finset.mem_filter.mp hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Icc.mp hh.1
    have good := (List.all_eq_true.mp hh.2)
    rw [Finset.mem_sdiff]
    constructor
    · exact Finset.mem_image.mpr ⟨(n,k),Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn,le_rfl⟩,hh.1⟩,rfl⟩
    · intro hz
      obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hx0,hxn⟩ := Finset.mem_Icc.mp hx
      have hyn := (Finset.mem_Icc.mp hy).2
      change x*y = n*k at he
      have hxn' : x < n := by omega
      have hxk : k < x := by
        by_contra! h
        have hh := Nat.mul_le_mul h hyn
        have ht := Nat.mul_lt_mul_of_pos_left (show n-1<n by omega) hk0
        rw [mul_comm k n,← he] at ht
        exact (not_lt_of_ge hh) ht
      have hmem : x-(k+1) ∈ List.range (n-(k+1)) := List.mem_range.mpr (by omega)
      have ex : k+1+(x-(k+1))=x := by omega
      have fail := of_decide_eq_true (good _ hmem)
      rw [ex] at fail
      exact fail ⟨y,he.symm⟩
  have h := Finset.card_le_card hs
  have inj : Set.InjOn (n * ·) (S : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hn h
  rw [Finset.card_image_of_injOn inj,
    Finset.card_sdiff_of_subset (table_mono (Nat.sub_le n 1))] at h
  exact h

private def logNumerator (n e : ℕ) : ℕ :=
  693 * e * (n+2^e) + 2000 * (n-2^e)

private def logDenominator (n e : ℕ) : ℕ := 1000*(n+2^e)

private lemma interval_from_certificate {n lo hi witness e : ℕ} (hlo : 0 < lo)
    (hn : lo ≤ n) (hhi : n ≤ hi) (he : 2^e ≤ lo) (hc : witness ≤ a n)
    (h : hi*logDenominator lo e < witness*logNumerator lo e) :
    (n:ℝ)/log (n:ℝ) < a n := by
  have hD : 0 < (logDenominator lo e:ℝ) := by unfold logDenominator; positivity
  have hloR : 0 < (lo:ℝ) := by exact_mod_cast hlo
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hl := log_num_den lo e hlo he
  change (logNumerator lo e:ℝ)/logDenominator lo e ≤ log (lo:ℝ) at hl
  have hlog := hl.trans ((Real.log_le_log_iff hloR hnR).mpr (by exact_mod_cast hn))
  have hm : (hi:ℝ) < witness*((logNumerator lo e:ℝ)/logDenominator lo e) := by
    rw [← mul_div_assoc,lt_div_iff₀ hD]
    exact_mod_cast h
  have hw : (witness:ℝ) ≤ a n := by exact_mod_cast hc
  have hw0 : 0 ≤ (witness:ℝ) := by positivity
  have hnHi : (n:ℝ) ≤ hi := by exact_mod_cast hhi
  have hnMul := (hnHi.trans_lt hm).trans_le (mul_le_mul_of_nonneg_left hlog hw0)
  have hpositive : 0 < log (n:ℝ) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos hw0 h
    linarith
  exact (div_lt_iff₀ hpositive).mpr (hnMul.trans_le (mul_le_mul_of_nonneg_right hw hpositive.le))

private lemma small_value {n e : ℕ} (hn : 0 < n) (he : 2^e ≤ n)
    (h : n*logDenominator n e < certifiedSmallCount n * logNumerator n e) :
    (n:ℝ)/log (n:ℝ) < a n :=
  interval_from_certificate hn le_rfl le_rfl he (certifiedSmallCount_le n hn) h

/-- For p below 74², test just the possible small divisors up to 73. -/
private def fastPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 72).all fun i =>
    decide (p < (i+2)*(i+2) ∨ ¬ (i+2) ∣ p)

private lemma fastPrime_correct {p : ℕ} (hp : p ≤ 5392) : fastPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt,fastPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨h₂,h⟩
    refine ⟨h₂,fun m hm hlo => ?_⟩
    have h73 : p.sqrt < 74 := Nat.sqrt_lt.mpr (by omega)
    have hd := of_decide_eq_true (h (m-2) (List.mem_range.mpr (by omega)))
    rw [show m-2+2=m by omega] at hd
    exact hd.resolve_left (not_lt_of_ge (Nat.le_sqrt.mp hlo))
  · rintro ⟨h₂,h⟩
    refine ⟨h₂,fun i _ => decide_eq_true ?_⟩
    exact or_iff_not_imp_left.mpr (fun he => h _ (by omega) (Nat.le_sqrt.mpr (by omega)))

private def primeGap (lo hi : ℕ) : ℕ :=
  ((Finset.Ioc lo hi).filter fun p => fastPrime p = true).card

private lemma primeGap_spec {lo hi : ℕ} (hhi : hi ≤ 5392) :
    primeGap lo hi = ((Finset.Ioc lo hi).filter Nat.Prime).card := by
  unfold primeGap
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_Ioc]
  exact and_congr_right fun hp => fastPrime_correct (hp.2.trans hhi)

private lemma primeCount_eq_add_of_le {lo hi : ℕ} (h : lo ≤ hi) (hhi : hi ≤ 5392) :
    hi.primeCounting = lo.primeCounting + primeGap lo hi := by
  have hs : lo.primesLE ⊆ hi.primesLE := by
    intro x hx
    obtain ⟨hxl, hp⟩ := Nat.mem_primesLE.mp hx
    exact Nat.mem_primesLE.mpr ⟨hxl.trans h,hp⟩
  have hs' : hi.primesLE \ lo.primesLE = (Finset.Ioc lo hi).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Ioc]
    by_cases hp : x.Prime <;> simp [hp] <;> omega
  have hc := Finset.card_sdiff_of_subset hs
  rw [hs',Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hc
  have hmono := Nat.monotone_primeCounting h
  rw [primeGap_spec hhi]
  omega

private lemma block_from_prefix {lo hi n lower upper r e : ℕ}
    (hlo : 0 < lo) (hnlo : lo ≤ n) (hnhi : n ≤ hi) (hhi : lo ≤ 5392)
    (hroot : hi < (r+1)*(r+1)) (hrlo : r ≤ lo) (he : 2^e ≤ lo)
    (hc : lo.primeCounting = lower) (hsqrt : r.primesLE.card = upper)
    (hr : hi*logDenominator lo e < (lower-upper)*logNumerator lo e) :
    (n:ℝ)/log (n:ℝ) < a n := by
  have hs : hi.sqrt ≤ r := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hroot)
  have heq := primeCount_eq_add_of_le hrlo hhi
  rw [hc,← Nat.primesLE_card_eq_primeCounting,hsqrt] at heq
  have hg : primeGap r lo = lower-upper := by omega
  have hb : lower-upper ≤ a n := by
    rw [← hg, primeGap_spec hhi]
    apply (Finset.card_le_card ?_).trans (large_prime_bound n (by omega))
    intro p hp
    simp only [Finset.mem_filter,Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨((Nat.sqrt_le_sqrt hnhi).trans hs).trans_lt hp.1.1,hp.1.2.trans hnlo⟩,hp.2⟩
  exact interval_from_certificate hlo hnlo hnhi he hb hr

set_option maxRecDepth 4096 in
private lemma small_3 : ∀ i : Fin 1,
    (3+i.val)*logDenominator (3+i.val) 1 <
      certifiedSmallCount (3+i.val)*logNumerator (3+i.val) 1 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_4 : ∀ i : Fin 4,
    (4+i.val)*logDenominator (4+i.val) 2 <
      certifiedSmallCount (4+i.val)*logNumerator (4+i.val) 2 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_8 : ∀ i : Fin 4,
    (8+i.val)*logDenominator (8+i.val) 3 <
      certifiedSmallCount (8+i.val)*logNumerator (8+i.val) 3 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_12 : ∀ i : Fin 4,
    (12+i.val)*logDenominator (12+i.val) 3 <
      certifiedSmallCount (12+i.val)*logNumerator (12+i.val) 3 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_16 : ∀ i : Fin 4,
    (16+i.val)*logDenominator (16+i.val) 4 <
      certifiedSmallCount (16+i.val)*logNumerator (16+i.val) 4 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_20 : ∀ i : Fin 4,
    (20+i.val)*logDenominator (20+i.val) 4 <
      certifiedSmallCount (20+i.val)*logNumerator (20+i.val) 4 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_24 : ∀ i : Fin 4,
    (24+i.val)*logDenominator (24+i.val) 4 <
      certifiedSmallCount (24+i.val)*logNumerator (24+i.val) 4 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_28 : ∀ i : Fin 4,
    (28+i.val)*logDenominator (28+i.val) 4 <
      certifiedSmallCount (28+i.val)*logNumerator (28+i.val) 4 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_32 : ∀ i : Fin 4,
    (32+i.val)*logDenominator (32+i.val) 5 <
      certifiedSmallCount (32+i.val)*logNumerator (32+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_36 : ∀ i : Fin 4,
    (36+i.val)*logDenominator (36+i.val) 5 <
      certifiedSmallCount (36+i.val)*logNumerator (36+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_40 : ∀ i : Fin 4,
    (40+i.val)*logDenominator (40+i.val) 5 <
      certifiedSmallCount (40+i.val)*logNumerator (40+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_44 : ∀ i : Fin 4,
    (44+i.val)*logDenominator (44+i.val) 5 <
      certifiedSmallCount (44+i.val)*logNumerator (44+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_48 : ∀ i : Fin 4,
    (48+i.val)*logDenominator (48+i.val) 5 <
      certifiedSmallCount (48+i.val)*logNumerator (48+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_52 : ∀ i : Fin 4,
    (52+i.val)*logDenominator (52+i.val) 5 <
      certifiedSmallCount (52+i.val)*logNumerator (52+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_56 : ∀ i : Fin 4,
    (56+i.val)*logDenominator (56+i.val) 5 <
      certifiedSmallCount (56+i.val)*logNumerator (56+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_60 : ∀ i : Fin 4,
    (60+i.val)*logDenominator (60+i.val) 5 <
      certifiedSmallCount (60+i.val)*logNumerator (60+i.val) 5 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_64 : ∀ i : Fin 4,
    (64+i.val)*logDenominator (64+i.val) 6 <
      certifiedSmallCount (64+i.val)*logNumerator (64+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_68 : ∀ i : Fin 4,
    (68+i.val)*logDenominator (68+i.val) 6 <
      certifiedSmallCount (68+i.val)*logNumerator (68+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_72 : ∀ i : Fin 4,
    (72+i.val)*logDenominator (72+i.val) 6 <
      certifiedSmallCount (72+i.val)*logNumerator (72+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_76 : ∀ i : Fin 4,
    (76+i.val)*logDenominator (76+i.val) 6 <
      certifiedSmallCount (76+i.val)*logNumerator (76+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_80 : ∀ i : Fin 3,
    (80+i.val)*logDenominator (80+i.val) 6 <
      certifiedSmallCount (80+i.val)*logNumerator (80+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_83 : primeGap 0 83 = 23 := by decide +kernel

private lemma pi_83 : Nat.primeCounting 83 = 23 := by
  rw [primeCount_eq_add_of_le (by decide : 0 ≤ 83) (by decide), Nat.primeCounting_zero, gap_83]
private lemma block_83 (n : ℕ) (h₁ : 83 ≤ n) (h₂ : n ≤ 83) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 9) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_83
    (by decide +kernel : (Nat.primesLE 9).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_84 : primeGap 83 84 = 0 := by decide +kernel

private lemma pi_84 : Nat.primeCounting 84 = 23 := by
  rw [primeCount_eq_add_of_le (by decide : 83 ≤ 84) (by decide), pi_83, gap_84]
private lemma block_84 (n : ℕ) (h₁ : 84 ≤ n) (h₂ : n ≤ 84) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 9) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_84
    (by decide +kernel : (Nat.primesLE 9).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_85 : ∀ i : Fin 4,
    (85+i.val)*logDenominator (85+i.val) 6 <
      certifiedSmallCount (85+i.val)*logNumerator (85+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_89 : primeGap 84 89 = 1 := by decide +kernel

private lemma pi_89 : Nat.primeCounting 89 = 24 := by
  rw [primeCount_eq_add_of_le (by decide : 84 ≤ 89) (by decide), pi_84, gap_89]
private lemma block_89 (n : ℕ) (h₁ : 89 ≤ n) (h₂ : n ≤ 89) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 9) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_89
    (by decide +kernel : (Nat.primesLE 9).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_90 : ∀ i : Fin 4,
    (90+i.val)*logDenominator (90+i.val) 6 <
      certifiedSmallCount (90+i.val)*logNumerator (90+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_94 : ∀ i : Fin 4,
    (94+i.val)*logDenominator (94+i.val) 6 <
      certifiedSmallCount (94+i.val)*logNumerator (94+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_98 : ∀ i : Fin 3,
    (98+i.val)*logDenominator (98+i.val) 6 <
      certifiedSmallCount (98+i.val)*logNumerator (98+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_101 : primeGap 89 101 = 2 := by decide +kernel

private lemma pi_101 : Nat.primeCounting 101 = 26 := by
  rw [primeCount_eq_add_of_le (by decide : 89 ≤ 101) (by decide), pi_89, gap_101]
private lemma block_101 (n : ℕ) (h₁ : 101 ≤ n) (h₂ : n ≤ 101) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 10) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_101
    (by decide +kernel : (Nat.primesLE 10).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_102 : ∀ i : Fin 1,
    (102+i.val)*logDenominator (102+i.val) 6 <
      certifiedSmallCount (102+i.val)*logNumerator (102+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_103 : primeGap 101 103 = 1 := by decide +kernel

private lemma pi_103 : Nat.primeCounting 103 = 27 := by
  rw [primeCount_eq_add_of_le (by decide : 101 ≤ 103) (by decide), pi_101, gap_103]
private lemma block_103 (n : ℕ) (h₁ : 103 ≤ n) (h₂ : n ≤ 106) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 10) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_103
    (by decide +kernel : (Nat.primesLE 10).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_107 : primeGap 103 107 = 1 := by decide +kernel

private lemma pi_107 : Nat.primeCounting 107 = 28 := by
  rw [primeCount_eq_add_of_le (by decide : 103 ≤ 107) (by decide), pi_103, gap_107]
private lemma block_107 (n : ℕ) (h₁ : 107 ≤ n) (h₂ : n ≤ 111) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 10) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_107
    (by decide +kernel : (Nat.primesLE 10).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_112 : primeGap 107 112 = 1 := by decide +kernel

private lemma pi_112 : Nat.primeCounting 112 = 29 := by
  rw [primeCount_eq_add_of_le (by decide : 107 ≤ 112) (by decide), pi_107, gap_112]
private lemma block_112 (n : ℕ) (h₁ : 112 ≤ n) (h₂ : n ≤ 117) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 10) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_112
    (by decide +kernel : (Nat.primesLE 10).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_118 : primeGap 112 118 = 1 := by decide +kernel

private lemma pi_118 : Nat.primeCounting 118 = 30 := by
  rw [primeCount_eq_add_of_le (by decide : 112 ≤ 118) (by decide), pi_112, gap_118]
private lemma block_118 (n : ℕ) (h₁ : 118 ≤ n) (h₂ : n ≤ 120) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 10) (e := 6) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_118
    (by decide +kernel : (Nat.primesLE 10).card = 4) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_121 : ∀ i : Fin 4,
    (121+i.val)*logDenominator (121+i.val) 6 <
      certifiedSmallCount (121+i.val)*logNumerator (121+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_125 : ∀ i : Fin 3,
    (125+i.val)*logDenominator (125+i.val) 6 <
      certifiedSmallCount (125+i.val)*logNumerator (125+i.val) 6 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_128 : ∀ i : Fin 3,
    (128+i.val)*logDenominator (128+i.val) 7 <
      certifiedSmallCount (128+i.val)*logNumerator (128+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_131 : primeGap 118 131 = 2 := by decide +kernel

private lemma pi_131 : Nat.primeCounting 131 = 32 := by
  rw [primeCount_eq_add_of_le (by decide : 118 ≤ 131) (by decide), pi_118, gap_131]
private lemma block_131 (n : ℕ) (h₁ : 131 ≤ n) (h₂ : n ≤ 131) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 11) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_131
    (by decide +kernel : (Nat.primesLE 11).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_132 : ∀ i : Fin 4,
    (132+i.val)*logDenominator (132+i.val) 7 <
      certifiedSmallCount (132+i.val)*logNumerator (132+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma small_136 : ∀ i : Fin 1,
    (136+i.val)*logDenominator (136+i.val) 7 <
      certifiedSmallCount (136+i.val)*logNumerator (136+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_137 : primeGap 131 137 = 1 := by decide +kernel

private lemma pi_137 : Nat.primeCounting 137 = 33 := by
  rw [primeCount_eq_add_of_le (by decide : 131 ≤ 137) (by decide), pi_131, gap_137]
private lemma block_137 (n : ℕ) (h₁ : 137 ≤ n) (h₂ : n ≤ 137) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 11) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_137
    (by decide +kernel : (Nat.primesLE 11).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_138 : ∀ i : Fin 1,
    (138+i.val)*logDenominator (138+i.val) 7 <
      certifiedSmallCount (138+i.val)*logNumerator (138+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_139 : primeGap 137 139 = 1 := by decide +kernel

private lemma pi_139 : Nat.primeCounting 139 = 34 := by
  rw [primeCount_eq_add_of_le (by decide : 137 ≤ 139) (by decide), pi_137, gap_139]
private lemma block_139 (n : ℕ) (h₁ : 139 ≤ n) (h₂ : n ≤ 143) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 11) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_139
    (by decide +kernel : (Nat.primesLE 11).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_144 : primeGap 139 144 = 0 := by decide +kernel

private lemma pi_144 : Nat.primeCounting 144 = 34 := by
  rw [primeCount_eq_add_of_le (by decide : 139 ≤ 144) (by decide), pi_139, gap_144]
private lemma block_144 (n : ℕ) (h₁ : 144 ≤ n) (h₂ : n ≤ 144) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 12) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_144
    (by decide +kernel : (Nat.primesLE 12).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_145 : ∀ i : Fin 4,
    (145+i.val)*logDenominator (145+i.val) 7 <
      certifiedSmallCount (145+i.val)*logNumerator (145+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_149 : primeGap 144 149 = 1 := by decide +kernel

private lemma pi_149 : Nat.primeCounting 149 = 35 := by
  rw [primeCount_eq_add_of_le (by decide : 144 ≤ 149) (by decide), pi_144, gap_149]
private lemma block_149 (n : ℕ) (h₁ : 149 ≤ n) (h₂ : n ≤ 150) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 12) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_149
    (by decide +kernel : (Nat.primesLE 12).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_151 : primeGap 149 151 = 1 := by decide +kernel

private lemma pi_151 : Nat.primeCounting 151 = 36 := by
  rw [primeCount_eq_add_of_le (by decide : 149 ≤ 151) (by decide), pi_149, gap_151]
private lemma block_151 (n : ℕ) (h₁ : 151 ≤ n) (h₂ : n ≤ 155) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 12) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_151
    (by decide +kernel : (Nat.primesLE 12).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_156 : primeGap 151 156 = 0 := by decide +kernel

private lemma pi_156 : Nat.primeCounting 156 = 36 := by
  rw [primeCount_eq_add_of_le (by decide : 151 ≤ 156) (by decide), pi_151, gap_156]
private lemma block_156 (n : ℕ) (h₁ : 156 ≤ n) (h₂ : n ≤ 156) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 12) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_156
    (by decide +kernel : (Nat.primesLE 12).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_157 : primeGap 156 157 = 1 := by decide +kernel

private lemma pi_157 : Nat.primeCounting 157 = 37 := by
  rw [primeCount_eq_add_of_le (by decide : 156 ≤ 157) (by decide), pi_156, gap_157]
private lemma block_157 (n : ℕ) (h₁ : 157 ≤ n) (h₂ : n ≤ 161) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 12) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_157
    (by decide +kernel : (Nat.primesLE 12).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_162 : primeGap 157 162 = 0 := by decide +kernel

private lemma pi_162 : Nat.primeCounting 162 = 37 := by
  rw [primeCount_eq_add_of_le (by decide : 157 ≤ 162) (by decide), pi_157, gap_162]
private lemma block_162 (n : ℕ) (h₁ : 162 ≤ n) (h₂ : n ≤ 162) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 12) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_162
    (by decide +kernel : (Nat.primesLE 12).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_163 : primeGap 162 163 = 1 := by decide +kernel

private lemma pi_163 : Nat.primeCounting 163 = 38 := by
  rw [primeCount_eq_add_of_le (by decide : 162 ≤ 163) (by decide), pi_162, gap_163]
private lemma block_163 (n : ℕ) (h₁ : 163 ≤ n) (h₂ : n ≤ 168) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 12) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_163
    (by decide +kernel : (Nat.primesLE 12).card = 5) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_169 : primeGap 163 169 = 1 := by decide +kernel

private lemma pi_169 : Nat.primeCounting 169 = 39 := by
  rw [primeCount_eq_add_of_le (by decide : 163 ≤ 169) (by decide), pi_163, gap_169]
private lemma block_169 (n : ℕ) (h₁ : 169 ≤ n) (h₂ : n ≤ 169) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 13) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_169
    (by decide +kernel : (Nat.primesLE 13).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_170 : ∀ i : Fin 3,
    (170+i.val)*logDenominator (170+i.val) 7 <
      certifiedSmallCount (170+i.val)*logNumerator (170+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_173 : primeGap 169 173 = 1 := by decide +kernel

private lemma pi_173 : Nat.primeCounting 173 = 40 := by
  rw [primeCount_eq_add_of_le (by decide : 169 ≤ 173) (by decide), pi_169, gap_173]
private lemma block_173 (n : ℕ) (h₁ : 173 ≤ n) (h₂ : n ≤ 175) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 13) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_173
    (by decide +kernel : (Nat.primesLE 13).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_176 : ∀ i : Fin 3,
    (176+i.val)*logDenominator (176+i.val) 7 <
      certifiedSmallCount (176+i.val)*logNumerator (176+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_179 : primeGap 173 179 = 1 := by decide +kernel

private lemma pi_179 : Nat.primeCounting 179 = 41 := by
  rw [primeCount_eq_add_of_le (by decide : 173 ≤ 179) (by decide), pi_173, gap_179]
private lemma block_179 (n : ℕ) (h₁ : 179 ≤ n) (h₂ : n ≤ 181) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 13) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_179
    (by decide +kernel : (Nat.primesLE 13).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_182 : primeGap 179 182 = 1 := by decide +kernel

private lemma pi_182 : Nat.primeCounting 182 = 42 := by
  rw [primeCount_eq_add_of_le (by decide : 179 ≤ 182) (by decide), pi_179, gap_182]
private lemma block_182 (n : ℕ) (h₁ : 182 ≤ n) (h₂ : n ≤ 187) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 13) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_182
    (by decide +kernel : (Nat.primesLE 13).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_188 : primeGap 182 188 = 0 := by decide +kernel

private lemma pi_188 : Nat.primeCounting 188 = 42 := by
  rw [primeCount_eq_add_of_le (by decide : 182 ≤ 188) (by decide), pi_182, gap_188]
private lemma block_188 (n : ℕ) (h₁ : 188 ≤ n) (h₂ : n ≤ 188) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 13) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_188
    (by decide +kernel : (Nat.primesLE 13).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_189 : ∀ i : Fin 2,
    (189+i.val)*logDenominator (189+i.val) 7 <
      certifiedSmallCount (189+i.val)*logNumerator (189+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_191 : primeGap 188 191 = 1 := by decide +kernel

private lemma pi_191 : Nat.primeCounting 191 = 43 := by
  rw [primeCount_eq_add_of_le (by decide : 188 ≤ 191) (by decide), pi_188, gap_191]
private lemma block_191 (n : ℕ) (h₁ : 191 ≤ n) (h₂ : n ≤ 194) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 13) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_191
    (by decide +kernel : (Nat.primesLE 13).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_195 : primeGap 191 195 = 1 := by decide +kernel

private lemma pi_195 : Nat.primeCounting 195 = 44 := by
  rw [primeCount_eq_add_of_le (by decide : 191 ≤ 195) (by decide), pi_191, gap_195]
private lemma block_195 (n : ℕ) (h₁ : 195 ≤ n) (h₂ : n ≤ 200) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 14) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_195
    (by decide +kernel : (Nat.primesLE 14).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_201 : primeGap 195 201 = 2 := by decide +kernel

private lemma pi_201 : Nat.primeCounting 201 = 46 := by
  rw [primeCount_eq_add_of_le (by decide : 195 ≤ 201) (by decide), pi_195, gap_201]
private lemma block_201 (n : ℕ) (h₁ : 201 ≤ n) (h₂ : n ≤ 211) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 14) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_201
    (by decide +kernel : (Nat.primesLE 14).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_212 : primeGap 201 212 = 1 := by decide +kernel

private lemma pi_212 : Nat.primeCounting 212 = 47 := by
  rw [primeCount_eq_add_of_le (by decide : 201 ≤ 212) (by decide), pi_201, gap_212]
private lemma block_212 (n : ℕ) (h₁ : 212 ≤ n) (h₂ : n ≤ 219) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 14) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_212
    (by decide +kernel : (Nat.primesLE 14).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_220 : primeGap 212 220 = 0 := by decide +kernel

private lemma pi_220 : Nat.primeCounting 220 = 47 := by
  rw [primeCount_eq_add_of_le (by decide : 212 ≤ 220) (by decide), pi_212, gap_220]
private lemma block_220 (n : ℕ) (h₁ : 220 ≤ n) (h₂ : n ≤ 220) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 14) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_220
    (by decide +kernel : (Nat.primesLE 14).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma small_221 : ∀ i : Fin 2,
    (221+i.val)*logDenominator (221+i.val) 7 <
      certifiedSmallCount (221+i.val)*logNumerator (221+i.val) 7 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma gap_223 : primeGap 220 223 = 1 := by decide +kernel

private lemma pi_223 : Nat.primeCounting 223 = 48 := by
  rw [primeCount_eq_add_of_le (by decide : 220 ≤ 223) (by decide), pi_220, gap_223]
private lemma block_223 (n : ℕ) (h₁ : 223 ≤ n) (h₂ : n ≤ 226) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 15) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_223
    (by decide +kernel : (Nat.primesLE 15).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_227 : primeGap 223 227 = 1 := by decide +kernel

private lemma pi_227 : Nat.primeCounting 227 = 49 := by
  rw [primeCount_eq_add_of_le (by decide : 223 ≤ 227) (by decide), pi_223, gap_227]
private lemma block_227 (n : ℕ) (h₁ : 227 ≤ n) (h₂ : n ≤ 232) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 15) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_227
    (by decide +kernel : (Nat.primesLE 15).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_233 : primeGap 227 233 = 2 := by decide +kernel

private lemma pi_233 : Nat.primeCounting 233 = 51 := by
  rw [primeCount_eq_add_of_le (by decide : 227 ≤ 233) (by decide), pi_227, gap_233]
private lemma block_233 (n : ℕ) (h₁ : 233 ≤ n) (h₂ : n ≤ 244) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 15) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_233
    (by decide +kernel : (Nat.primesLE 15).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_245 : primeGap 233 245 = 2 := by decide +kernel

private lemma pi_245 : Nat.primeCounting 245 = 53 := by
  rw [primeCount_eq_add_of_le (by decide : 233 ≤ 245) (by decide), pi_233, gap_245]
private lemma block_245 (n : ℕ) (h₁ : 245 ≤ n) (h₂ : n ≤ 257) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 16) (e := 7) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_245
    (by decide +kernel : (Nat.primesLE 16).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_258 : primeGap 245 258 = 2 := by decide +kernel

private lemma pi_258 : Nat.primeCounting 258 = 55 := by
  rw [primeCount_eq_add_of_le (by decide : 245 ≤ 258) (by decide), pi_245, gap_258]
private lemma block_258 (n : ℕ) (h₁ : 258 ≤ n) (h₂ : n ≤ 272) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 16) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_258
    (by decide +kernel : (Nat.primesLE 16).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_273 : primeGap 258 273 = 3 := by decide +kernel

private lemma pi_273 : Nat.primeCounting 273 = 58 := by
  rw [primeCount_eq_add_of_le (by decide : 258 ≤ 273) (by decide), pi_258, gap_273]
private lemma block_273 (n : ℕ) (h₁ : 273 ≤ n) (h₂ : n ≤ 288) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 16) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_273
    (by decide +kernel : (Nat.primesLE 16).card = 6) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_289 : primeGap 273 289 = 3 := by decide +kernel

private lemma pi_289 : Nat.primeCounting 289 = 61 := by
  rw [primeCount_eq_add_of_le (by decide : 273 ≤ 289) (by decide), pi_273, gap_289]
private lemma block_289 (n : ℕ) (h₁ : 289 ≤ n) (h₂ : n ≤ 305) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 17) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_289
    (by decide +kernel : (Nat.primesLE 17).card = 7) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_306 : primeGap 289 306 = 1 := by decide +kernel

private lemma pi_306 : Nat.primeCounting 306 = 62 := by
  rw [primeCount_eq_add_of_le (by decide : 289 ≤ 306) (by decide), pi_289, gap_306]
private lemma block_306 (n : ℕ) (h₁ : 306 ≤ n) (h₂ : n ≤ 314) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 17) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_306
    (by decide +kernel : (Nat.primesLE 17).card = 7) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_315 : primeGap 306 315 = 3 := by decide +kernel

private lemma pi_315 : Nat.primeCounting 315 = 65 := by
  rw [primeCount_eq_add_of_le (by decide : 306 ≤ 315) (by decide), pi_306, gap_315]
private lemma block_315 (n : ℕ) (h₁ : 315 ≤ n) (h₂ : n ≤ 333) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 18) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_315
    (by decide +kernel : (Nat.primesLE 18).card = 7) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_334 : primeGap 315 334 = 2 := by decide +kernel

private lemma pi_334 : Nat.primeCounting 334 = 67 := by
  rw [primeCount_eq_add_of_le (by decide : 315 ≤ 334) (by decide), pi_315, gap_334]
private lemma block_334 (n : ℕ) (h₁ : 334 ≤ n) (h₂ : n ≤ 348) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 18) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_334
    (by decide +kernel : (Nat.primesLE 18).card = 7) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_349 : primeGap 334 349 = 3 := by decide +kernel

private lemma pi_349 : Nat.primeCounting 349 = 70 := by
  rw [primeCount_eq_add_of_le (by decide : 334 ≤ 349) (by decide), pi_334, gap_349]
private lemma block_349 (n : ℕ) (h₁ : 349 ≤ n) (h₂ : n ≤ 362) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 19) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_349
    (by decide +kernel : (Nat.primesLE 19).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_363 : primeGap 349 363 = 2 := by decide +kernel

private lemma pi_363 : Nat.primeCounting 363 = 72 := by
  rw [primeCount_eq_add_of_le (by decide : 349 ≤ 363) (by decide), pi_349, gap_363]
private lemma block_363 (n : ℕ) (h₁ : 363 ≤ n) (h₂ : n ≤ 376) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 19) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_363
    (by decide +kernel : (Nat.primesLE 19).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_377 : primeGap 363 377 = 2 := by decide +kernel

private lemma pi_377 : Nat.primeCounting 377 = 74 := by
  rw [primeCount_eq_add_of_le (by decide : 363 ≤ 377) (by decide), pi_363, gap_377]
private lemma block_377 (n : ℕ) (h₁ : 377 ≤ n) (h₂ : n ≤ 391) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 19) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_377
    (by decide +kernel : (Nat.primesLE 19).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_392 : primeGap 377 392 = 3 := by decide +kernel

private lemma pi_392 : Nat.primeCounting 392 = 77 := by
  rw [primeCount_eq_add_of_le (by decide : 377 ≤ 392) (by decide), pi_377, gap_392]
private lemma block_392 (n : ℕ) (h₁ : 392 ≤ n) (h₂ : n ≤ 411) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 20) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_392
    (by decide +kernel : (Nat.primesLE 20).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_412 : primeGap 392 412 = 3 := by decide +kernel

private lemma pi_412 : Nat.primeCounting 412 = 80 := by
  rw [primeCount_eq_add_of_le (by decide : 392 ≤ 412) (by decide), pi_392, gap_412]
private lemma block_412 (n : ℕ) (h₁ : 412 ≤ n) (h₂ : n ≤ 432) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 20) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_412
    (by decide +kernel : (Nat.primesLE 20).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_433 : primeGap 412 433 = 4 := by decide +kernel

private lemma pi_433 : Nat.primeCounting 433 = 84 := by
  rw [primeCount_eq_add_of_le (by decide : 412 ≤ 433) (by decide), pi_412, gap_433]
private lemma block_433 (n : ℕ) (h₁ : 433 ≤ n) (h₂ : n ≤ 460) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 21) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_433
    (by decide +kernel : (Nat.primesLE 21).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_461 : primeGap 433 461 = 5 := by decide +kernel

private lemma pi_461 : Nat.primeCounting 461 = 89 := by
  rw [primeCount_eq_add_of_le (by decide : 433 ≤ 461) (by decide), pi_433, gap_461]
private lemma block_461 (n : ℕ) (h₁ : 461 ≤ n) (h₂ : n ≤ 495) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 22) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_461
    (by decide +kernel : (Nat.primesLE 22).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_496 : primeGap 461 496 = 5 := by decide +kernel

private lemma pi_496 : Nat.primeCounting 496 = 94 := by
  rw [primeCount_eq_add_of_le (by decide : 461 ≤ 496) (by decide), pi_461, gap_496]
private lemma block_496 (n : ℕ) (h₁ : 496 ≤ n) (h₂ : n ≤ 528) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 22) (e := 8) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_496
    (by decide +kernel : (Nat.primesLE 22).card = 8) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_529 : primeGap 496 529 = 5 := by decide +kernel

private lemma pi_529 : Nat.primeCounting 529 = 99 := by
  rw [primeCount_eq_add_of_le (by decide : 496 ≤ 529) (by decide), pi_496, gap_529]
private lemma block_529 (n : ℕ) (h₁ : 529 ≤ n) (h₂ : n ≤ 564) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 23) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_529
    (by decide +kernel : (Nat.primesLE 23).card = 9) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_565 : primeGap 529 565 = 4 := by decide +kernel

private lemma pi_565 : Nat.primeCounting 565 = 103 := by
  rw [primeCount_eq_add_of_le (by decide : 529 ≤ 565) (by decide), pi_529, gap_565]
private lemma block_565 (n : ℕ) (h₁ : 565 ≤ n) (h₂ : n ≤ 595) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 24) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_565
    (by decide +kernel : (Nat.primesLE 24).card = 9) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_596 : primeGap 565 596 = 5 := by decide +kernel

private lemma pi_596 : Nat.primeCounting 596 = 108 := by
  rw [primeCount_eq_add_of_le (by decide : 565 ≤ 596) (by decide), pi_565, gap_596]
private lemma block_596 (n : ℕ) (h₁ : 596 ≤ n) (h₂ : n ≤ 632) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 25) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_596
    (by decide +kernel : (Nat.primesLE 25).card = 9) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_633 : primeGap 596 633 = 7 := by decide +kernel

private lemma pi_633 : Nat.primeCounting 633 = 115 := by
  rw [primeCount_eq_add_of_le (by decide : 596 ≤ 633) (by decide), pi_596, gap_633]
private lemma block_633 (n : ℕ) (h₁ : 633 ≤ n) (h₂ : n ≤ 683) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 26) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_633
    (by decide +kernel : (Nat.primesLE 26).card = 9) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_684 : primeGap 633 684 = 9 := by decide +kernel

private lemma pi_684 : Nat.primeCounting 684 = 124 := by
  rw [primeCount_eq_add_of_le (by decide : 633 ≤ 684) (by decide), pi_633, gap_684]
private lemma block_684 (n : ℕ) (h₁ : 684 ≤ n) (h₂ : n ≤ 750) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 27) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_684
    (by decide +kernel : (Nat.primesLE 27).card = 9) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_751 : primeGap 684 751 = 9 := by decide +kernel

private lemma pi_751 : Nat.primeCounting 751 = 133 := by
  rw [primeCount_eq_add_of_le (by decide : 684 ≤ 751) (by decide), pi_684, gap_751]
private lemma block_751 (n : ℕ) (h₁ : 751 ≤ n) (h₂ : n ≤ 820) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 28) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_751
    (by decide +kernel : (Nat.primesLE 28).card = 9) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_821 : primeGap 751 821 = 9 := by decide +kernel

private lemma pi_821 : Nat.primeCounting 821 = 142 := by
  rw [primeCount_eq_add_of_le (by decide : 751 ≤ 821) (by decide), pi_751, gap_821]
private lemma block_821 (n : ℕ) (h₁ : 821 ≤ n) (h₂ : n ≤ 884) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 29) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_821
    (by decide +kernel : (Nat.primesLE 29).card = 10) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_885 : primeGap 821 885 = 11 := by decide +kernel

private lemma pi_885 : Nat.primeCounting 885 = 153 := by
  rw [primeCount_eq_add_of_le (by decide : 821 ≤ 885) (by decide), pi_821, gap_885]
private lemma block_885 (n : ℕ) (h₁ : 885 ≤ n) (h₂ : n ≤ 961) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 31) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_885
    (by decide +kernel : (Nat.primesLE 31).card = 11) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_962 : primeGap 885 962 = 9 := by decide +kernel

private lemma pi_962 : Nat.primeCounting 962 = 162 := by
  rw [primeCount_eq_add_of_le (by decide : 885 ≤ 962) (by decide), pi_885, gap_962]
private lemma block_962 (n : ℕ) (h₁ : 962 ≤ n) (h₂ : n ≤ 1033) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 32) (e := 9) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_962
    (by decide +kernel : (Nat.primesLE 32).card = 11) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1034 : primeGap 962 1034 = 12 := by decide +kernel

private lemma pi_1034 : Nat.primeCounting 1034 = 174 := by
  rw [primeCount_eq_add_of_le (by decide : 962 ≤ 1034) (by decide), pi_962, gap_1034]
private lemma block_1034 (n : ℕ) (h₁ : 1034 ≤ n) (h₂ : n ≤ 1131) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 33) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1034
    (by decide +kernel : (Nat.primesLE 33).card = 11) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1132 : primeGap 1034 1132 = 15 := by decide +kernel

private lemma pi_1132 : Nat.primeCounting 1132 = 189 := by
  rw [primeCount_eq_add_of_le (by decide : 1034 ≤ 1132) (by decide), pi_1034, gap_1132]
private lemma block_1132 (n : ℕ) (h₁ : 1132 ≤ n) (h₂ : n ≤ 1251) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 35) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1132
    (by decide +kernel : (Nat.primesLE 35).card = 11) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1252 : primeGap 1132 1252 = 15 := by decide +kernel

private lemma pi_1252 : Nat.primeCounting 1252 = 204 := by
  rw [primeCount_eq_add_of_le (by decide : 1132 ≤ 1252) (by decide), pi_1132, gap_1252]
private lemma block_1252 (n : ℕ) (h₁ : 1252 ≤ n) (h₂ : n ≤ 1369) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 37) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1252
    (by decide +kernel : (Nat.primesLE 37).card = 12) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1370 : primeGap 1252 1370 = 15 := by decide +kernel

private lemma pi_1370 : Nat.primeCounting 1370 = 219 := by
  rw [primeCount_eq_add_of_le (by decide : 1252 ≤ 1370) (by decide), pi_1252, gap_1370]
private lemma block_1370 (n : ℕ) (h₁ : 1370 ≤ n) (h₂ : n ≤ 1494) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 38) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1370
    (by decide +kernel : (Nat.primesLE 38).card = 12) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1495 : primeGap 1370 1495 = 19 := by decide +kernel

private lemma pi_1495 : Nat.primeCounting 1495 = 238 := by
  rw [primeCount_eq_add_of_le (by decide : 1370 ≤ 1495) (by decide), pi_1370, gap_1495]
private lemma block_1495 (n : ℕ) (h₁ : 1495 ≤ n) (h₂ : n ≤ 1650) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 40) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1495
    (by decide +kernel : (Nat.primesLE 40).card = 12) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1651 : primeGap 1495 1651 = 21 := by decide +kernel

private lemma pi_1651 : Nat.primeCounting 1651 = 259 := by
  rw [primeCount_eq_add_of_le (by decide : 1495 ≤ 1651) (by decide), pi_1495, gap_1651]
private lemma block_1651 (n : ℕ) (h₁ : 1651 ≤ n) (h₂ : n ≤ 1820) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 42) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1651
    (by decide +kernel : (Nat.primesLE 42).card = 13) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1821 : primeGap 1651 1821 = 21 := by decide +kernel

private lemma pi_1821 : Nat.primeCounting 1821 = 280 := by
  rw [primeCount_eq_add_of_le (by decide : 1651 ≤ 1821) (by decide), pi_1651, gap_1821]
private lemma block_1821 (n : ℕ) (h₁ : 1821 ≤ n) (h₂ : n ≤ 1992) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 44) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1821
    (by decide +kernel : (Nat.primesLE 44).card = 14) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_1993 : primeGap 1821 1993 = 21 := by decide +kernel

private lemma pi_1993 : Nat.primeCounting 1993 = 301 := by
  rw [primeCount_eq_add_of_le (by decide : 1821 ≤ 1993) (by decide), pi_1821, gap_1993]
private lemma block_1993 (n : ℕ) (h₁ : 1993 ≤ n) (h₂ : n ≤ 2173) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 46) (e := 10) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_1993
    (by decide +kernel : (Nat.primesLE 46).card = 14) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_2174 : primeGap 1993 2174 = 25 := by decide +kernel

private lemma pi_2174 : Nat.primeCounting 2174 = 326 := by
  rw [primeCount_eq_add_of_le (by decide : 1993 ≤ 2174) (by decide), pi_1993, gap_2174]
private lemma block_2174 (n : ℕ) (h₁ : 2174 ≤ n) (h₂ : n ≤ 2389) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 48) (e := 11) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_2174
    (by decide +kernel : (Nat.primesLE 48).card = 15) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_2390 : primeGap 2174 2390 = 29 := by decide +kernel

private lemma pi_2390 : Nat.primeCounting 2390 = 355 := by
  rw [primeCount_eq_add_of_le (by decide : 2174 ≤ 2390) (by decide), pi_2174, gap_2390]
private lemma block_2390 (n : ℕ) (h₁ : 2390 ≤ n) (h₂ : n ≤ 2644) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 51) (e := 11) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_2390
    (by decide +kernel : (Nat.primesLE 51).card = 15) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_2645 : primeGap 2390 2645 = 27 := by decide +kernel

private lemma pi_2645 : Nat.primeCounting 2645 = 382 := by
  rw [primeCount_eq_add_of_le (by decide : 2390 ≤ 2645) (by decide), pi_2390, gap_2645]
private lemma block_2645 (n : ℕ) (h₁ : 2645 ≤ n) (h₂ : n ≤ 2883) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 53) (e := 11) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_2645
    (by decide +kernel : (Nat.primesLE 53).card = 16) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_2884 : primeGap 2645 2884 = 35 := by decide +kernel

private lemma pi_2884 : Nat.primeCounting 2884 = 417 := by
  rw [primeCount_eq_add_of_le (by decide : 2645 ≤ 2884) (by decide), pi_2645, gap_2884]
private lemma block_2884 (n : ℕ) (h₁ : 2884 ≤ n) (h₂ : n ≤ 3192) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 56) (e := 11) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_2884
    (by decide +kernel : (Nat.primesLE 56).card = 16) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_3193 : primeGap 2884 3193 = 35 := by decide +kernel

private lemma pi_3193 : Nat.primeCounting 3193 = 452 := by
  rw [primeCount_eq_add_of_le (by decide : 2884 ≤ 3193) (by decide), pi_2884, gap_3193]
private lemma block_3193 (n : ℕ) (h₁ : 3193 ≤ n) (h₂ : n ≤ 3506) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 59) (e := 11) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_3193
    (by decide +kernel : (Nat.primesLE 59).card = 17) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_3507 : primeGap 3193 3507 = 37 := by decide +kernel

private lemma pi_3507 : Nat.primeCounting 3507 = 489 := by
  rw [primeCount_eq_add_of_le (by decide : 3193 ≤ 3507) (by decide), pi_3193, gap_3507]
private lemma block_3507 (n : ℕ) (h₁ : 3507 ≤ n) (h₂ : n ≤ 3837) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 61) (e := 11) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_3507
    (by decide +kernel : (Nat.primesLE 61).card = 18) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_3838 : primeGap 3507 3838 = 43 := by decide +kernel

private lemma pi_3838 : Nat.primeCounting 3838 = 532 := by
  rw [primeCount_eq_add_of_le (by decide : 3507 ≤ 3838) (by decide), pi_3507, gap_3838]
private lemma block_3838 (n : ℕ) (h₁ : 3838 ≤ n) (h₂ : n ≤ 4230) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 65) (e := 11) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_3838
    (by decide +kernel : (Nat.primesLE 65).card = 18) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_4231 : primeGap 3838 4231 = 48 := by decide +kernel

private lemma pi_4231 : Nat.primeCounting 4231 = 580 := by
  rw [primeCount_eq_add_of_le (by decide : 3838 ≤ 4231) (by decide), pi_3838, gap_4231]
private lemma block_4231 (n : ℕ) (h₁ : 4231 ≤ n) (h₂ : n ≤ 4683) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 68) (e := 12) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_4231
    (by decide +kernel : (Nat.primesLE 68).card = 19) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_4684 : primeGap 4231 4684 = 53 := by decide +kernel

private lemma pi_4684 : Nat.primeCounting 4684 = 633 := by
  rw [primeCount_eq_add_of_le (by decide : 4231 ≤ 4684) (by decide), pi_4231, gap_4684]
private lemma block_4684 (n : ℕ) (h₁ : 4684 ≤ n) (h₂ : n ≤ 5179) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 71) (e := 12) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_4684
    (by decide +kernel : (Nat.primesLE 71).card = 20) (by decide +kernel)

set_option maxRecDepth 4096 in
private lemma gap_5180 : primeGap 4684 5180 = 57 := by decide +kernel

private lemma pi_5180 : Nat.primeCounting 5180 = 690 := by
  rw [primeCount_eq_add_of_le (by decide : 4684 ≤ 5180) (by decide), pi_4684, gap_5180]
private lemma block_5180 (n : ℕ) (h₁ : 5180 ≤ n) (h₂ : n ≤ 5392) :
    (n : ℝ) / Real.log (n : ℝ) < a n :=
  block_from_prefix (r := 73) (e := 12) (by decide) h₁ h₂ (by decide)
    (by decide) (by decide) (by decide) pi_5180
    (by decide +kernel : (Nat.primesLE 73).card = 21) (by decide +kernel)

theorem finite_verified (n : ℕ) (hn : 2<n) (hu : n<5393) :
    (n:ℝ)/Real.log (n:ℝ) < a n := by
  by_cases h_178 : n ≤ 178
  · by_cases h_97 : n ≤ 97
    · by_cases h_51 : n ≤ 51
      · by_cases h_23 : n ≤ 23
        · by_cases h_11 : n ≤ 11
          · by_cases h_3 : n ≤ 3
            · have h := small_3 ⟨n-3,by omega⟩
              rw [show 3+(n-3)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_7 : n ≤ 7
              · have h := small_4 ⟨n-4,by omega⟩
                rw [show 4+(n-4)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_8 ⟨n-8,by omega⟩
                rw [show 8+(n-8)=n by omega] at h
                exact small_value (by omega) (by omega) h
          · by_cases h_15 : n ≤ 15
            · have h := small_12 ⟨n-12,by omega⟩
              rw [show 12+(n-12)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_19 : n ≤ 19
              · have h := small_16 ⟨n-16,by omega⟩
                rw [show 16+(n-16)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_20 ⟨n-20,by omega⟩
                rw [show 20+(n-20)=n by omega] at h
                exact small_value (by omega) (by omega) h
        · by_cases h_35 : n ≤ 35
          · by_cases h_27 : n ≤ 27
            · have h := small_24 ⟨n-24,by omega⟩
              rw [show 24+(n-24)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_31 : n ≤ 31
              · have h := small_28 ⟨n-28,by omega⟩
                rw [show 28+(n-28)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_32 ⟨n-32,by omega⟩
                rw [show 32+(n-32)=n by omega] at h
                exact small_value (by omega) (by omega) h
          · by_cases h_43 : n ≤ 43
            · by_cases h_39 : n ≤ 39
              · have h := small_36 ⟨n-36,by omega⟩
                rw [show 36+(n-36)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_40 ⟨n-40,by omega⟩
                rw [show 40+(n-40)=n by omega] at h
                exact small_value (by omega) (by omega) h
            · by_cases h_47 : n ≤ 47
              · have h := small_44 ⟨n-44,by omega⟩
                rw [show 44+(n-44)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_48 ⟨n-48,by omega⟩
                rw [show 48+(n-48)=n by omega] at h
                exact small_value (by omega) (by omega) h
      · by_cases h_79 : n ≤ 79
        · by_cases h_63 : n ≤ 63
          · by_cases h_55 : n ≤ 55
            · have h := small_52 ⟨n-52,by omega⟩
              rw [show 52+(n-52)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_59 : n ≤ 59
              · have h := small_56 ⟨n-56,by omega⟩
                rw [show 56+(n-56)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_60 ⟨n-60,by omega⟩
                rw [show 60+(n-60)=n by omega] at h
                exact small_value (by omega) (by omega) h
          · by_cases h_71 : n ≤ 71
            · by_cases h_67 : n ≤ 67
              · have h := small_64 ⟨n-64,by omega⟩
                rw [show 64+(n-64)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_68 ⟨n-68,by omega⟩
                rw [show 68+(n-68)=n by omega] at h
                exact small_value (by omega) (by omega) h
            · by_cases h_75 : n ≤ 75
              · have h := small_72 ⟨n-72,by omega⟩
                rw [show 72+(n-72)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_76 ⟨n-76,by omega⟩
                rw [show 76+(n-76)=n by omega] at h
                exact small_value (by omega) (by omega) h
        · by_cases h_84 : n ≤ 84
          · by_cases h_82 : n ≤ 82
            · have h := small_80 ⟨n-80,by omega⟩
              rw [show 80+(n-80)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_83 : n ≤ 83
              · exact block_83 n (by omega) (by omega)
              · exact block_84 n (by omega) (by omega)
          · by_cases h_89 : n ≤ 89
            · by_cases h_88 : n ≤ 88
              · have h := small_85 ⟨n-85,by omega⟩
                rw [show 85+(n-85)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · exact block_89 n (by omega) (by omega)
            · by_cases h_93 : n ≤ 93
              · have h := small_90 ⟨n-90,by omega⟩
                rw [show 90+(n-90)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_94 ⟨n-94,by omega⟩
                rw [show 94+(n-94)=n by omega] at h
                exact small_value (by omega) (by omega) h
    · by_cases h_137 : n ≤ 137
      · by_cases h_120 : n ≤ 120
        · by_cases h_102 : n ≤ 102
          · by_cases h_100 : n ≤ 100
            · have h := small_98 ⟨n-98,by omega⟩
              rw [show 98+(n-98)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_101 : n ≤ 101
              · exact block_101 n (by omega) (by omega)
              · have h := small_102 ⟨n-102,by omega⟩
                rw [show 102+(n-102)=n by omega] at h
                exact small_value (by omega) (by omega) h
          · by_cases h_111 : n ≤ 111
            · by_cases h_106 : n ≤ 106
              · exact block_103 n (by omega) (by omega)
              · exact block_107 n (by omega) (by omega)
            · by_cases h_117 : n ≤ 117
              · exact block_112 n (by omega) (by omega)
              · exact block_118 n (by omega) (by omega)
        · by_cases h_130 : n ≤ 130
          · by_cases h_124 : n ≤ 124
            · have h := small_121 ⟨n-121,by omega⟩
              rw [show 121+(n-121)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_127 : n ≤ 127
              · have h := small_125 ⟨n-125,by omega⟩
                rw [show 125+(n-125)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · have h := small_128 ⟨n-128,by omega⟩
                rw [show 128+(n-128)=n by omega] at h
                exact small_value (by omega) (by omega) h
          · by_cases h_135 : n ≤ 135
            · by_cases h_131 : n ≤ 131
              · exact block_131 n (by omega) (by omega)
              · have h := small_132 ⟨n-132,by omega⟩
                rw [show 132+(n-132)=n by omega] at h
                exact small_value (by omega) (by omega) h
            · by_cases h_136 : n ≤ 136
              · have h := small_136 ⟨n-136,by omega⟩
                rw [show 136+(n-136)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · exact block_137 n (by omega) (by omega)
      · by_cases h_156 : n ≤ 156
        · by_cases h_144 : n ≤ 144
          · by_cases h_138 : n ≤ 138
            · have h := small_138 ⟨n-138,by omega⟩
              rw [show 138+(n-138)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_143 : n ≤ 143
              · exact block_139 n (by omega) (by omega)
              · exact block_144 n (by omega) (by omega)
          · by_cases h_150 : n ≤ 150
            · by_cases h_148 : n ≤ 148
              · have h := small_145 ⟨n-145,by omega⟩
                rw [show 145+(n-145)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · exact block_149 n (by omega) (by omega)
            · by_cases h_155 : n ≤ 155
              · exact block_151 n (by omega) (by omega)
              · exact block_156 n (by omega) (by omega)
        · by_cases h_168 : n ≤ 168
          · by_cases h_161 : n ≤ 161
            · exact block_157 n (by omega) (by omega)
            · by_cases h_162 : n ≤ 162
              · exact block_162 n (by omega) (by omega)
              · exact block_163 n (by omega) (by omega)
          · by_cases h_172 : n ≤ 172
            · by_cases h_169 : n ≤ 169
              · exact block_169 n (by omega) (by omega)
              · have h := small_170 ⟨n-170,by omega⟩
                rw [show 170+(n-170)=n by omega] at h
                exact small_value (by omega) (by omega) h
            · by_cases h_175 : n ≤ 175
              · exact block_173 n (by omega) (by omega)
              · have h := small_176 ⟨n-176,by omega⟩
                rw [show 176+(n-176)=n by omega] at h
                exact small_value (by omega) (by omega) h
  · by_cases h_495 : n ≤ 495
    · by_cases h_244 : n ≤ 244
      · by_cases h_200 : n ≤ 200
        · by_cases h_188 : n ≤ 188
          · by_cases h_181 : n ≤ 181
            · exact block_179 n (by omega) (by omega)
            · by_cases h_187 : n ≤ 187
              · exact block_182 n (by omega) (by omega)
              · exact block_188 n (by omega) (by omega)
          · by_cases h_190 : n ≤ 190
            · have h := small_189 ⟨n-189,by omega⟩
              rw [show 189+(n-189)=n by omega] at h
              exact small_value (by omega) (by omega) h
            · by_cases h_194 : n ≤ 194
              · exact block_191 n (by omega) (by omega)
              · exact block_195 n (by omega) (by omega)
        · by_cases h_220 : n ≤ 220
          · by_cases h_211 : n ≤ 211
            · exact block_201 n (by omega) (by omega)
            · by_cases h_219 : n ≤ 219
              · exact block_212 n (by omega) (by omega)
              · exact block_220 n (by omega) (by omega)
          · by_cases h_226 : n ≤ 226
            · by_cases h_222 : n ≤ 222
              · have h := small_221 ⟨n-221,by omega⟩
                rw [show 221+(n-221)=n by omega] at h
                exact small_value (by omega) (by omega) h
              · exact block_223 n (by omega) (by omega)
            · by_cases h_232 : n ≤ 232
              · exact block_227 n (by omega) (by omega)
              · exact block_233 n (by omega) (by omega)
      · by_cases h_348 : n ≤ 348
        · by_cases h_288 : n ≤ 288
          · by_cases h_257 : n ≤ 257
            · exact block_245 n (by omega) (by omega)
            · by_cases h_272 : n ≤ 272
              · exact block_258 n (by omega) (by omega)
              · exact block_273 n (by omega) (by omega)
          · by_cases h_314 : n ≤ 314
            · by_cases h_305 : n ≤ 305
              · exact block_289 n (by omega) (by omega)
              · exact block_306 n (by omega) (by omega)
            · by_cases h_333 : n ≤ 333
              · exact block_315 n (by omega) (by omega)
              · exact block_334 n (by omega) (by omega)
        · by_cases h_391 : n ≤ 391
          · by_cases h_362 : n ≤ 362
            · exact block_349 n (by omega) (by omega)
            · by_cases h_376 : n ≤ 376
              · exact block_363 n (by omega) (by omega)
              · exact block_377 n (by omega) (by omega)
          · by_cases h_432 : n ≤ 432
            · by_cases h_411 : n ≤ 411
              · exact block_392 n (by omega) (by omega)
              · exact block_412 n (by omega) (by omega)
            · by_cases h_460 : n ≤ 460
              · exact block_433 n (by omega) (by omega)
              · exact block_461 n (by omega) (by omega)
    · by_cases h_1494 : n ≤ 1494
      · by_cases h_820 : n ≤ 820
        · by_cases h_595 : n ≤ 595
          · by_cases h_528 : n ≤ 528
            · exact block_496 n (by omega) (by omega)
            · by_cases h_564 : n ≤ 564
              · exact block_529 n (by omega) (by omega)
              · exact block_565 n (by omega) (by omega)
          · by_cases h_683 : n ≤ 683
            · by_cases h_632 : n ≤ 632
              · exact block_596 n (by omega) (by omega)
              · exact block_633 n (by omega) (by omega)
            · by_cases h_750 : n ≤ 750
              · exact block_684 n (by omega) (by omega)
              · exact block_751 n (by omega) (by omega)
        · by_cases h_1033 : n ≤ 1033
          · by_cases h_884 : n ≤ 884
            · exact block_821 n (by omega) (by omega)
            · by_cases h_961 : n ≤ 961
              · exact block_885 n (by omega) (by omega)
              · exact block_962 n (by omega) (by omega)
          · by_cases h_1251 : n ≤ 1251
            · by_cases h_1131 : n ≤ 1131
              · exact block_1034 n (by omega) (by omega)
              · exact block_1132 n (by omega) (by omega)
            · by_cases h_1369 : n ≤ 1369
              · exact block_1252 n (by omega) (by omega)
              · exact block_1370 n (by omega) (by omega)
      · by_cases h_2883 : n ≤ 2883
        · by_cases h_1992 : n ≤ 1992
          · by_cases h_1650 : n ≤ 1650
            · exact block_1495 n (by omega) (by omega)
            · by_cases h_1820 : n ≤ 1820
              · exact block_1651 n (by omega) (by omega)
              · exact block_1821 n (by omega) (by omega)
          · by_cases h_2389 : n ≤ 2389
            · by_cases h_2173 : n ≤ 2173
              · exact block_1993 n (by omega) (by omega)
              · exact block_2174 n (by omega) (by omega)
            · by_cases h_2644 : n ≤ 2644
              · exact block_2390 n (by omega) (by omega)
              · exact block_2645 n (by omega) (by omega)
        · by_cases h_3837 : n ≤ 3837
          · by_cases h_3192 : n ≤ 3192
            · exact block_2884 n (by omega) (by omega)
            · by_cases h_3506 : n ≤ 3506
              · exact block_3193 n (by omega) (by omega)
              · exact block_3507 n (by omega) (by omega)
          · by_cases h_4683 : n ≤ 4683
            · by_cases h_4230 : n ≤ 4230
              · exact block_3838 n (by omega) (by omega)
              · exact block_4231 n (by omega) (by omega)
            · by_cases h_5179 : n ≤ 5179
              · exact block_4684 n (by omega) (by omega)
              · exact block_5180 n (by omega) (by omega)

end OMA.A062854Finite

theorem OMA.solution : OMA.R_oeis_a062854_R1.H1 := OMA.A062854Finite.finite_verified
