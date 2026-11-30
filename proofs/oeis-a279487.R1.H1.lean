import OMAReductions.R_oeis_a279487_R1
import Mathlib

/-!
# The zero coefficient at index 64,674,419

Source: https://oeis.org/A279487 (Václav Kůtešovec's computation).

The coefficient is computed modulo five pairwise coprime primes. A base-32768 word
stores one residue per digit. The highest bit of each digit prevents inter-digit
borrowing during the polynomial update. The unsigned representation bound makes
the five residues sufficient to determine the signed coefficient.
-/


namespace A279487Coefficient

open Polynomial

def signedCount (S : Finset ℕ) (n : ℕ) : ℤ :=
  ∑ s ∈ S.powerset.filter (fun s => ∑ i ∈ s, i^4 = n), (-1 : ℤ)^s.card

noncomputable def signedProduct (S : Finset ℕ) : ℤ[X] :=
  ∏ i ∈ S, (1 - X^(i^4))

theorem coefficient_eq (S : Finset ℕ) (n : ℕ) :
    (signedProduct S).coeff n = signedCount S n := by
  unfold signedProduct signedCount
  rw [Finset.prod_sub (fun _ => (1 : ℤ[X])) (fun i : ℕ => X^(i^4))]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  rw [finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [show (-1 : ℤ[X]) ^ s.card * X ^ (∑ i ∈ s, i^4) =
      monomial (∑ i ∈ s, i^4) ((-1 : ℤ)^s.card) by
    rw [← C_mul_X_pow_eq_monomial, map_pow, map_neg, map_one]]
  rw [coeff_monomial]

/-- At a fixed coefficient, factors with fourth power larger than the index are irrelevant. -/
theorem cutoff (n r : ℕ) (hr : r ≤ n) (hpower : n < (r+1)^4) :
    signedCount (Finset.Icc 1 n) n = signedCount (Finset.Icc 1 r) n := by
  unfold signedCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨hs,hn⟩
    refine ⟨?_, hn⟩
    intro i hi
    refine ⟨(hs hi).1, ?_⟩
    by_contra! hh
    have hp : (r+1)^4 ≤ i^4 := Nat.pow_le_pow_left (by omega) _
    have hle : i^4 ≤ ∑ j ∈ s, j^4 := Finset.single_le_sum (fun j _ => Nat.zero_le (j^4)) hi
    omega
  · rintro ⟨hs,hn⟩
    exact ⟨fun i hi => ⟨(hs hi).1, (hs hi).2.trans hr⟩, hn⟩


end A279487Coefficient


namespace A279487Width

private def q : ℚ := 8 / 9

private def d (i : ℕ) : ℕ := i^4 / 1000000

set_option maxRecDepth 5000 in
private lemma numeric_bound :
    (∏ i ∈ Finset.Icc 1 89, (q ^ d i + 1)) < (2 : ℚ)^64 * q^64 := by
  decide +kernel

/-- A weighted bound on the unsigned representation count gives a width of sixty-four bits
for every coefficient through the target. -/
theorem count_lt_word (n : ℕ) (hn : n ≤ 64674419) :
    ((Finset.Icc 1 89).powerset.filter (fun S => ∑ i ∈ S, i^4 = n)).card < 2^64 := by
  let T := (Finset.Icc 1 89).powerset.filter (fun S => ∑ i ∈ S, i^4 = n)
  have hq : 0 < q := by norm_num [q]
  have hq' : q ≤ 1 := by norm_num [q]
  have hweight : ∀ S ∈ T, (∑ i ∈ S, d i) ≤ 64 := by
    intro S hS
    have hs := (Finset.mem_filter.mp hS).2
    have hmul : 1000000 * (∑ i ∈ S, d i) ≤ ∑ i ∈ S, i^4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [d, Nat.mul_comm] using Nat.div_mul_le_self (i^4) 1000000
    omega
  have htotal : (T.card : ℚ) * q^64 < (2 : ℚ)^64 * q^64 := by
    calc
      (T.card : ℚ) * q^64 = ∑ _S ∈ T, q^64 := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ T, q^(∑ i ∈ S, d i) :=
        Finset.sum_le_sum fun S hS => pow_le_pow_of_le_one hq.le hq' (hweight S hS)
      _ ≤ ∑ S ∈ (Finset.Icc 1 89).powerset, q^(∑ i ∈ S, d i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ => by positivity)
      _ = ∏ i ∈ Finset.Icc 1 89, (q^d i+1) := by
        rw [Finset.prod_add]
        simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
      _ < (2 : ℚ)^64 * q^64 := numeric_bound
  exact_mod_cast (lt_of_mul_lt_mul_right htotal (by positivity : 0 ≤ q ^ 64))

end A279487Width

namespace A279487Bench
open Polynomial

noncomputable def parity (m : ℕ) : ℕ[X] × ℕ[X] :=
  (List.range m).foldl (fun s j =>
    (s.1 + X^((j+1)^4)*s.2, s.2 + X^((j+1)^4)*s.1)) (1,0)

private lemma parity_succ (m : ℕ) :
    parity (m+1) =
      ((parity m).1 + X^((m+1)^4)*(parity m).2, (parity m).2 + X^((m+1)^4)*(parity m).1) := by
  simp [parity, List.range_succ, List.foldl_append]

noncomputable def difference (m : ℕ) : ℤ[X] :=
  (parity m).1.map (Nat.castRingHom ℤ) - (parity m).2.map (Nat.castRingHom ℤ)

/-- The even/odd streams give exactly the signed product. -/
theorem difference_eq (m : ℕ) :
    difference m = ∏ j ∈ Finset.Icc 1 m, (1 - X^(j^4)) := by
  induction m with
  | zero => simp [difference, parity]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    rw [← ih]
    simp only [difference, parity_succ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X]
    ring

private lemma total_eq (m : ℕ) :
    (parity m).1 + (parity m).2 = ∏ j ∈ Finset.Icc 1 m, (X^(j^4) + 1) := by
  induction m with
  | zero => simp [parity]
  | succ m ih =>
    rw [parity_succ, Finset.prod_Icc_succ_top (by omega), ← ih]
    ring

theorem total_coeff (m n : ℕ) :
    (parity m).1.coeff n + (parity m).2.coeff n =
    ((Finset.Icc 1 m).powerset.filter (fun S => ∑ i ∈ S, i^4 = n)).card := by
  rw [← coeff_add, total_eq, Finset.prod_add (fun j : ℕ => (X : ℕ[X])^(j^4)) (fun _ => 1)]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum, finsetSum_coeff]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  simp [coeff_X_pow, eq_comm]


end A279487Bench

namespace A279487CRT

theorem signed_of_residues (a : ℤ) (ha : a.natAbs < 2^64)
    (h1 : a % 16381 = 0) (h2 : a % 16369 = 0)
    (h3 : a % 16363 = 0) (h4 : a % 16361 = 0) (h5 : a % 16349 = 0) :
    a = 0 := by
  have hdiv (p : ℕ) (hp : a % (p:ℤ) = 0) : p ∣ a.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero hp)
  have d12 : (16381*16369 : ℕ) ∣ a.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel : Nat.Coprime 16381 16369)
      (hdiv 16381 h1) (hdiv 16369 h2)
  have d123 : (16381*16369*16363 : ℕ) ∣ a.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel : Nat.Coprime (16381*16369) 16363)
      d12 (hdiv 16363 h3)
  have d1234 : (16381*16369*16363*16361 : ℕ) ∣ a.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel : Nat.Coprime (16381*16369*16363) 16361)
      d123 (hdiv 16361 h4)
  have d : (16381*16369*16363*16361*16349 : ℕ) ∣ a.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel : Nat.Coprime (16381*16369*16363*16361) 16349)
      d1234 (hdiv 16349 h5)
  by_contra hn
  have hp : 0 < a.natAbs := Int.natAbs_pos.mpr hn
  have hl := Nat.le_of_dvd hp d
  have hc : (2^64 : ℕ) ≤ 16381*16369*16363*16361*16349 := by decide +kernel
  exact (not_lt_of_ge (hc.trans hl)) ha

end A279487CRT


namespace A279487LaneArithmetic

def digit (base j value : ℕ) : ℕ := value / base^j % base

@[simp] theorem digit_zero (base value : ℕ) : digit base 0 value = value % base := by
  simp [digit]

theorem digit_succ (base j value : ℕ) :
    digit base (j+1) value = digit base j (value/base) := by
  rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ']

theorem le_of_digit_le (base : ℕ) (hbase : 1 < base) (a b : ℕ)
    (h : ∀ j, digit base j a ≤ digit base j b) : a ≤ b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha]
    have hq : a/base ≤ b/base := ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero ha) hbase) _
      (fun j => by simpa only [← digit_succ] using h (j+1))
    have hr : a%base ≤ b%base := by simpa only [digit_zero] using h 0
    have ha' := Nat.mod_add_div a base
    have hb' := Nat.mod_add_div b base
    have hmul := Nat.mul_le_mul_left base hq
    omega

private theorem sub_split (base : ℕ) (hbase : 1 < base) (a b : ℕ)
    (h : ∀ k, digit base k b ≤ digit base k a) :
    a-b = (a%base-b%base) + base*(a/base-b/base) := by
  have hr : b%base ≤ a%base := by simpa only [digit_zero] using h 0
  have hq' : ∀ k, digit base k (b/base) ≤ digit base k (a/base) :=
    fun k => by simpa only [← digit_succ] using h (k+1)
  have hq := le_of_digit_le base hbase _ _ hq'
  have hmul := Nat.mul_le_mul_left base hq
  have ha := Nat.mod_add_div a base
  have hb := Nat.mod_add_div b base
  rw [Nat.mul_sub_left_distrib]
  omega

theorem digit_sub (base : ℕ) (hbase : 1 < base) (j a b : ℕ)
    (h : ∀ k, digit base k b ≤ digit base k a) :
    digit base j (a-b) = digit base j a - digit base j b := by
  induction j generalizing a b with
  | zero =>
    have hp : 0 < base := by omega
    have hd := Nat.mod_lt a hp
    have hrem : a%base - b%base < base := by omega
    rw [sub_split base hbase a b h, digit_zero, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hrem]
    simp
  | succ j ih =>
    have hq' : ∀ k, digit base k (b/base) ≤ digit base k (a/base) :=
      fun k => by simpa only [← digit_succ] using h (k+1)
    have hp : 0 < base := by omega
    have hd := Nat.mod_lt a hp
    have hrem : a%base - b%base < base := by omega
    have hquot : (a-b)/base = a/base-b/base := by
      rw [sub_split base hbase a b h, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt hrem, zero_add]
    rw [digit_succ, hquot, ih _ _ hq', digit_succ, digit_succ]

theorem digit_mul_small (base j a c : ℕ) (hbase : 0 < base)
    (h : ∀ k, digit base k a * c < base) :
    digit base j (a*c) = digit base j a * c := by
  have hsplit (x : ℕ) : x*c = x%base*c + base*((x/base)*c) := by
    rw [← mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
  induction j generalizing a with
  | zero =>
    have hr : a%base*c < base := by simpa only [digit_zero] using h 0
    rw [hsplit a, digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, digit_zero]
  | succ j ih =>
    have hr : a%base*c < base := by simpa only [digit_zero] using h 0
    have hquot : (a*c)/base = (a/base)*c := by
      rw [hsplit a, Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt hr, zero_add]
    rw [digit_succ, hquot, digit_succ]
    exact ih _ (fun k => by simpa only [← digit_succ] using h (k+1))
end A279487LaneArithmetic
namespace A279487LaneArithmetic

private theorem pow_pos_nat {b : ℕ} (hb : 0 < b) (k : ℕ) : 0 < b^k := by positivity

theorem digit_lt (b : ℕ) (hb : 0 < b) (j a : ℕ) : digit b j a < b :=
  Nat.mod_lt _ hb

theorem digit_clip (b : ℕ) (hb : 0 < b) (j t a : ℕ) :
    digit b j (a % b^t) = if j < t then digit b j a else 0 := by
  split
  next h =>
    have e : b^t = (b * b^(t-(j+1))) * b^j := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [digit, e, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
    rfl
  next h =>
    have hp := Nat.pow_le_pow_right hb (Nat.le_of_not_gt h)
    rw [digit, Nat.div_eq_of_lt ((Nat.mod_lt _ (pow_pos_nat hb t)).trans_le hp), Nat.zero_mod]

theorem digit_shift (b : ℕ) (hb : 0 < b) (j t a : ℕ) :
    digit b j (a*b^t) = if t ≤ j then digit b (j-t) a else 0 := by
  split
  next h =>
    have e : b^j = b^(j-t)*b^t := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [digit, e, Nat.mul_comm a, Nat.mul_comm (b^(j-t)),
      Nat.mul_div_mul_left _ _ (pow_pos_nat hb t)]
    rfl
  next h =>
    have e : b^t = (b * b^(t-(j+1))) * b^j := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [digit, e, ← mul_assoc, Nat.mul_div_cancel _ (pow_pos_nat hb j)]
    rw [show a * (b * b ^ (t - (j + 1))) = (a * b ^ (t - (j + 1))) * b by ring, Nat.mul_mod_left]

theorem digit_and (w j a b : ℕ) :
    digit (2^w) j (a &&& b) = digit (2^w) j a &&& digit (2^w) j b := by
  simp only [digit, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem digit_or (w j a b : ℕ) :
    digit (2^w) j (a ||| b) = digit (2^w) j a ||| digit (2^w) j b := by
  simp only [digit, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib,
    Nat.or_mod_two_pow]

theorem digit_xor (w j a b : ℕ) :
    digit (2^w) j (a ^^^ b) = digit (2^w) j a ^^^ digit (2^w) j b := by
  simp only [digit, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
    Nat.xor_mod_two_pow]

private def repunit (b t : ℕ) := ∑ i ∈ Finset.range t, b^i

private theorem repunit_succ (b t : ℕ) : repunit b (t+1) = 1 + b*repunit b t := by
  rw [repunit, Finset.sum_range_succ', pow_zero, add_comm, repunit, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']

theorem repunit_times (b : ℕ) (hb : 1 < b) (t : ℕ) :
    b^t-1 = repunit b t * (b-1) := by
  have h : repunit b t * (b-1) + 1 = b^t := by
    induction t with
    | zero => simp [repunit]
    | succ t ih =>
      rw [repunit_succ, add_mul, one_mul, mul_assoc, pow_succ', ← ih, mul_add, mul_one]
      omega
  omega

theorem repunit_quot (b : ℕ) (hb : 1 < b) (t : ℕ) :
    (b^t-1)/(b-1) = repunit b t := by
  rw [repunit_times b hb t, Nat.mul_div_cancel _ (by omega)]

theorem digit_repunit (b : ℕ) (hb : 1 < b) (j t : ℕ) :
    digit b j (repunit b t) = if j<t then 1 else 0 := by
  induction t generalizing j with
  | zero => simp [repunit, digit]
  | succ t ih =>
    rw [repunit_succ]
    cases j with
    | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]; simp
    | succ j =>
      have hp : 0 < b := by omega
      rw [digit_succ, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, zero_add, ih]
      simp

end A279487LaneArithmetic

namespace A279487GuardedBench

def step (bits width gap guards lower exponent a : ℕ) : ℕ :=
  let shifted := (a &&& (((1 : ℕ) <<< (bits-exponent))-1)) <<< exponent
  let guarded := (a ||| guards) - shifted
  let hasGuard := guarded &&& guards
  (guarded &&& lower) - ((guards ^^^ hasGuard) >>> (width-1))*gap

def packed (n width prime m : ℕ) : ℕ :=
  let bits := (n+1)*width
  let mask := ((1 : ℕ) <<< bits)-1
  let unit := ((1 : ℕ) <<< width)-1
  let guard := (1 : ℕ) <<< (width-1)
  let guards := (mask / unit) * guard
  let lower := mask ^^^ guards
  (List.range m).foldl (fun a j => step bits width (guard-prime) guards lower (((j+1)^4)*width) a) 1

def coeff (n width prime m : ℕ) : ℕ :=
  (packed n width prime m >>> (n*width)) % 2^width

end A279487GuardedBench
namespace A279487GuardedBench

open A279487LaneArithmetic


private theorem bit_lane (j x y : ℕ) :
    digit 32768 j (x &&& y) = digit 32768 j x &&& digit 32768 j y :=
  digit_and 15 j x y

private theorem or_lane (j x y : ℕ) :
    digit 32768 j (x ||| y) = digit 32768 j x ||| digit 32768 j y :=
  digit_or 15 j x y

private theorem xor_lane (j x y : ℕ) :
    digit 32768 j (x ^^^ y) = digit 32768 j x ^^^ digit 32768 j y :=
  digit_xor 15 j x y

private theorem and_top (x : ℕ) (hx : x < 32768) :
    x &&& 16384 = if 16384 ≤ x then 16384 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hg : 16384 = 2^14 := rfl
  rw [Nat.testBit_and, hg]
  by_cases hi : i = 14
  · subst i
    rw [Nat.testBit_two_pow_self, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
    change decide (x / 16384 % 2 = 1) = _
    by_cases h : 16384 ≤ x
    · have hq : x/16384 = 1 := by omega
      simp [if_pos h, hq]
      decide
    · have hq : x/16384 = 0 := by omega
      simp [if_neg h, hq]
  · have hh : ¬14 = i := Ne.symm hi
    rw [Nat.testBit_two_pow_of_ne hh, Bool.and_false]
    split <;> simp [Nat.testBit_two_pow_of_ne hh]

private theorem guard_shift (x j : ℕ) (hx : ∀ k, digit 32768 k x = 0 ∨ digit 32768 k x = 16384) :
    digit 32768 j (x >>> 14) = digit 32768 j x / 16384 := by
  rw [Nat.shiftRight_eq_div_pow]
  change digit 32768 j (x/16384) = _
  let v := x / 32768^j
  have hnext : v/32768%32768 = digit 32768 (j+1) x := by
    rw [digit, pow_succ, ← Nat.div_div_eq_div_mul]
  have hlow : v%32768 = digit 32768 j x := rfl
  have hv := Nat.mod_add_div v 32768
  have hv' : v/16384 = digit 32768 j x/16384 + 2*(v/32768) := by
    omega
  unfold digit
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 16384, ← Nat.div_div_eq_div_mul]
  change v/16384%32768 = digit 32768 j x/16384
  rw [hv', Nat.add_mod, Nat.mul_mod, hnext]
  rcases hx (j+1) with h | h <;> rw [h] <;> norm_num
  all_goals
    rcases hx j with h | h <;> simp [h]

private theorem guarded_lane (n prime exponent a guards lower : ℕ)
    (hp : 0 < prime) (hpg : prime ≤ 16384) (he : exponent ≤ n)
    (ha : ∀ j, digit 32768 j a < prime)
    (ha0 : ∀ j, n < j → digit 32768 j a = 0)
    (hg : ∀ j, digit 32768 j guards = if j ≤ n then 16384 else 0)
    (hl : ∀ j, digit 32768 j lower = if j ≤ n then 16384-1 else 0) (j : ℕ) :
    (digit 32768 j (step ((n+1)*15) 15 (16384-prime) guards lower (exponent*15) a) : ℤ) =
    if j ≤ n then ((digit 32768 j a : ℤ) - if exponent ≤ j then (digit 32768 (j-exponent) a : ℤ) else 0) %
      (prime : ℤ) else 0 := by
  let shifted := (a &&& (((1 : ℕ) <<< ((n+1)*15-exponent*15))-1)) <<< (exponent*15)
  let guarded := (a ||| guards) - shifted
  let mask := guarded &&& guards
  let borrow := (guards ^^^ mask) >>> 14
  have hshift (k : ℕ) : digit 32768 k shifted =
      if k ≤ n ∧ exponent ≤ k then digit 32768 (k-exponent) a else 0 := by
    have hsub : (n+1)*15-exponent*15 = (n+1-exponent)*15 := by
      simp [Nat.sub_mul]
    simp only [shifted, hsub, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    rw [show (2:ℕ)^((n+1-exponent)*15) = 32768^(n+1-exponent) by rw [Nat.mul_comm, pow_mul]; rfl,
      show (2:ℕ)^(exponent*15) = 32768^exponent by rw [Nat.mul_comm, pow_mul]; rfl,
      digit_shift 32768 (by decide)]
    split
    next h =>
      rw [digit_clip 32768 (by decide)]
      by_cases hk : k ≤ n
      · rw [if_pos (show k ≤ n ∧ exponent ≤ k from ⟨hk,h⟩), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]
    next h => rw [if_neg (by omega)]
  have hplus (k : ℕ) : digit 32768 k (a ||| guards) = if k ≤ n then digit 32768 k a + 16384 else 0 := by
    rw [or_lane, hg]
    by_cases hk : k ≤ n
    · rw [if_pos hk, if_pos hk]
      exact Nat.or_two_pow_eq_add_of_lt (show digit 32768 k a < 2^14 by exact (ha k).trans_le hpg)
    · rw [if_neg hk, if_neg hk, ha0 k (by omega)]
      rfl
  have hle (k : ℕ) : digit 32768 k shifted ≤ digit 32768 k (a ||| guards) := by
    rw [hplus, hshift]
    by_cases hk : k ≤ n
    · rw [if_pos hk]
      split
      · have h := ha (k-exponent)
        omega
      · omega
    · rw [if_neg hk, if_neg (by omega)]
  have hguarded (k : ℕ) : digit 32768 k guarded = digit 32768 k (a ||| guards) - digit 32768 k shifted :=
    digit_sub 32768 (by decide) k _ _ hle
  have hbool (k : ℕ) : digit 32768 k (guards ^^^ mask) = 0 ∨ digit 32768 k (guards ^^^ mask) = 16384 := by
    rw [xor_lane, hg, bit_lane, hg]
    by_cases hk : k ≤ n
    · rw [if_pos hk, and_top _ (digit_lt 32768 (by decide) k guarded)]
      split <;> simp
    · simp [hk]
  have hborrow (k : ℕ) : digit 32768 k borrow = if k ≤ n ∧ digit 32768 k guarded < 16384 then 1 else 0 := by
    rw [guard_shift _ _ hbool, xor_lane, hg, bit_lane, hg]
    by_cases hk : k ≤ n
    · rw [if_pos hk, and_top _ (digit_lt 32768 (by decide) k guarded)]
      by_cases h : 16384 ≤ digit 32768 k guarded
      · simp [hk, h, not_lt.mpr h]
      · simp [hk, h, Nat.lt_of_not_ge h]
    · simp [hk]
  have hlow (k : ℕ) :
      digit 32768 k (guarded &&& lower) = if k ≤ n then digit 32768 k guarded % 16384 else 0 := by
    rw [bit_lane, hl]
    by_cases hk : k ≤ n
    · rw [if_pos hk, if_pos hk]
      exact Nat.and_two_pow_sub_one_eq_mod _ 14
    · simp [hk]
  have hm (k : ℕ) : digit 32768 k (borrow*(16384-prime)) = digit 32768 k borrow*(16384-prime) :=
    digit_mul_small 32768 k borrow (16384-prime) (by decide) fun s => by
      rw [hborrow]
      split <;> simp
      all_goals omega
  have hs (k : ℕ) : digit 32768 k (borrow*(16384-prime)) ≤ digit 32768 k (guarded &&& lower) := by
    rw [hm, hborrow, hlow]
    by_cases hk : k ≤ n
    · rw [if_pos hk]
      by_cases hy : digit 32768 k guarded < 16384
      · rw [if_pos ⟨hk,hy⟩, Nat.mod_eq_of_lt hy, one_mul, hguarded, hplus, if_pos hk, hshift]
        split
        · have q := ha (k-exponent)
          omega
        · omega
      · simp [hy]
    · simp [hk]
  change (digit 32768 j ((guarded &&& lower) - borrow*(16384-prime)) : ℤ) = _
  rw [digit_sub 32768 (by decide) j _ _ hs, hm, hborrow, hlow]
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]
    by_cases he' : exponent ≤ j
    · have hy := hguarded j
      rw [hplus, if_pos hj, hshift, if_pos ⟨hj,he'⟩] at hy
      rw [if_pos he']
      have ha' := ha j
      have hb' := ha (j-exponent)
      by_cases h : digit 32768 (j-exponent) a ≤ digit 32768 j a
      · have hg' : 16384 ≤ digit 32768 j guarded := by omega
        rw [if_neg (by omega : ¬ (j ≤ n ∧ digit 32768 j guarded < 16384)), zero_mul, Nat.sub_zero]
        have hm' : digit 32768 j guarded % 16384 = digit 32768 j a - digit 32768 (j-exponent) a := by omega
        rw [hm', Nat.cast_sub h, Int.emod_eq_of_lt] <;> omega
      · have hg' : digit 32768 j guarded < 16384 := by omega
        rw [if_pos ⟨hj,hg'⟩, one_mul, Nat.mod_eq_of_lt hg']
        have ha'' : ((digit 32768 j guarded - (16384-prime) : ℕ) : ℤ) =
            ((digit 32768 j a : ℤ) - digit 32768 (j-exponent) a) + prime := by omega
        rw [ha'', ← Int.add_emod_right]
        exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    · have hy := hguarded j
      rw [hplus, if_pos hj, hshift, if_neg (by omega), Nat.sub_zero] at hy
      have ha' := ha j
      have hg' : 16384 ≤ digit 32768 j guarded := by omega
      rw [if_neg he', Int.sub_zero, if_neg (by omega : ¬ (j ≤ n ∧ digit 32768 j guarded < 16384)),
        zero_mul, Nat.sub_zero, Int.emod_eq_of_lt] <;> omega
  · simp [hj]

end A279487GuardedBench
namespace A279487GuardedBench
open A279487LaneArithmetic Polynomial


private theorem digits_masks (n : ℕ) :
    let mask := ((1 : ℕ) <<< ((n+1)*15))-1
    let unit := ((1 : ℕ) <<< 15)-1
    let guards := (mask / unit) * 16384
    (∀ k, digit 32768 k guards = if k ≤ n then 16384 else 0) ∧
    (∀ k, digit 32768 k (mask ^^^ guards) = if k ≤ n then 16384-1 else 0) := by
  let t := A279487LaneArithmetic.repunit 32768 (n+1)
  have he : (1:ℕ) <<< ((n+1)*15) = 32768^(n+1) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.mul_comm, pow_mul]
    rfl
  have ht : ∀ k, digit 32768 k t = if k ≤ n then 1 else 0 := by
    intro k
    simpa [t, Nat.lt_succ_iff] using digit_repunit 32768 (by decide) k (n+1)
  have hm : 32768^(n+1)-1 = t*(32768-1) := repunit_times 32768 (by decide) (n+1)
  dsimp only
  rw [he]
  change (∀ k, digit 32768 k (((32768^(n+1)-1)/(32768-1))*16384) = if k≤n then 16384 else 0) ∧
    (∀ k, digit 32768 k ((32768^(n+1)-1) ^^^ (((32768^(n+1)-1)/(32768-1))*16384)) =
      if k≤n then 16384-1 else 0)
  rw [repunit_quot 32768 (by decide)]
  change (∀ k, digit 32768 k (t*16384) = _) ∧ (∀ k, digit 32768 k ((32768^(n+1)-1) ^^^ (t*16384)) = _)
  have hmul (c : ℕ) (hc : c < 32768) (k : ℕ) :
      digit 32768 k (t*c) = if k≤n then c else 0 := by
    rw [digit_mul_small 32768 k t c (by decide) (fun j => by rw [ht]; split <;> simp [hc]), ht]
    split <;> simp
  refine ⟨hmul 16384 (by decide), fun k => ?_⟩
  rw [xor_lane, hmul 16384 (by decide), hm, hmul (32768-1) (by decide)]
  split <;> decide

private noncomputable def product (m : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.Icc 1 m, (1-X^(j^4))

private theorem product_succ (m : ℕ) :
    product (m+1) = product m * (1-X^((m+1)^4)) := by
  unfold product
  exact Finset.prod_Icc_succ_top (a := 1) (b := m) (by omega) (fun j => 1-(X : ℤ[X])^(j^4))

private theorem residue_spec (n p m : ℕ) (hp1 : 1 < p) (hpg : p ≤ 16384) (hm : m^4 ≤ n) :
    ∀ j, (digit 32768 j (packed n 15 p m) : ℤ) =
      if j ≤ n then (product m).coeff j % (p : ℤ) else 0 := by
  have hp : 0 < p := by omega
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  let mask := ((1 : ℕ) <<< ((n+1)*15))-1
  let guards := (mask / (((1 : ℕ) <<< 15)-1))*16384
  let lower := mask ^^^ guards
  have hmask := digits_masks n
  induction m with
  | zero =>
    intro j
    cases j with
    | zero =>
      have ho : (1:ℤ) % (p:ℤ) = 1 := Int.emod_eq_of_lt (by decide) (by omega)
      -- The callers use odd moduli greater than one.
      simp [packed, product, digit, ho]
    | succ j =>
      have hz : digit 32768 (j+1) 1 = 0 := by
        rw [digit_succ]
        norm_num [digit]
      simp [packed, hz, product, coeff_one]
  | succ m ih =>
    have hsmall : m^4≤n := (Nat.pow_le_pow_left (Nat.le_succ _) 4).trans hm
    specialize ih hsmall
    have ha0 (j : ℕ) (hj : n < j) : digit 32768 j (packed n 15 p m) = 0 := by
      have h := ih j
      rw [if_neg (by omega)] at h
      exact_mod_cast h
    have ha (j : ℕ) : digit 32768 j (packed n 15 p m) < p := by
      have h := ih j
      by_cases hj : j≤n
      · rw [if_pos hj] at h
        exact_mod_cast (h ▸ Int.emod_lt_of_pos ((product m).coeff j) hpz)
      · rw [ha0 j (by omega)]
        exact hp
    intro j
    simp only [packed, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (digit 32768 j (step ((n+1)*15) 15 (16384-p) guards lower (((m+1)^4)*15)
      (packed n 15 p m)) : ℤ) = _
    rw [guarded_lane n p ((m+1)^4) (packed n 15 p m) guards lower hp hpg hm ha ha0 hmask.1 hmask.2]
    by_cases hj : j≤n
    · rw [if_pos hj, if_pos hj, ih, if_pos hj, product_succ, mul_sub, mul_one, coeff_sub,
        coeff_mul_X_pow']
      by_cases hj' : (m+1)^4 ≤ j
      · rw [if_pos hj', if_pos hj', ih, if_pos (by omega)]
        exact (Int.sub_emod _ _ _).symm
      · simp [hj']
    · rw [if_neg hj, if_neg hj]

end A279487GuardedBench

namespace A279487GuardedBench

open Polynomial A279487LaneArithmetic

private theorem extract (n a : ℕ) :
    (a >>> (n*15)) % (2^15) = digit (2^15) n a := by
  rw [Nat.shiftRight_eq_div_pow, digit, ← pow_mul, Nat.mul_comm]

private theorem computed_residue (p : ℕ) (hp : 1 < p) (hpg : p ≤ 16384) :
    (coeff 64674419 15 p 89 : ℤ) =
      (product 89).coeff 64674419 % (p : ℤ) := by
  have h := residue_spec 64674419 p 89 hp hpg (by decide) 64674419
  rw [if_pos (le_refl _)] at h
  calc
    (coeff 64674419 15 p 89 : ℤ) = (digit (2^15) 64674419 (packed 64674419 15 p 89) : ℤ) :=
      congrArg (fun a : ℕ => (a : ℤ)) (extract _ _)
    _ = _ := h

private theorem small_signed_coefficient : ((product 89).coeff 64674419).natAbs < 2^64 := by
  have h := A279487Width.count_lt_word 64674419 (by decide)
  rw [← A279487Bench.total_coeff 89 64674419] at h
  have he : product 89 = A279487Bench.difference 89 :=
    (A279487Bench.difference_eq 89).symm
  rw [he]
  simp only [A279487Bench.difference, coeff_sub, coeff_map]
  change Int.natAbs ((↑((A279487Bench.parity 89).1.coeff 64674419) : ℤ) -
    ↑((A279487Bench.parity 89).2.coeff 64674419)) < 2^64
  omega

theorem solve_from_residues (h1 : coeff 64674419 15 16381 89 = 0)
    (h2 : coeff 64674419 15 16369 89 = 0)
    (h3 : coeff 64674419 15 16363 89 = 0)
    (h4 : coeff 64674419 15 16361 89 = 0)
    (h5 : coeff 64674419 15 16349 89 = 0) : OMA.R_oeis_a279487_R1.H1 := by
  have hmod (p : ℕ) (hp : 1 < p) (hpg : p ≤ 16384)
      (hz : coeff 64674419 15 p 89 = 0) : (product 89).coeff 64674419 % (p : ℤ) = 0 := by
    rw [← computed_residue p hp hpg, hz]
    rfl
  have hzero := A279487CRT.signed_of_residues ((product 89).coeff 64674419)
    small_signed_coefficient
    (hmod 16381 (by decide) (by decide) h1) (hmod 16369 (by decide) (by decide) h2)
    (hmod 16363 (by decide) (by decide) h3) (hmod 16361 (by decide) (by decide) h4)
    (hmod 16349 (by decide) (by decide) h5)
  change OMA.S_oeis_a279487.c 64674419 = 0
  change A279487Coefficient.signedCount (Finset.Icc 1 64674419) 64674419 = 0
  rw [A279487Coefficient.cutoff 64674419 89 (by decide) (by decide),
    ← A279487Coefficient.coefficient_eq]
  exact hzero

end A279487GuardedBench

namespace A279487GuardedBench

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem residue_16381 : coeff 64674419 15 16381 89 = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem residue_16369 : coeff 64674419 15 16369 89 = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem residue_16363 : coeff 64674419 15 16363 89 = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem residue_16361 : coeff 64674419 15 16361 89 = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem residue_16349 : coeff 64674419 15 16349 89 = 0 := by
  decide +kernel

end A279487GuardedBench

theorem OMA.solution : OMA.R_oeis_a279487_R1.H1 :=
  A279487GuardedBench.solve_from_residues A279487GuardedBench.residue_16381
    A279487GuardedBench.residue_16369 A279487GuardedBench.residue_16363
    A279487GuardedBench.residue_16361 A279487GuardedBench.residue_16349
