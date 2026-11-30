import OMAReductions.R_oeis_a016069_R1_H1_R1

namespace Loop5.A016069

def permitted25 (d : Nat) : Bool := d == 2 || d == 5

def lowDigits25 : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => permitted25 (x % 10) && lowDigits25 n (x / 10)

def benchLift25 (old : List Nat) (period : Nat) : List Nat :=
  old.flatMap fun r =>
    let carry := r ^ 2 / (10 * period) % 10
    let linear := r / 5 % 10
    let quadratic := period / 10 % 10
    (List.range 10).filterMap fun j =>
      let d := (carry + linear * j + quadratic * j ^ 2) % 10
      if permitted25 d then some (r + j * period) else none

def benchCanonical25 : Nat → List Nat
  | 0 => [5]
  | n + 1 => benchLift25 (benchCanonical25 n) (10 ^ (n + 1))

def checkHeads (ok : Nat → Bool) : Nat → Nat → Bool
  | 0, head => ok head
  | n + 1, head => checkHeads ok n (10 * head + 2) && checkHeads ok n (10 * head + 5)

end Loop5.A016069

namespace Loop5.A016069

theorem permitted25_iff {d : Nat} : permitted25 d = true ↔ d = 2 ∨ d = 5 := by
  simp [permitted25]

theorem lowDigits25_correct (n value : Nat) :
    lowDigits25 n value = true ↔ ∀ i < n, value / 10 ^ i % 10 = 2 ∨ value / 10 ^ i % 10 = 5 := by
  induction n generalizing value with
  | zero => simp [lowDigits25]
  | succ n ih =>
    rw [lowDigits25, Bool.and_eq_true, permitted25_iff, ih]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using hs i (by omega)
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), ?_⟩
      intro i hi
      simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ'] using hall (i + 1) (by omega)

theorem checkHeads_covers {ok : Nat → Bool} (n start word : Nat)
    (hword : word < 10 ^ n) (allowed : ∀ i < n, word / 10 ^ i % 10 = 2 ∨ word / 10 ^ i % 10 = 5)
    (checked : checkHeads ok n start = true) : ok (start * 10 ^ n + word) = true := by
  induction n generalizing start word with
  | zero =>
    have hz : word = 0 := by omega
    simpa [checkHeads, hz] using checked
  | succ n ih =>
    have pos : 0 < (10 : Nat) ^ n := Nat.pow_pos (by decide)
    have topBound : word / 10 ^ n < 10 := (Nat.div_lt_iff_lt_mul pos).mpr (by
      simpa [Nat.pow_succ, Nat.mul_comm] using hword)
    have top := allowed n (by omega)
    rw [Nat.mod_eq_of_lt topBound] at top
    have branch : checkHeads ok n (10 * start + word / 10 ^ n) = true := by
      have branches : checkHeads ok n (10 * start + 2) = true ∧
          checkHeads ok n (10 * start + 5) = true := by
        simpa only [checkHeads, Bool.and_eq_true] using checked
      rcases top with d | d
      · simpa [d] using branches.1
      · simpa [d] using branches.2
    have lowerDigits (i : Nat) (hi : i < n) :
        (word % 10 ^ n) / 10 ^ i % 10 = 2 ∨ (word % 10 ^ n) / 10 ^ i % 10 = 5 := by
      have divisibility : (10 : Nat) ^ (i + 1) ∣ 10 ^ n := Nat.pow_dvd_pow 10 (by omega)
      have hrem := Nat.mod_mod_of_dvd word divisibility
      rw [Nat.pow_succ] at hrem
      have hshift := congrArg (· / 10 ^ i) hrem
      simp only [Nat.mod_mul_right_div_self] at hshift
      rw [hshift]
      exact allowed i (by omega)
    have step := ih (10 * start + word / 10 ^ n) (word % 10 ^ n) (Nat.mod_lt _ pos) lowerDigits branch
    have rebuild : (10 * start + word / 10 ^ n) * 10 ^ n + word % 10 ^ n =
        start * 10 ^ (n + 1) + word := by
      rw [Nat.mul_comm 10 start, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ',
        Nat.add_assoc, Nat.add_comm (word / 10 ^ n * 10 ^ n), Nat.mod_add_div']
    rwa [rebuild] at step

end Loop5.A016069

namespace Loop5.A016069

private theorem square_reduce_period (k period factor : ℕ)
    (hperiod : factor ∣ period) (hlinear : factor ∣ 2 * (k % period)) :
    k ^ 2 % (factor * period) = (k % period) ^ 2 % (factor * period) := by
  let r := k % period
  let q := k / period
  let correction := 2 * r * q + period * q ^ 2
  have hk : k = r + period * q := (Nat.mod_add_div k period).symm
  have hexpand : k ^ 2 = r ^ 2 + period * correction := by
    calc
      _ = (r + period * q) ^ 2 := congrArg (· ^ 2) hk
      _ = _ := by unfold correction; ring
  have hd : factor ∣ correction :=
    dvd_add (dvd_mul_of_dvd_left hlinear q) (dvd_mul_of_dvd_left hperiod (q ^ 2))
  have hz : (period * correction) % (factor * period) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [mul_comm factor period]
    exact Nat.mul_dvd_mul_left period hd
  change k ^ 2 % (factor * period) = r ^ 2 % (factor * period)
  rw [hexpand, Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]

/-- Roots divisible by five use one tenth of the decimal modulus. -/
theorem square_mod_fifth_root (k n : ℕ) (hk : 5 ∣ k) :
    k ^ 2 % 10 ^ (n + 2) = (k % 10 ^ (n + 1)) ^ 2 % 10 ^ (n + 2) := by
  have hmod : 10 * 10 ^ (n + 1) = 10 ^ (n + 2) := by rw [pow_succ 10 (n + 1), mul_comm]
  have hd : 10 ∣ (10 : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have hr : 5 ∣ k % 10 ^ (n + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ ((show 5 ∣ 10 by decide).trans hd)]
    exact Nat.mod_eq_zero_of_dvd hk
  rw [← hmod]
  exact square_reduce_period k _ 10 hd (Nat.mul_dvd_mul_left 2 hr)

/-- The next quotient digit of a lifted square needs only a small correction to the old quotient. -/
theorem square_lift_quotient (r period factor j : ℕ) (hp : 0 < period) (hf : 0 < factor)
    (hperiod : factor ∣ period) (hlinear : factor ∣ 2 * r) :
    (r + j * period) ^ 2 / (factor * period) =
      r ^ 2 / (factor * period) + (2 * r / factor) * j + (period / factor) * j ^ 2 := by
  let correction := (2 * r / factor) * j + (period / factor) * j ^ 2
  have hlin : factor * (2 * r / factor) = 2 * r := Nat.mul_div_cancel' hlinear
  have hquad : factor * (period / factor) = period := Nat.mul_div_cancel' hperiod
  have hcoef : factor * correction = 2 * r * j + period * j ^ 2 := by
    unfold correction
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, hlin, hquad]
  have heq : (r + j * period) ^ 2 = r ^ 2 + (factor * period) * correction := by
    calc
      _ = r ^ 2 + period * (2 * r * j + period * j ^ 2) := by ring
      _ = _ := by rw [← hcoef]; ring
  rw [heq, Nat.add_mul_div_left _ _ (Nat.mul_pos hf hp)]
  unfold correction
  omega

end Loop5.A016069

namespace Loop5.A016069

private def lift25 (old : List ℕ) (period : ℕ) : List ℕ :=
  old.flatMap fun r =>
    let carry := r ^ 2 / (10 * period)
    let linear := 2 * r / 10
    let quadratic := period / 10
    (List.range 10).filterMap fun j =>
      let d := (carry + linear * j + quadratic * j ^ 2) % 10
      if d == 2 || d == 5 then some (r + j * period) else none

/-- The list at stage `n` describes `n+2` square digits modulo a root period of `10^(n+1)`. -/
def canonical25 : ℕ → List ℕ
  | 0 => [5]
  | n + 1 => lift25 (canonical25 n) (10 ^ (n + 1))

/-- Every square with the chosen low digit alphabet and units digit 5 has a listed
representative modulo one tenth of the square modulus. -/
theorem canonical25_covers (n k : ℕ) (units : k % 10 = 5)
    (allowed : ∀ i < n + 2, k ^ 2 / 10 ^ i % 10 = 2 ∨ k ^ 2 / 10 ^ i % 10 = 5) :
    k % 10 ^ (n + 1) ∈ canonical25 n := by
  induction n with
  | zero => simpa [canonical25] using units
  | succ n ih =>
    let p := 10 ^ (n + 1)
    let r := k % p
    let j := k / p % 10
    have hp : 0 < p := by dsimp [p]; positivity
    have h10 : 10 ∣ p := dvd_pow_self _ (by omega)
    have hk5 : 5 ∣ k := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd k (by decide : 5 ∣ 10), units]
    have hr5 : 5 ∣ r := by
      change 5 ∣ k % p
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ ((show 5 ∣ 10 by decide).trans h10)]
      exact Nat.mod_eq_zero_of_dvd hk5
    have hlin : 10 ∣ 2 * r := Nat.mul_dvd_mul_left 2 hr5
    have hp10 : 10 ^ (n + 2) = p * 10 := by simp only [p, pow_succ]
    have hs : k % 10 ^ (n + 2) = r + j * p := by
      rw [hp10]
      calc
        k % (p * 10) = k % (p * 10) % p + p * (k % (p * 10) / p) :=
          (Nat.mod_add_div (k % (p * 10)) p).symm
        _ = r + j * p := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p 10), Nat.mod_mul_right_div_self]
          exact congrArg (r + ·) (Nat.mul_comm p j)
    have hnext : (r + j * p) ^ 2 / (10 * p) % 10 = k ^ 2 / 10 ^ (n + 2) % 10 := by
      have h := square_mod_fifth_root k (n + 1) hk5
      have hh := congrArg (fun t : ℕ => t / 10 ^ (n + 2)) h
      rw [show 10 ^ (n + 1 + 2) = 10 ^ (n + 2) * 10 by rw [pow_succ]] at hh
      simp only [Nat.mod_mul_right_div_self] at hh
      rw [← hs, Nat.mul_comm 10 p, ← hp10]
      exact hh.symm
    have hdigit : (r ^ 2 / (10 * p) + 2 * r / 10 * j + p / 10 * j ^ 2) % 10 =
        k ^ 2 / 10 ^ (n + 2) % 10 := by
      rw [← square_lift_quotient r p 10 j hp (by decide) h10 hlin]
      exact hnext
    have hj : j < 10 := Nat.mod_lt _ (by decide)
    change k % 10 ^ (n + 2) ∈ lift25 (canonical25 n) p
    rw [lift25, List.mem_flatMap]
    refine ⟨r, ih (fun i hi => allowed i (by omega)), ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    dsimp only
    rw [hdigit, hs]
    rcases allowed (n + 2) (by omega) with hd | hd <;> simp [hd]

end Loop5.A016069

namespace Loop5.A016069

private theorem small_quotients (a b c j : ℕ) :
    (a % 10 + b % 10 * j + c % 10 * j^2) % 10 = (a + b * j + c * j^2) % 10 := by
  have ha : a % 10 ≡ a [MOD 10] := Nat.mod_mod _ _
  have hb : b % 10 ≡ b [MOD 10] := Nat.mod_mod _ _
  have hc : c % 10 ≡ c [MOD 10] := Nat.mod_mod _ _
  exact (ha.add (hb.mul (Nat.ModEq.refl j))).add (hc.mul (Nat.ModEq.refl (j^2)))

theorem benchCanonical25_eq (n : ℕ) : benchCanonical25 n = canonical25 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [benchCanonical25, canonical25, ih]
    generalize hp : 10 ^ (n + 1) = p
    change (canonical25 n).flatMap (fun r => (List.range 10).filterMap fun j =>
      let d := (r^2 / (10 * p) % 10 + r / 5 % 10 * j + p / 10 % 10 * j^2) % 10
      if permitted25 d then some (r + j * p) else none) =
      (canonical25 n).flatMap (fun r => (List.range 10).filterMap fun j =>
      let d := (r^2 / (10 * p) + 2 * r / 10 * j + p / 10 * j^2) % 10
      if d == 2 || d == 5 then some (r + j * p) else none)
    apply congrArg (fun f => (canonical25 n).flatMap f)
    funext r
    apply congrArg (fun f => (List.range 10).filterMap f)
    funext j
    have linear : r / 5 = 2 * r / 10 := by omega
    simp only [permitted25, small_quotients, linear]

end Loop5.A016069

namespace Loop5.A016069

/-- The square of a natural number ending in 5 always ends in 25. -/
theorem square_last_two_of_five {k : ℕ} (units : k % 10 = 5) : k^2 % 100 = 25 := by
  let q := k / 10
  have hf : k = 10 * q + 5 := by dsimp [q]; omega
  have hsq : k^2 = 100 * (q*q+q) + 25 := by
    calc
      k^2 = (10*q+5)^2 := congrArg (· ^ 2) hf
      _ = 100 * (q*q+q) + 25 := by ring
  omega

private theorem digit_mem_of_bound {n i : ℕ} (h : 10 ^ i ≤ n) :
    n / 10 ^ i % 10 ∈ Nat.digits 10 n := by
  let ds := Nat.digits 10 n
  have hi : i < ds.length := by
    by_contra! hlarge
    have hl := Nat.lt_base_pow_length_digits (m := n) (b := 10) (by decide)
    have hpow : 10 ^ ds.length ≤ 10 ^ i := Nat.pow_le_pow_right (by decide) hlarge
    exact (Nat.not_le.mpr hl) (hpow.trans h)
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 10)]
  change ds.getD i 0 ∈ ds
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- The two-digit alphabet is forced by the suffix 25. -/
theorem square_alphabet_of_five {k : ℕ} (units : k % 10 = 5)
    (two : (Nat.digits 10 (k^2)).toFinset.card = 2) :
    ∀ d ∈ Nat.digits 10 (k^2), d = 2 ∨ d = 5 := by
  have kge : 5 ≤ k := by omega
  have sqge : 25 ≤ k^2 := Nat.pow_le_pow_left kge 2
  have square25 := square_last_two_of_five units
  have d0 : k^2 % 10 = 5 := by
    rw [← Nat.mod_mod_of_dvd (k^2) (by decide : 10 ∣ 100), square25]
  have d1 : k^2 / 10 % 10 = 2 := by
    rw [← Nat.mod_mul_right_div_self (k^2) 10 10, show 10*10=100 by decide, square25]
  have mem5 : 5 ∈ Nat.digits 10 (k^2) := by
    have hm := digit_mem_of_bound (i := 0) (n := k^2) (by omega)
    simpa [d0] using hm
  have mem2 : 2 ∈ Nat.digits 10 (k^2) := by
    have hm := digit_mem_of_bound (i := 1) (n := k^2) (by omega)
    simpa [d1] using hm
  let observed := (Nat.digits 10 (k^2)).toFinset
  have hs : ({2,5} : Finset ℕ) ⊆ observed := by
    intro a hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact List.mem_toFinset.mpr mem2
    · exact List.mem_toFinset.mpr mem5
  have heq : ({2,5} : Finset ℕ) = observed := Finset.eq_of_subset_of_card_le hs (by
    rw [show observed.card = 2 from two]
    decide)
  intro d hd
  have hmem : d ∈ ({2,5} : Finset ℕ) := by rw [heq]; exact List.mem_toFinset.mpr hd
  simpa using hmem

theorem indexed_square_digits_of_five {k digitLength : ℕ}
    (units : k % 10 = 5) (two : (Nat.digits 10 (k^2)).toFinset.card = 2)
    (lower : 10 ^ (digitLength - 1) ≤ k^2) :
    ∀ i < digitLength, k^2 / 10 ^ i % 10 = 2 ∨ k^2 / 10 ^ i % 10 = 5 := by
  intro i hi
  exact square_alphabet_of_five units two _ (digit_mem_of_bound
    ((Nat.pow_le_pow_right (by decide) (by omega : i ≤ digitLength - 1)).trans lower))

end Loop5.A016069

namespace Loop5.A016069

structure ResidueChunk where
  first : Nat
  last : Nat
  gaps : Nat
  packed : Nat

/-- Decode nonnegative gaps between consecutive residues ending in five. -/
def decodeResidues (base : Nat) : Nat → Nat → Nat → List Nat
  | 0, first, _ => [first]
  | n + 1, first, packed =>
      first :: decodeResidues base n (first + 10 * (packed % base)) (packed / base)

def endResidue (base : Nat) : Nat → Nat → Nat → Nat
  | 0, first, _ => first
  | n + 1, first, packed =>
      endResidue base n (first + 10 * (packed % base)) (packed / base)

def ResidueChunk.values (base : Nat) (chunk : ResidueChunk) : List Nat :=
  decodeResidues base chunk.gaps chunk.first chunk.packed

inductive PackedIndex where
  | leaf (chunk : ResidueChunk)
  | fork (lower upper : Nat) (left right : PackedIndex)

def PackedIndex.low : PackedIndex → Nat
  | .leaf c => c.first
  | .fork lo _ _ _ => lo

def PackedIndex.high : PackedIndex → Nat
  | .leaf c => c.last
  | .fork _ hi _ _ => hi

def PackedIndex.values (base : Nat) : PackedIndex → List Nat
  | .leaf c => c.values base
  | .fork _ _ left right => left.values base ++ right.values base

def PackedIndex.boundsChecked (base : Nat) : PackedIndex → Bool
  | .leaf c => c.last == endResidue base c.gaps c.first c.packed
  | .fork lo hi left right =>
      lo == min left.low right.low && hi == max left.high right.high &&
      left.boundsChecked base && right.boundsChecked base

/-- Search a closed interval in the stored half of the residue period. -/
def PackedIndex.check (base lo hi : Nat) (reject : Nat → Bool) : PackedIndex → Bool
  | .leaf c =>
      c.last < lo || hi < c.first ||
        (c.values base).all (fun r => r < lo || hi < r || reject r)
  | .fork first last left right =>
      last < lo || hi < first ||
        (left.check base lo hi reject && right.check base lo hi reject)

end Loop5.A016069

namespace Loop5.A016069

def index17Bits : Nat := 38

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def index17 : PackedIndex :=
  (.fork 124371711235 4999794193045415
  (.fork 124371711235 2485809445566485
  (.fork 124371711235 1227169612132335
  (.fork 124371711235 604899905632515
  (.fork 124371711235 305318791413585
  (.fork 124371711235 150866757666665
  (.fork 124371711235 75855931057665
  (.fork 124371711235 36908404160235
  (.fork 124371711235 17029786650235
  (.fork 124371711235 7181418357485
  (.leaf ⟨124371711235, 3370204556485, 31, 0xd3b40621010c89d4a8218711a00055d791904274b5ab4e1e7772e1d44730e14e30bfbecac641135f111404144823b038eff47a9054233455c0cf6c4c7f0765057c1c3d2da0cbd161304d3e0060e6d6760ea161cb14336754e19053c99daf425afe18c60464830a644926457e109586e5be8383251add05df3548b441a4861420720b22ff81729afa67084ed88ab413ff1effe⟩)
  (.leaf ⟨3387431542515, 7181418357485, 31, 0x308dc31d223cf5786a008f8334e30623b7947486a72049700d3b6af3c253a4747300cdcf364c251c3426a052a3d2670129bb2d600bbdd0f8b8218711a00072cd444384b82bd6de07cc855a6c103305ab20a52506d48170af16b405057473ec22a0353fc00fb6cc2ac1d62e3e870b22806c480b2f307ed003e40126c58ab064bf18ce72a0ccc05e568640f5bc4fa50326b7bb33⟩))
  (.fork 7191595839765 17029786650235
  (.leaf ⟨7191595839765, 11768085343515, 31, 0x32ddd4e440221299ec43b93a229617f74893802c7ac6a60082726d9d8831d797aa023873a02802f5ee38e0b4888f5b0048a0ed74083ca825a4df603ae6f17583c7160303f2577b03ecbd79e00a4609a0421a993d0741cf13d89b0780b71b3005482255e19e8ee39f00ebca02791f05b90e0017fc68c0e00458161d0299fb10921d65f752380fb42102523a490bc5c0c7de65a8⟩)
  (.leaf ⟨11845696676665, 17029786650235, 31, 0x712fed08209423774ec3fb1521090cf630b634264dc233815be02398d31f7e987209b7e42564044132a560e4af6e2a042fc4ae47074c907ecc5254aa266091eb9df88043bb1c121059ad9b844c78df44302db8222203902dc6641783786fa02da878c6604d11acc480cc7b82fd09ddc8b0b83e0e5daa90592ab27205a39e4d7a1a1eee766c45937a97b0d3ad432c05b9ac5896⟩)))
  (.fork 17691441542515 36908404160235
  (.fork 17691441542515 26858510711235
  (.leaf ⟨17691441542515, 23007219635415, 31, 0x61fcb11f300046de5f805aa934b61ead704984040d820530a87d231cc0bb9ad97308f9b4c60830568942b0a3cd7ab4034171d78821e8ba22201a9823ccf138a12b89c0c43e6862179829be9026a9ab18d0b5013fafc00f80a22521e9469e0813e6225543d2dc6bbe0efe34837f34766459ec130fae23e00381d8f5c2508ddd3b08bb044b88536cd9ab1060a9ec32c254589359⟩)
  (.leaf ⟨23019792686415, 26858510711235, 31, 0x531e731b05e0a360c0966ca458c107b050b285f6b6a37a0733b5e8c03b59b825b031c45d81005fdf1d0d0175ba3b844e2516b4007036a7570ec9743c040b016f8b14032999d6b0529c33d1c228c29a030eb0a7ca3864f03acb90bbb99a03401518f8050a9c05fcf01fc3c73be06dabad46c1888bc5b60892f4f4582c0caaabf0611553c842728c199a09db5f3ff410a698b0f⟩))
  (.fork 26944565666485 36908404160235
  (.leaf ⟨26944565666485, 31696656264585, 31, 0x4eab8a94c5fb456964c01396912906fd7ad2fc1b3aed08a05c2f700c43037f98050e603f5d68115606f4701d7fd86140d0268b140eb5204568703a6999a15b4d9b7903a1474d230886cce1f430be87c9e1155fc679c34cb8118a0a6b2e99041aa0604010c76279450217ab66bb2402c85fe81e94567ab09095954c4319eef81f209b75ad240cc808c49021d2561980143a839c⟩)
  (.leaf ⟨31889494723585, 36908404160235, 31, 0x2f4aaa7cf26332f0fe80bc7dc555225dd319fc09b83dc020834b59454334dbe59314a1f5a1b40708a8223037f1d35441ef3ba490047980a3b82a9703d1500e3617e3c20e1a5d3a29645147e8352a3547111e640b1c805fc3cf5d1787e731f41eba2301f0c5156d53c664e40f3a353249771468d0ed4dc00c9211c382ee5d8eda13da3530148e8a9beba01978354281a603a17c⟩))))
  (.fork 36919665766665 75855931057665
  (.fork 36919665766665 55919665766665
  (.fork 36919665766665 48393101413585
  (.leaf ⟨36919665766665, 42538959457485, 31, 0x6dcad4ca0d1e5841842651023ef046c3d27d04fb10b74c019b88b60446affb32226c40a52fc3091f236e02b91b9b7c30d28d146021d2a1e183fc997ccb00447723440fd8aa7723b3ce66a3c02bdb0a4c1163a5f7fc7b183bc182e05b840d001ce354170cfb5fad24f6ef4320619e44beee0496f604cb010a250ec861b3831f7186ec70ee40e4808fd006d95c71b8855159f68⟩)
  (.leaf ⟨42669243735415, 48393101413585, 31, 0x2788f881f21a804898c55b21e14924d69f3b841ec99ff530ca9249f2c3c41eddca1ddbd99e1803fdc19ac03b00348905468879ab1639db64c025721244505e60c7628292fbef980bfb4158e833a16f75505eb0ef2cc3b25b088909519e2d2d4f40f5cb50afe6474c003f37390a0a4befbe6010b56078401990df134ecffe364c0b9bf6bcb4286a271cf0ee98f1174771259a4a⟩))
  (.fork 48402780364585 55919665766665
  (.leaf ⟨48402780364585, 52893691413585, 31, 0xec138e622cc2edda3c19b6077611562dac4fc496f604cb010491622027fe073730451c6069c0a6ea91e11632b9e1585b08a292804d34748b444724095a4368ef4800728a4eb290a28fd41d41971f8c9d035455d4301e872a3750aeea1daa00b2d4d4820d6bebcbb8a2bad40160be3d3f0f8014573b330cbfe84a8805b87e33705504f45ac066437c4d0ca3f526c005f6eec04⟩)
  (.leaf ⟨52902323686415, 55919665766665, 31, 0x9ce43b750914be149c2afb8853601f183fe60065dd412902a49f7bc8014f1e0230c6c130fc46e3d0c221019be7795c498bea36c0162a44f4416022b6340a71762c147e0e08c0f0b6af2ef34065212ec3197264b9bc1b300e7d60b29870e2c2b02914a803d89e868800b79a1f40e665fc1e42299bc52801bd5658b803fdc19ac1ddbd99e181276a58f60a72d21350060e7ac1a⟩)))
  (.fork 55960052045415 75855931057665
  (.fork 55960052045415 64822591642515
  (.leaf ⟨55960052045415, 61314845811235, 31, 0x1e3f75f6b09d3065388616174b2c08999d4b401c47c5f4209a152d2580b1871fa20985b2569c3d56920d90515494f841d6a959700bbee176381ad21bc5701911fc6fc14ed2dfd001124c7d08cd91c16f4162a2a00e87910cd5972db91b0094088e3c4330ed41289f410ea7e13200277fe37d9cc042064317ee9d7142655da05c06f9632c34246620d390aac0a63f4157e19109⟩)
  (.leaf ⟨61346796867665, 64822591642515, 31, 0x2a5e5eee0169b562aa020eccef03066816a43821ada5a0b06fc1d5c6c1a9659197018f1f4df85f6b6a37a12b31d3bc859df9b1bd0ceb2a1e9c467b898320181a009b013c96ae9d1d55f971ec0833857bf11470e51dc02ae7bf8608a30305cc034bb5aba169c3152240bbffc3080f27b91994053913f10054d53a8e0600a4828c05f2d085d40a624eff908c0adb57c0b55ba413⟩))
  (.fork 65223517313585 75855931057665
  (.leaf ⟨65223517313585, 70420243735415, 31, 0x2d6270c6512f16e9d3414c72c5ed1583dc081403c06994003fa475068290f593f5024ddbf3182fd286b2306de7aff482386ab4bc114263ca0817ef5e6a3195533a11c094e33f041864682d6835d4b244b03afd8e784b2147c19803f952cbb009bb47f2e098b12b63c722d2a040156aa8b35813ea12f0915e58b0e48019bba8968c26f3ff5c0452c7247035ec6204c1c2bc736e⟩)
  (.leaf ⟨70436931057665, 75855931057665, 31, 0x156a29d96701b1d39e1012e77f33311801a60d07dd351cf113859d27541c81245c717dada8de8215d2afcc04bc3c6a2c0a41505280b260351dc12964f39e16a6bbc30806841bd7a043f9c6ad80f4d17d5205cdd3a92897aa74ff81c578c9c2c93059a5ea085ead9aec14254090d0e14ef8020428231d752d09eda5600e04f5cbb0403bf9f3c38ccc04b012c675a0902b8ddc19d⟩)))))
  (.fork 75858745723585 150866757666665
  (.fork 75858745723585 111609066264585
  (.fork 75858745723585 95873594723585
  (.fork 75858745723585 86189319823585
  (.leaf ⟨75858745723585, 79768481642515, 31, 0x4db6e174147ec502641e90b05c805c65584841a0da6cd70b34ae22686c624cca405704d3f103f3a19ba602db7e309476187a1a51360617a100894b28440cc6211d4459f84560b1e88c34d2820e52fd610b827d12e00a8298f0311f389eb3c1243257031e48de98a419194f52e0951a77a601344c554c0f9d345fbc2269b2f5f0095f98fd804d0fc81c0aec4a076c2aeaace44⟩)
  (.leaf ⟨79771838042335, 86189319823585, 31, 0x1d6148f9f13233082d00b5a25c1711689a0bcc247ae77e20c7462ad942ac46fc29298c7df2f4040b51efc22b97990444f7b8c49219e4c224fc2fd4b53ca1349869e080758e4e820fbad8d44c6cda1bad70d4db186d41a70ef36711ef9c32c40b4a1c8f20a9b0355c029b627274459f9b48dce0238be9e07a4b76a3043066a5b338fa3e35982c7b723290be4b8e4046f6747166⟩))
  (.fork 86312313323335 95873594723585
  (.leaf ⟨86312313323335, 89367481642515, 31, 0x671941acf04c4df690c1d531c24c0001a9a3f00c3392dc604dcff1020146117a7001296cafa04bcb8be480dbf88cd6c087fb89b90409d730680884a67b10037bc78844ee87af26176b74df380780d0ae01420a63a54206853d7e0047af72081230e1b24289a521b2023476366f1577844694218711a000818a03e4c113708af0028edc0c9010dc08b6e019be62db8349240bfa⟩)
  (.leaf ⟨89507888823585, 95873594723585, 31, 0x27de0987c0861c468002d0bde410026dec141058ab064bf242e341f0c6fb94e35312e0af5b79412c3ccf100c7bf84bc7e3b06ba8002a0e67d86fe745b62050d8690543eb64370715275f025815436900902fe051e5483915a24d377f8051b04931de75e118fec86b45d28ffd0103f0b134f892cc1c36b102c5a01682bfb492ba0e095eaf6040e1b6403009871f44c49f6ea90d⟩)))
  (.fork 95877476698765 111609066264585
  (.fork 95877476698765 102879546566485
  (.leaf ⟨95877476698765, 99208947954585, 31, 0x21f9b8f7c0b869581fc364e4b7f6242621d2744022a538e074755b3882eb1c04f1112999d10c067e5eb9105e4a91bb017e1d1d8201eec9c564615e50d8d1507923c540c4d103610759ebca20263d8bd2f1ce0a12d70056bf85e103df41ff5c0db3bb14b019ab92dac0d6871d4a0103a2671c02ea7fc280bdab5146c59f732adb00a60630f02199333231336238970030a73d56⟩)
  (.leaf ⟨99329433233335, 102879546566485, 31, 0x46d311cc0cc65ff958341392c49014cca205409935a51d02ae69f0101c992058617db0e15f00bfceb7ac06aa75a34031ca535ef09e4afd8a0360efb213088f460b94060e6d676057920b6800861e20130062fa0b583ec8feaa6037167df443c57493aa1ffc3eecac2957aa22d0c8de5b400524734b1d04707ed4384d6adbd2d1f8cb5dda0165b16823078e9aaf0c62923ea77⟩))
  (.fork 102932776313585 111609066264585
  (.leaf ⟨102932776313585, 107867567666665, 31, 0x150c5a2960f8f233a404714f0d47011b348af460d1a20bc13ea9908682e8c078610aebee4eb808d94c0d30b5b51ba1cd8a92e4cd19b6f3dd1805c1dcee612ba226eb85cff9e14f09086502302b20c33af03cde6cc5849730257d01b79984901c20fac760c6857c4748aad4f09401d7fd861452ec033220e5ca6e2f04762b25880351cd7914cb7c016c1040aa954e41618327aa⟩)
  (.leaf ⟨108000234233335, 111609066264585, 31, 0x25141783e21ac00ba344695b583c02af8c4f0419949dd9f0599f15d00194c813fe036ac3579c20a0b90b4062392c97c119357a922150f1326c5dd9308450ed8dc89940a6f03bac0469daf0bc0bb95d5d81b070f02b0332ac0bb312f99b583013b0df2a501990df1340a7147c0726c0b1038c083a9107c06f444b98c0be6e15ea145498595009bc578d001eea89f741dd419dfb⟩))))
  (.fork 111739284301235 150866757666665
  (.fork 111739284301235 131766865160235
  (.fork 111739284301235 121387201413585
  (.leaf ⟨111739284301235, 116213568457485, 31, 0x1d837550f0f8840576c099911d8d0fb82daf40e4d1b328e0ac830cebc392bdb8a81233ddf69800778c1c11a41ef6db84e5ca751c01ac331460159b48c992424b3330823a7df5f2085f32c5d41d83e0bd20142b9437c287688f83065b6e7968022acac6824def034fc326cd6d661602f589ec2218afb670193618acc591aef9c00e552908f04ff3331920232e282c00abaae724⟩)
  (.leaf ⟨116432600739765, 121387201413585, 31, 0x8f8e8b30d05a4b17f9800bf9b5b50990c306ec094b2408c482e8c5af4b9a80e1590cd680de104775b6c2d24bd92a36c1143288e100fd0bfd1c707f72c32036b446f3011a8490f41b11aee08c6e3bf2afe010a0b17580ab074bf004f21288445d2df7deb1d302987702f900c75f03523bc84c242322b8809065b5b4420cad0ea905cdc97ce830b3abef303b110618406765bfca⟩))
  (.fork 121457985839765 131766865160235
  (.leaf ⟨121457985839765, 125674519042335, 31, 0x4a77a7a7803e09272d81c0da9d5c0108607634c051c3d4d0a08ff84a80fe33f35f07d30633444f2f3097812b2e730d026804aa5a10762786e41e326922618a9f7cea4021f8eee003a64ee3a4280b389a206ccb4c1c8027754a94036187f20804c917ce30da95e8b981498717ad0204edec18261a0dc13131f39a3e4ba58846ce1c7fd8d100367ceb3150232e282c0738564aa7⟩)
  (.leaf ⟨125935510750235, 131766865160235, 31, 0x2a6c0d57025e376329c8749e137c0233c7a0b40da70b955186f6ae87061179e414030a964fa00f426ba6814e5714338d79785b1902fc4bd558494d843e405ec2738ac501ca77650e50f1f95470b7cb78c057c6195ac0f74384fe33b9e04484184b7da713a75e065f016f1807ac024f37fd600722950d205a011a12c27bc2065c0aaf56e85ca779c42f208d4c823505aa099070⟩)))
  (.fork 131858304323335 150866757666665
  (.fork 131858304323335 142022017145415
  (.leaf ⟨131858304323335, 136492159739765, 31, 0x3f65eacd073fa8247416a41f8be38b5297884593265d4a0183e33014236b465b402613a30b417e8cddc80eff8b1068353d7b6f51246cedddc11e9327df04c0ab5754447c1bb35130cd1a6185f8195ec606a5352f84292e2c1790376ca8ff4180076e132a80b7feec0620088090f0223a580354ccc1df269ed625140287a672303df92ecc841754d993171cf728705ac11a2d9⟩)
  (.leaf ⟨136587569942335, 142022017145415, 31, 0x5f67d6350cf80d4eb82e1d5d1360e558017000d5c7cd3717a8c9307013f759069035854759c5a7b065e70e26657a28aed0c22282d2d041c4c34a59720f3359d72b5c2c9880b5a28a39c32c4306e999b205719970acb8534874213ce0f104c07438261104261f586061bb1c3b908041cb46c001890d1800496c322c11919c03c1f07a112b01127102a918d4cf5458073cd2ba2⟩))
  (.fork 142060733686415 150866757666665
  (.leaf ⟨142060733686415, 145761382686415, 31, 0xb30b3480590a8635402ac2ced007a2576a0831482b4320329f38a6c1b890defc027a092f28090cafb2806fd13608035315e6c31cae414b6431b9e357c08cfad839c035a4e9002c2a68743432fda2212062b4b731c2d65fd6be0039f213ac565b9309c08a66f14a02cff69b8e04d93ff470286a271cf0b656f46000e107f2dd29643e0fa4020a41e720511f5ecac9ddf522a8⟩)
  (.leaf ⟨145771261750235, 150866757666665, 31, 0x6533866a80e1b8799e42487f4f912347459d38146bc4b1f09f627ebec117826c2127d4055628000852827048641b79c2a75f3ed824060e8ec07c15887de1f7ad3ce8c37905b16d0345cf7c5491883b370101f1ccb9842653ffde19604feda0377f7715f197bf35bdc0402ae3220c8eb809a033d8c4dbf08a1cac5d4266c331a5036a3ce2e4133712404084e00dad01610e5837⟩))))))
  (.fork 150987791413585 305318791413585
  (.fork 150987791413585 227596010739765
  (.fork 150987791413585 190409455566485
  (.fork 150987791413585 169107865160235
  (.fork 150987791413585 160330574349765
  (.leaf ⟨150987791413585, 155164028042335, 31, 0x13c976a35e04e8c8b75408ed406b200251af99c2508ddd3b113306563c2af8f3fcf02ccfc418411f31160204f953cef831507cfcf020c4612f80a283da0914fb7abe001e3045083040c2e175028d1cac9300e06319f04aa2dc97b160c2e529445ab5562208a30305cc301379f1b0ecdc3581c13f6e674e0b04c06d400eb3decfd247745ab705b08a292802423fe58046e06eec3⟩)
  (.leaf ⟨155181304556485, 160330574349765, 31, 0x48ab1b70d0902c301c800f5cc5e241ba3bf8e84fbde913713c76cd7c4d5abd20d807292bc8a437ddd69a6069878abec08633dfd600d149e608031f1ee16047fccd7003d98ba82401e9b78bcc966f7ea7307d556b30042f3a771e164c79b0a09cfa9372a07b2d478c805411714909a62a807001d4c06ec04241a8e5c3717b1f7b0508b91bf843d3453260013889770e4ee60b1e⟩))
  (.fork 160444892686415 169107865160235
  (.leaf ⟨160444892686415, 164492835650235, 31, 0x44345501b087e8d943467f1a2d2e0d0f44c9f065fe0943e03e52a0c409fe8b0e3803d7d7f5b8229f83e0908035e97b84857b5256021fca56fc074ebf3540ee79cdfb8253a880f90c04de7c6c337c83ab1017b1e61fc2d5236809286426ae940a624eff901d89717fc26f614b73145ca996e00e2e6886a00127770d8156222912014e064100936317b1b076de30888245c7cfe6⟩)
  (.leaf ⟨164511654433515, 169107865160235, 31, 0xe399a94e19e8871c14059c42099270fc2c20804d6dd13a0143f39f2849f434f1502ad59ea5c69f7ea5681915ce76d0243b7f24f0d623e788421075654c0493d5bd540535dff1a1be5c3b3205342051d2042468617cb9762bd7405b9064898726566e1d0fcc7c422431bdfc1e2123fdad1704996fa7e60672e5e34c31ffc5047095f795034226f4d814036a4f70641e3ed7f0a⟩)))
  (.fork 169137669942335 190409455566485
  (.fork 169137669942335 180450792686415
  (.leaf ⟨169137669942335, 174007865160235, 31, 0xb82e9047f002af1da8416bafc2150895bb003858ee917b30ae310fd886cb1416ab1cf684c1113ead1ad2616d4b425902c40db74903dd55d8fc62e4e93b701f791aef8243365d4201192e623c67a5f188f02a741e28c0fa5b83dd1bee7814580fd6ad5ec212d655de409e961dad03b2b7bf7806f46e10402451bcd8c190b9594a06a0a340fc2ec286cd8066c324ec82b58c5ed0⟩)
  (.leaf ⟨174511654433515, 180450792686415, 31, 0x53e580fdc017238a10833d87e8540e124e4a381683c58aa02315e7a881914e5d3a13350aa9f40b8179d9035232381446bddf10562b79ee2ce858cbd6e6a04777457043263a43610299dd6cb866887fa0a0271c60408233d19340249e3ca9340e17d86601adf5a473c127e06d54193f317d8c119c13226153e344fc40135ae2da4c88da97342ddfa9227107cf71050975e49764⟩))
  (.fork 180507833735415 190409455566485
  (.leaf ⟨180507833735415, 185904979249765, 31, 0x1367ad18c71c975817115461400fd10a90c433de0c2c09f584b79c402ecfc2903d6ceb34c1ffb0ec6407e114565ca1061319b0d6de778e839099f23006da878d98adece466d01e9e02c781679de309118eb62c503deceea940c7d70cacc060d3c4d9067262a17c4b244bb4913929cd5a83d9dc53db37ca576d400458c309e4dd81a9460237871b9216ca1aad8424935af8e⟩)
  (.leaf ⟨186350792686415, 190409455566485, 31, 0x86d13e2a05589c96e45d5f855860173fd2e50237ed8f8715ac56e4089fba59b190d14657e640b2f9e0b309423774ec41f326de90394b0825820395d8cb00d572766cce2b09598104c929f942aa4b372112b642f20455107bc97110ecbada02fddbd9510ebd66251427e873385105c24fa601d0b24b150315a8df800d7d5c0f000d693a400005f5e1000861c46800263c932c6⟩))))
  (.fork 190685097576665 227596010739765
  (.fork 190685097576665 207900665766665
  (.fork 190685097576665 199489113132335
  (.leaf ⟨190685097576665, 195854912423335, 31, 0x5b507093c1295fca844026f66ba2032eca4f6c0b1ef149a003e56cd208d223d0ef0e446ee894a7812eb680a53063a781d74afb1031fd98f72c013814558095084975841e35dcfb0452a154e84a994919307b59db8b08edba60550448ad0c88951b0f73e038026769c13d2bd4e2012ae71be820a59356502aa00c40c6bc471d240107a343e836a172225467f87cd241e101588c⟩)
  (.leaf ⟨195871245967665, 199489113132335, 31, 0x3b7c4308c000bdd019815f2888b904c6e0d9403acd516a701ab92aae815be34bb00cb35a35d02a573879908c2a849503bfd20e2f073dba71800c108c7a31a88f4b77c1f5b4e36e0952c64354067e5eb91000e654f10056904d71031311424819298b66f0305ccb6444537bba7406ea8886505721d054817fd85411005bfe9dda2225894e909327e9a090c8226da784aa2b8361⟩))
  (.fork 199510886867665 207900665766665
  (.leaf ⟨199510886867665, 204324323333335, 31, 0x218711a001bcd1f050014f5aa14d032150b6280dc507d0f0fa9b11ef450a46951d0861c4680012accbfb82040318d041258c3fbb00d9238f640325fa52f1dceb311b8123caf2c30c638957c84dce3756911c0f905b45f807e1f3012d1890b8008ffa1ba039619fd2c1095639c52e649d12c42c9cbc08b03328358e467d55c71e0001d4e94d5fe7363c102334a9d6c4cb1c14c5⟩)
  (.leaf ⟨204592111176415, 207900665766665, 31, 0xc547b15002aaa3f5ac2bd00563207daecb26c03131203c11745402d810474b38201aee41b1c6bf45a77d08565f1dd40c2b5399b09502f900016554faac281bdc31841b8466b3000fca6148449924700a0811b757ac0f31cc6ad026644763442ed2000c16e6788564935dca98b1d663f7ec0026c0c82504af56d0540c91ce6ab01e55feb580bc62d40704cf4e147406fac8c75⟩)))
  (.fork 208000234233335 227596010739765
  (.fork 208000234233335 217000234233335
  (.leaf ⟨208000234233335, 212399078942335, 31, 0x405750ae0506879c5827b73c864289b78c6c827a14e9a3017f2028dc12d0941550a2b9efdd000f30e5b415e262ea081bc04d793049cc6db106ae88499c069e4108dc303252dc20d4011e1742d1ca307a004c97335c42b695c6f06adaf4f007a6993f770834248308b3cf41a45110146fb040535c431015b94dc9c40539d26ae19cb7867242231e856605024219d48c8456ae6⟩)
  (.leaf ⟨212424323333335, 217000234233335, 31, 0x19e07567602cdc857540c547b150128778366468fcf849f1462ebcd2c213e226e607d6ea894c0a065b5440266447634ca0d4f71804eb81d14c7a81abb8c0a34d2c9a01767f74bf0165356a689c40afcd2139729d47006b0cc5180e8c7e4fc423b3df34406bc6449e41b6b8363615c3f4c37854685c7a8027cb89bdc17942f309210a898a34326cd6d660367e72c10698904f09⟩))
  (.fork 217127909357485 227596010739765
  (.leaf ⟨217127909357485, 222798974343515, 31, 0x2bc8cd264097f6a0f5830e22b62f0923ec45107c481092c07501934081dac816c7017f9c24b412d1f9321358210908497165089f2fac240d345cb92b2b51a1a8ecea80a0239ffb11245813a02d631c9cf23e130856819220a14b0d7c1174dc8f7d500c205528c2d580a0b2a16a0948b53b683cdf8447221d63d866c376ba71cf0e4ff7bbc8004abbf3b05c0b6e9245dbdca793⟩)
  (.leaf ⟨222945360635415, 227596010739765, 31, 0x9ed88a40710eb813f4809a58cc7422ce4c4aac550d54c0d0d105803c8353560b25025385268821dd4cfd40206199ff0091d5b3aa08390a6cd4b2ca27cf9078211b98825a4249722742252f4417a400e31036bf535ac5ad09146c1431a002985bcc3b68009db43e9e8468f162bc01673559680019a02d21c08a145c448f4b1c4b05261c5eb401c15783a05abc4df0c1748e5602⟩)))))
  (.fork 227840243233335 305318791413585
  (.fork 227840243233335 262745774301235
  (.fork 227840243233335 244656666666485
  (.fork 227840243233335 236289415556485
  (.leaf ⟨227840243233335, 233334233333335, 31, 0x9329cc1e18caf79c08989f78f6505f72ff9900746a6eaf0646ff069400e85a2d80b9e75497457d02fe2204bf626d1c5464bfada0a8a3582901f555acc0081b4badd474876633b2371ff1d801748e5d763db9f14d60b5c0355dd0063680f200f8c8ad7f10fd5787fd32d4ea5d306453c11ec0967586020a030fbce00265ca654035e41f6986984d61a31223ec38940e4dc2f6c⟩)
  (.leaf ⟨233343233333335, 236289415556485, 31, 0x1bc7866bd0eb5624cb0687f1e33306458f84280c833d38c04e8c4d55c15455631f00d693a40001fd8bd970190f326b8048ef59aa2d8ff7799c10349d9ba0c2e88fd08531d9f3850291a956dc66607fc3500d693a4000578f021e00d650808008309abde034a7d8b90035a4e90017db27f3680cf1db6460583890c94261b2784708d76c5cb45e7fd7b4700d693a4001e2cc3100⟩))
  (.fork 236342914656485 244656666666485
  (.leaf ⟨236342914656485, 241589059457485, 31, 0xfbd833f20089f46d3c48d0e767b0452594e5c13f759069191267f8742691e66c911dadb7c5c1054b27cd0976f8513404cb3d00a061a38f6cc0eaef550a00334824681a1ef1808077943691c5cec26822135e062e08906b6adc802d092b34852ca01b741b2f8f35d400180a31e805fd2c0dc7f5eb96d5049777402010a5b08370d1bb9c684069bb1b810a18a900c8a833961fd⟩)
  (.leaf ⟨241742969457485, 244656666666485, 31, 0x21e66fb0000d693a400b0a9a1d0d033076af246c4ef29ce111a33bfd012da8c59305a1ce65f0303eadc1c00d693a4000578f021e01a04aea941232a743d00d693a4005bd78cae70421bba0e4968bcf6e409dec15bf0035a4e900078b30c400035a4e90002528793cc2762110ec0787576f3c1d94ee17204688c6d4c3e0e6594f035c0b7db8048bc3421001ab478c40dcd7b9ff⟩)))
  (.fork 244701410750235 262745774301235
  (.fork 244701410750235 253034892686415
  (.leaf ⟨244701410750235, 248886995276415, 31, 0x310e9f14803f4c5caec301c0d8170577fe242c13508571f08f8c1b80c7da425009195a6ca6b03c69f580a068964f05c2802a54f130181364ecd3acd2de00da453ebb40454c22ee0cc5aa42706e9fc376502ed14cbc8393b5374a00d693a4000936b753303b0608d900e55893fe022ad5ba8c4657fb822027ad1c5ac099c907bd0cfb1ee13439b7cfe2c0c574d9f0816c120b8c⟩)
  (.leaf ⟨248904002423335, 253034892686415, 31, 0x15cb1453d0c44186e9403e94509d07344260f49c2d8fc130c04de7c6c069642ac41e63552284870974a2a0a38ef049c7158e5e6d0856712ce00d9286dae0cf04526a4575bd79330d825a35a42487f4f9103c945ceec648f13a690b752c112400c2106b80b11b0b9d82279ab32213973a778807bc4db4d0cc1496c9c0008528270f23beb2fc14e88b7e602fcaedb58416908386⟩))
  (.fork 253042564188765 262745774301235
  (.leaf ⟨253042564188765, 257504223854585, 31, 0x48ed2cfc032cb2b048264f229e1064143267406504e32302a57755e07910cd5972d5e5dbd841ecb51e3251ae5e2e306b82e4d0c047b0456943c872831900c6d1378007ab005b3066d3b4c4806a155f780aebe20114245e4df6c1c4c70a4301c27bd5db023b501ac86dae51bfc0c78fe81c812f70daf5114d730e341101c94e0076eb2d07058d603b810e5a3f4cc0046c0674b⟩)
  (.leaf ⟨257517350260235, 262745774301235, 31, 0x2767f5e9f282e978454b2164715104b442e4dc694b0f42909c0491ed83278c231703e3b1ef54096c8d118006ba06f8c13fd7e965014e06410039f938c760205e69cacfdbfbfe470239fa0a24a1ec6039500082584945c5d8135d03e06293443956005c00b83a7892449f2d79c102e07b341022f8c940d2088e2c188308f7dc691ea33380882ec0805ef02e1a292ac7a11c9da2⟩))))
  (.fork 263001921057665 305318791413585
  (.fork 263001921057665 286553433333515
  (.fork 263001921057665 272065107313585
  (.leaf ⟨263001921057665, 267291098201235, 31, 0x2ce530aef0dd86d1ba00c144109e21263f98b81091a185f015b2293c04aa6c155905d94b858c7bee2e2cc0fedd5490c90919bf6709ae21c8682246e42420336f27b58142824fd121d585919c6031d2e95002af1da84719b051290625974cf031b94469d045a3f3140180c9b23c0a2f6f74403a7c0cb231f9f823c0c2243123490d600c960c11eda0ff600498073f4007c6b96e⟩)
  (.leaf ⟨267769413188765, 272065107313585, 31, 0x2b930915216667787b8300ee48ed1058dd9a9036ff2702a09fcb3f9382d611f5fc00cc34b5c8801f83b4a1b958b201c202807407009d6201e85eb616f7f14ee136b60553eb393a030acf227c122a7493c081013519c39bbe79f9085de5ab7c219e0d6a018920c1fe85dd2a9f5d009b40aee85b5883c961043c350cc0ab567a97007f3384d042f41e1630941bf8b44125d837d5⟩))
  (.fork 272331213349765 286553433333515
  (.leaf ⟨272331213349765, 280210056532515, 31, 0x122dbaa0591de52c27342b10577de2a54b3f758399576c433a8ce0a7cc704f97b0c507f72626c64c8509d82d076de1cc0be818f530fc80479a89ac81a88e05e9a99b587cec622da1c7cbfb53800abc76a11b98779d70817daafa308fcba14c43ac87712f09502f900039bdaf8c415c7bef43814a0288d60142da61b42002ed7a92f9532e14c114a0596105dbdd56f406d1f86c9⟩)
  (.leaf ⟨280232261750235, 286553433333515, 31, 0x35a4e9001f8734b328253669ce505d08b25100947d79380f4025757c3c17e1865271d57b3940c562fcad05c466deb404e4b593209502f9000097e920c5079d1ad000c52a415630915b86a440438a3ecb002413393020c7615c006108f71c06d476f34c74f5cb24dc86954810e0103f2b9743ae2dc3370ad36599a1bc28b01860a69475344163aafe301dac307b3c148b30b75⟩)))
  (.fork 286606985839765 305318791413585
  (.fork 286606985839765 296071594443515
  (.leaf ⟨286606985839765, 291273491642515, 31, 0x533b768a707acc8d0a8694307b28014e9405081210edbec13d901dc30415c93404255ea9219861198935b011867fb7400d1904fa01828c724833d5e449024ec829ea8653cd510800782c2bf80c5ed5ea932566ec6d02368e936402d339d3685d8b515890281bd47a4123d149110df52044a0254e6a60d1d063b12e41ae6b8ece0803b7e9dc2ab89ef4206175d9c84492eebbde⟩)
  (.leaf ⟨291660566766665, 296071594443515, 31, 0x2d1969761cbbfb1e840f49e55b007a16b78b461fa453f81e9281656024986050b0cda77d24c0c91c2e6e0885a929542185978eb18b8c88f68218711a00066a711638313010d25094f57a0b4078c77b1c03b8055e340138f900920176543d425a54fb790861c46800701733ae005eb1a261919c77517f005bc87afc2963cf515012ae71be85156843580e623d7674139cc4533⟩))
  (.fork 296094997576665 305318791413585
  (.leaf ⟨296094997576665, 300214902423335, 31, 0xd655032106fc967c3018ae8abb7009e87af9807366305a04191893bc0851bf3eb072c54df488525fc19f11d2537a14127173083137a3533dc799120b7710279e337c29c61ae451cde24c52033b1329670945e5b12c06eb763df015a4135c40c4c450923a69fc44c859527a23c143502ef88159d22ef408893da338144d4fa1b1b576f5514117cdcaa909b4014d240280b0a72⟩)
  (.leaf ⟨300483371711235, 305318791413585, 31, 0xd059aeb55043210ff84135bacedd0fd91ec7681a227a4e808febf375014f2785ce124aa770a41ff219ceb0110a24fc023d7ca8eb33b58dadcc218711a0003843efe70620637b44045eb29d983a686964f09af0a75e02a90b1543081e16fac0218711a000ea9304fe43572726e7096efa76c52f53294c0065ce0d85043c6590a603078fcde825fbda47606c2e82b804202a3287⟩)))))))
  (.fork 305340410750235 604899905632515
  (.fork 305340410750235 449024242333335
  (.fork 305340410750235 374877982854585
  (.fork 305340410750235 337950410750235
  (.fork 305340410750235 323334233333335
  (.fork 305340410750235 314743403323335
  (.leaf ⟨305340410750235, 310050803423335, 31, 0x210b4868f05f4a5f1b45035776200d6a62d0086f8c31b22030bc43e8c8583fee9900bef7eef00f00573162727d486603624d39c61f102685dc151405d0e2b437ebed4407181d7407719d2e5c1eea8bffc040ad517ac251796c4b018742648c06377182d0c647b30cc8188ec6050253048af01f66b2f541cde447ee0099911d8d07fad5c5a834c63b41b1d56ef464c15fbf6dd6⟩)
  (.leaf ⟨310140644839765, 314743403323335, 31, 0x8024670080808592880a97c85034211a2d739c03b466e0b277ed417943013859dd023ed1cbc41409d4c90148c8cbd1021c8018e206387312dc0c08befde19e326ad2c1fd867f3704f0a48ef801f29eba816149bbc1403199a8fd02f2438a386c2c2264b019dbc05f42b44412890d0e25957c2b98e7d6f1a39c4f5381564038711f8765abfc009e5ff8b09e9ce7a5c361abd2e2⟩))
  (.fork 314867738249765 323334233333335
  (.leaf ⟨314867738249765, 319267255967665, 31, 0x2f6d09c9c0e6d72fe1868db009001019f8dfbc26b0e76f907067691cc9b2794e4008d09e6a7003f011e331565b78f0c294ab2d360a33819608052f25a0b01ee6012ac54207c607145712da000c73a74160b982a0b1869ae4f9080a2f51d464258e64b671474d5acc036793032f050f0f22e015b0b83c90beaa0b1c86e3d4a6920f7422ff6456f3207eb03a45298c00f0e88b0e⟩)
  (.leaf ⟨319437754032335, 323334233333335, 31, 0x4e72b729102aa4a542003e477ff703d788ae405b07cb3c602248b84ec01c1cb6cd085d34e9708f6d01fc815344a9b245464bfada1158321ac027f855b110dd70c39bc06e9a21650df865849c0559b448607c4b20cf40204e88ef0003a9fa241674d60e22ccd759d340e4d3b51e00e2e91fbc8d8f47bde01d642cd3420edd3f8510b25f06c825a0bf1f80dce788fa844bcd4ac8⟩)))
  (.fork 323343233333335 337950410750235
  (.fork 323343233333335 332334233333335
  (.leaf ⟨323343233333335, 327875761711235, 31, 0xa7bb471a417d51936780eb6ad6e10fa73915948b39312ab1543553034678ed64af0b44d303781f8aeffeb04a3bedbc01f1f412951b929133403687900cf1208c04c946f22738c2061227520c0af0f18e20698b90ae87379060bc00d693a4000e4164021027915c36006070800700d693a4005ee0d2a4d035f6a234c6b94f5019014467074c4d6043bf400d693a4001e2cc3100⟩)
  (.leaf ⟨328063468457485, 332334233333335, 31, 0x2939d332108750fb6e421506924612bb057e540fd1a8d5c0695cb4d201f555acc011f4536e2c4d234732510c2fcc2b8053f5ebb80d496b88bc1056fc8cb0396e58fbc065e19c4207aab103e40db24c6930ec0d2118456606f7284daddced7462c8c52ce262e1600b815c921d1b025d0f48bc27e4ebedb1eb8015d3c32b44d137030b6bb9c003b78492601f5d37b8c0250654b5⟩))
  (.fork 332343233333335 337950410750235
  (.leaf ⟨332343233333335, 334324233333335, 31, 0x20cdb07f00db05467c0359420200556a43b08035a4e900115376404c1411882a311699115c08b5faa8da00d693a4001e2cc310000d693a400005f5e10000d693a4001e2cc310000d693a4000516f217f071ff33ef4083efa53401874879d01aab3a235087019701c56247bf5c00468005342feeac43601039493a832cb5a41700d693a40008aed4a5b043c15385c048d9988e⟩)
  (.leaf ⟨334333233333335, 337950410750235, 31, 0x221e4890065c46b16c1aa72836103f3e863580bb8c35641dfe3dc60815a48562603bc41498805e34c0930a95208d143a7dd415b140533dd647ac84c54a111d9a6330026aa2c5d0a6e75b07072f358cfd089bbf900c02ab4587f0ae3cf12140390b75ff03548aafe40f6480e1000d693a40001873e25c01ae8693a457276b9bc0c03f57d3467049e2ad313b0f34e40c5a3cd8f⟩))))
  (.fork 338012303132335 374877982854585
  (.fork 338012303132335 356258920750235
  (.fork 338012303132335 345860637954585
  (.leaf ⟨338012303132335, 341960478823585, 31, 0x1ca1a0105050c5c1d78b4407b73b05700adabc080664fdd0e36d4509835a755f7a0019b07a20027abfe0616a1d637580e67acc0e0bff9eb7e4024533277010700e0bc55331527e150d7ff93c50a8fd8081379f974d4638da6fdd0869924ba81bed0cb7d009ac71288732f9a81f07a059faa40361302730c510bd3c82c721574a114affa6883c822785d0f6701bf700da9ad848⟩)
  (.leaf ⟨342334233333335, 345860637954585, 31, 0x28fe6f11a092735592020476300800d693a400567b072a70eff441c5895625710000a6cafdcc24d1159d00177d3336c17cec17e40f880927243921d80d9029e99099c214b943d3087d8ddcec33643549d24227c3cf83cd2bbb3b0265d4d75c035a4e900078b30c400035a4e9000aa40758a410fa25ad93bb6c33ff8035a4e9000162b6aeb41409efeaf0125fe1a90035a4e900⟩))
  (.fork 345986831057665 356258920750235
  (.leaf ⟨345986831057665, 351088059457485, 31, 0x2159c4b3802b27687f020bce18610c9858ce70a47dc93461a23753ea02a97ff5c20a27cf470018a67dc8505224624d0502b1d4fc0976f85134012a41dc01013fb56880b3787e58001c1812500bb6c772e1482edbb6045f2580990259f1c01c35ac7822602ed6d0b04457e58cb71f31be86602d813f77e07061405006e15165e306d5be0d6c02096462b2530a0d1e581e800041⟩)
  (.leaf ⟨351576744839765, 356258920750235, 31, 0x4d6cf75fd096869af7818844703d0d3344ca4c0f3eace7c342f957cbc29e8dbfd8074828baf845b79b08d054d2c6cb81aeb045dc095ef3248c1fa4c516b03a500251c2f35dfdc50d3c5c850043c79d9ee000d765edcdc0e7159908d62b53d417dc615c80f45388f042acc22057022d78f97c32cbffdbd0a66c60d4003e1da3651217d8a7688307ae02e1587cb93346d7e577f1⟩)))
  (.fork 356461040542515 374877982854585
  (.fork 356461040542515 364408362045415
  (.leaf ⟨356461040542515, 360840565532515, 31, 0x14fa2cf2c0075870b8c2744fe4b70523746e34f15829c2119263157c4036e3d6bc0bd30c58880f6370fa20a7870734c00b86ff690e2764195c2b5b67d230010d9f2fc23c8e069d0015384d9406fbd8a52032e82ea1428d045a67068e5c27e4ac86148580a9b0355c0207ddf2d50204bb51f8d4ae6ffaf16e3194aac183ab51100a13a3019850c2415310e0553aeac71fba22de⟩)
  (.leaf ⟨360881694443515, 364408362045415, 31, 0x215e1f00f01f8d4734021ded9730007816f3d41c0b7546b058dc31e18527c2dee90d3d6bc2781b6a4982b02abe1caa00344ea4651dc1df5f284a5f89d31069d78c8a01ae7f8a8710135871406c4d8ffa017aa03e41810d878b3404819f6ee4022ef2d201682c4050c009ee78b009187d07c82230e6988039da6935c0213ac81308d48489582325c4ee404923c5814c017cc407⟩))
  (.fork 364513455666485 374877982854585
  (.leaf ⟨364513455666485, 369805836967665, 31, 0x2589b34080bed4014c8419a8f591286f332eac38ae2a722006a8d05583262d15210d9ddc22cc52bdee9d90921cef5ac3dac1698301c0f74d806f48e8131024e05ee34a0adc28c311e01ee0a014aa065e81b11fedd2c0d4ad876702379ea26c011c0d878072f5e44f513e833ccf10a984c9408a38305af14a8abec3c3ad24df8702a1c4444408fb024e120b42a12c801a0b7a42⟩)
  (.leaf ⟨369970884343515, 374877982854585, 31, 0x1b6d2975d01d5eb4bc44c149021f029fd27c1c0e7354d660a2ff86f907e862124d0ae9a4d9e44bb84086a0c28765bb07196b25011fba8b88f002d131299304ba3f4580aea18d86168c2ee8649a763e2db1035b81b281acf8172e17ad152bdc867e599b6048342fedc4018e0399141c1746d4172bc64160b873115b04c09f7adf0379bcd7c407b496aa80386d4f0a8006c3e4d5⟩)))))
  (.fork 374942619042335 449024242333335
  (.fork 374942619042335 412042564188765
  (.fork 374942619042335 393033432333335
  (.fork 374942619042335 384131020711235
  (.leaf ⟨374942619042335, 379596913854585, 31, 0x3506b21201f7c6257a82e1e9f06905fb740d28054db9a8303506523042dace8dc614a7f07c7c5c0745b5e0240990f0408cfed17005a6f16cac088423ff50fd25bf95056fea715c027b967894a94e14d5f085a093ca80ed826c41094e9751302312435b916d81a99602a34041951d072c6ea04e0c1a3800718a06c080167a8dc32670f10180030ae4cbb3756b989480b3f9a089⟩)
  (.leaf ⟨379622462045415, 384131020711235, 31, 0x499b7f01e05b67ff7e83cc3fb84c0bf8df9b2827fc20fea019fa88b8c4318d9c1107eb1c2af83a8528d541700f52fa8c5fbef8550a69a7cb70154c07eb804e97a29ac1d5ccea710814f339f06b6a724ca1530514a90101c23928028a2e78983e4af3ad80da2c9e9b040d75cb121a714c82781a1db73040e2bd6cec860fdbf4f304474477e41b1a83441183aa88c500996422e6⟩))
  (.fork 384157380957665 393033432333335
  (.leaf ⟨384157380957665, 389368066264585, 31, 0x1d6d38215010e486ad4eae92c8970e9de83d6c416bd9db209868bd8fc383f7e6ec000d70d2202882c2349051ddaf48419172fc8f073373fd4c123d149110b9eeea58811e0be06d03ed31984c184fb04431681a3f5e0de21cfd231046109608151665f860dca3174dc59e6fb2cb4933c50e6404e4b59324979676ae01507e4ccc02790ed1b014bb8e0c900adf93b5c1b4245661⟩)
  (.leaf ⟨389481324233335, 393033432333335, 31, 0x17ac6898601adb16af006dd8ffbe08de0c308068e90d07819691aaa885d4107cc6071e0863f404570a6032213bc5e000deb28cda009a204468304e05ffe05ce7ae1681a1fdeb8e00c3196928609891d59013e8d12800396eba410abe5029345b4d8745600e03e28cc6b6a3708118ff27e3d400ca2d45e0811cb1e8c250312bbd034fc0e03c2aa8ba3f60b7eafa9cc2a46cfb30⟩)))
  (.fork 393256865160235 412042564188765
  (.fork 393256865160235 403977201413585
  (.leaf ⟨393256865160235, 397546914160235, 31, 0x33e7c8cbc06e2ac860cc80bb043e0f3f0bdd941438e9c3b15c3b7eb1001355722a0eba0df7503becd9cd1053a6a5e285deea5de50fac9eb2f0118b4db68083d9d96e81ecc457be19b3d39288129eea20f057ce710ec812877a9f10634697cc0b3a3efc009edd79be0780e293e50298fb4f3017a5862b2005e5fbca011a9fed400a353ddcb002d1520a027a972542006f562810⟩)
  (.leaf ⟨397644086145415, 403977201413585, 31, 0x115588640c0a1efb575c47011ff163df4b480a05773de3d811940c39d8576f703132631a9f0f4bc9c1a7790f972dc7dc2ac8e6fd215a47568c41bf259f0c0897c31fdc2f549925e1f183051687536fdc9f15b13686240e34e5ece07cb80f02066c9d57890685d258b01422f4ce90303a2ea4424769582412166cbae406a84aa6b1169f1967013210301609ca05f4dc386d3f156⟩))
  (.fork 404387431542515 412042564188765
  (.leaf ⟨404387431542515, 408023650798765, 31, 0x153d935830757bf0b4c10483a8e20a37c0e9640bd0451ba1a42d1dce81b72126870a9b0355c00070f4a7a01381e6b4c04955e8980286d3a9104a201fc97076e1f5bb8c7446d0a707277d59dc2d7d4aa1706829f3ae850ce222d80f6b60d66c541782e381844125d5c63e1bccec05bf5414dc2626c557d0100de62341c584f56214f5333178170bdc623025bf61a6c0380f8a33⟩)
  (.leaf ⟨408217361750235, 412042564188765, 31, 0x1eccf6e8d0805d5c2200af6625cb088a28a7cc270783d9b016d8b71a81ffb2492b07dcd30c6c61bdb53af00708989cc0273ec3430512feb4b03ffff5e3f0692c7b4b02cae8a76b00bb394d6842d4493740acac811e04190cba210ce8b9911c0586705470641a134f807e74f2470f796323e44b2dcb0230d6a62d00809eb4d10629290add64d8d57a9870a1d75df883c6af22a8⟩))))
  (.fork 412191418357485 449024242333335
  (.fork 412191418357485 430201066698765
  (.fork 412191418357485 422713517313585
  (.leaf ⟨412191418357485, 416689345566485, 31, 0x21750dc8c0a04168498330039f2a0dfc017a0c1716bf4ff0916b2555450b6cd8960b39f47d780d8e37c8a02b94c514c4e325a6510538ba033000e66a6b724b20d6cfc4a238af760382b746b81fa742f5100c2036fe840ba5759b0170558fb81835bc2fb122029f2645d0aa17f90d8fdfe5b85017abca6112aec553413936cdd71ba405b74434d726497420fd0c478058772e2a⟩)
  (.leaf ⟨416742746967665, 422713517313585, 31, 0xbee87f1610c46ec98b468e1e58fe0a288a2f843066c64d203cdfb09e82090be9d21197af92bc2662d17f032ed7ccbb00c5f301ac05244795204273a1b910d8a40b1395018f1257101afae4fc7142afd12085cbcd9d041fd49b5b0915eeb5a44b2ae408a0b7c5c15645b2ef68f4140400baac3e8c4b5be0ab6e2584013b37255b0f04a9fdb874b2b8dd101990df1341a5d2fa60⟩))
  (.fork 423066633686415 430201066698765
  (.leaf ⟨423066633686415, 425989494723585, 31, 0x2900ae6bd12a2d5e25429b31682818d9d6b55408623abe60e34e84d7836a23a18507bb31dd4039d5cf05b1897436370356333b7200d693a4001e2cc310000d693a400010f5d607177367aeac0003d689b0dd082bda02ef93f04d04b5d4e4dc46317d5c90310189ff8035a4e90005d37ac62006ded7f7800d693a400081f5288f02c21af5500e62349610de47b61540a946a07b⟩)
  (.leaf ⟨426082019357485, 430201066698765, 31, 0x411102e1b15ae7e20840df2365d812d7a65c7415825f4a50089e11ee429f1d6f4f02a7e412142b915a5a21763e81ddcbad91726107368823f827439356b008b1ef7ec54b5e91bf00968ab3ec11109ee9b05e7408e280202886d801338ed10c3e4f3f5cc087d422518c9969e09707153c613c7a4edcdf90363d388801d016332311df7763ac2e1268bbd04ef53a9b43bf02be2c⟩)))
  (.fork 430679566766665 449024242333335
  (.fork 430679566766665 438904984367485
  (.leaf ⟨430679566766665, 433776255967665, 31, 0xb4362200797a4847419e1e95e300a9e2b0e8696db1f2f00d693a4001e2cc310000d693a4002196bf13c00931cdd200c0fa8c6006aace88d41b5c9def72160f77acc080d1233c06aaa4023c08b8af33904dd9b54e4035a4e90005f690a3d406528080b00d693a4002939d332102606c2ea80ab34d5f601bc2ca1885b470dfd20bf0785db10ea0356ce0994ea9668640cf9ed2⟩)
  (.leaf ⟨433819335723585, 438904984367485, 31, 0x21e29811c08df87f1600a570c71b0666f6f85816453cab306b80d663c326f892a70a4db62d44284566c7f0053507c301f30ecec903f93a1c645add12a1302ee30d59081653d7e306ca51089c08bf84291675b8742280e9b8124128f82fdee411209840a00e42dd7fc11685e12e004284677c40b08c4ba0b15b0910c1fb9bde335cce2c490021f8863730767cc6fbc5541df2bc⟩))
  (.fork 438960759942335 449024242333335
  (.leaf ⟨438960759942335, 443138978942335, 31, 0x180e186861b2c4ce20c5b03a2e9e0c02d7f628124f67d480be3b9335448002984d0a3232d5fc0847d87cb032f135704d3f121497068f7bede0659c05e861a3bc167903dfd7f2b9136551e1902dd30d6a00322d87da02e2f659a002160461500703c1aca1c42bfe87409d23b6a9176c127cf008447d5c2014e4820ac59dfba2f300af85e42c009205eaf046c3ff50027e5c8002⟩)
  (.leaf ⟨443237850413585, 449024242333335, 31, 0x26619c0b50c2fc6f0c843fe7a6e71fb2c82430355c5d7261b84194e1c442ddf3833b3e026144313e882a60674bc2a580abe076c80488808638f1db0fea41a594819b03675669d80d229b10841065c79a71c4a6553f43ffeaa1b90534b229344b924354b109cd3d0e01428138af15e21d30ec09504ad0221c2f4db5030595c92f08dc066f2806f71b5e604112462588372a634f⟩))))))
  (.fork 449186975343515 604899905632515
  (.fork 449186975343515 526191410750235
  (.fork 449186975343515 489188290364585
  (.fork 449186975343515 472052040542515
  (.fork 449186975343515 460395786676665
  (.leaf ⟨449186975343515, 454533619042335, 31, 0x6778319109f050a48403346f84c112d81200c6efb4fd4d0d1f32a0244391900811e25f2544818f7ad42d05c6df3ad81de4644ef0c7175c83815082c813099e6dd0242d16df27401b2fc3b0879cfb1adf22d54c1e7010144250301005f9d143666eaf0a4637f153d81b7ec979501e2f1fbd832616339c3ce0d499e499ef1e9b0091201c8d40be01a22311c247cac4404fed5a2⟩)
  (.leaf ⟨454638917145415, 460395786676665, 31, 0x78f521e60520bc639c780ec14e7021604615001d0c19db3291adf64c8e6eae1a328cc02c798186eb731913587b47a446247ec9e1f554751f40fa75fd82133814e66c2967d5a970d4247029c1fe8055b6219cd42afc95011d4bb16526b69744edcc657400e4332f385ff45cce82725e9392c396dcdbd50ede73e33413589ba6c008ba8fba00775d81d90b20b1551c40207dc16⟩))
  (.fork 460506985839765 472052040542515
  (.leaf ⟨460506985839765, 465306399260235, 31, 0x339957cc0125beddf3849aa3900c0387577774114e54ebe059593348411fd17c8c03ad6c95706d0bcd7b42b8ee89608bd373c11409877240004433daa1c008bbcb480018a49715046ca16e3c404d61c502cf4301fb41cfeb3de90a0ec91b007c0144b6702287f0f1c03d29e25c13cc71df54be7aad25d0add9287f802362cd7512ae395e2c007890ea20ea5f22c440397935a4⟩)
  (.leaf ⟨465626880364585, 472052040542515, 31, 0x179d0238a1a934bad40388e18aa502e3e6cf101d474b4b526638d7be82011f38051ac8db861001ef2f2420d2459cf50728156b4911eb8fad8c0e1b53c2a001b0f9354588e90095029dd20a90714f8fac3012272c0cc1970a72bb3cd18b0ef96824ecc3005aac0c2e02eaafe72e14dc9955a01364e14d420a89b131c6275d18be1d75f92148a20040f9001fb68746c537e404c9⟩)))
  (.fork 472237596676665 489188290364585
  (.fork 472237596676665 482119478823585
  (.leaf ⟨472237596676665, 477375033301235, 31, 0x480fc45cc03b609b104484ca0a0511de9c4f2c809ad98940c66f55cd82877169c50cb9dcb96c20b7e4c280c2e6aaaf85bd4d4a5a0d3dfa8510418a6c84a0d7a8820d4558f018d507535090b85abea5e600dcccda52832697a18e0dccc2ffc014e99b0cf17d3d2775c26ed1a3ce0b849a2ef45eef636e001964bda3820c7615c01750929cdc090b2d1c20d05cc7a80d3c96638c⟩)
  (.leaf ⟨477578666766665, 482119478823585, 31, 0x13afb47b50a4ad5abb84042bf16204ee5fea18066437c4d05f994ae841a18275bd057b54de60044f0c86102719952bc3169ed86503dc2d7afc0ca5bfad9060b6592a436163dc540306ef811c0b497c883515af2beac1b847df7c1591b00e2c6fa1b58e002e56af93403f569a5001dfb0c314d5d5a4f7d09437a50340bcf143ab2ebbf5b45c0f9d135a72ad51bdf0040b8cf273⟩))
  (.fork 482325128249765 489188290364585
  (.leaf ⟨482325128249765, 485341565532515, 31, 0x16ac4c906184a579dbc1f42bfdb8005c5b886c392af436a0351fafcec2c8791f7e1b0d39cff40f53c43fd0148f4883400eeeb66a0f2527bd5c42ddb8cbb0ce2c4b6fc1291e2b44036041750c57df9f6b4019fa88b8c148f6fcb5085d4372300d145c2d0168c6660480e91810160ce05aaf7019f0e8ff80e73b6de4805c12be17016aeed58c11a7988e209691054b02f51b2da1⟩)
  (.leaf ⟨485366391798765, 489188290364585, 31, 0x35ec0f853c206f2b540dfb3a9f2016074c2e40a6dbb8df06913cbf5005b63195704ecf469bc261a2f63f087a7bc1b82462639e40659b492480144defd9017a249cd00e8ed95ed0c9923b5cc33fccdeb509e3ff11c8524a53a79026384898c20bfd491a21bafdedb059afb2459045a33c954424bff0110aeec74fac194168d8a28584f4a684f063458d0a83443b781075b6276⟩))))
  (.fork 489236087576665 526191410750235
  (.fork 489236087576665 509898155967665
  (.fork 489236087576665 499236087576665
  (.leaf ⟨489236087576665, 493818581642515, 31, 0x1700bd436044369df8800c692b14245827866410167d40f042fdef0906eb2dbfee0ed06defdc6f829edf30a8ea52bf817f79144704e73dd2602c5a3acad089640663008c23d42611645f382829615cdac0f19e4b65c0af49f27807efa73cac0aefe755c1a60a3fa702585b46ba31bffd221cd08f7f06b0641a134f874bd1077a0837083acc104c111fa04611a9088314fdef52⟩)
  (.leaf ⟨493903069457485, 499236087576665, 31, 0x1c903d4c60f7d8bb53c27aeb7914080cdb77a462a0511023654767978143c25e4209833d3c2c45edec63c12a6899a305a40f588a1c1c951450143cb797102632a4dd4073f7d05505fcf6b1f81553eea3d1bb59a8a44a880cee5e07c3e3199449471587f00e03e28cc207bb4cbe01931898bc6de43341e0989b155f42525fba8e184b6af9ec2bd1758380e8c004780d22d60d04⟩))
  (.fork 499920413188765 509898155967665
  (.leaf ⟨499920413188765, 504529570957665, 31, 0x10f6cb21a08ff2b5bc449471587f31e416d30c1cb81a7aa19dc8f949017f3dac7e01cfdf41541dc960ce612044201680cfcb6ca709bf46e1144ea86f8580b30ef58ac01975ac2701f403a1689a82a44511e664ca1a459dc0a10d18a81444083bd4c67b103f3bc3f600d8ad1b700b2a72c54c1c903d4c6164be0fc283c434ec6204152c9f340bd229cfb10386d900c47bef5c4a⟩)
  (.leaf ⟨504658888823585, 509898155967665, 31, 0x5085c9fb8065490a36c25f28ad320bac25aa6c984f5ddec09616d1ae869828fe9c1bca4511c81a77584e41807d82c7022590198c0ffdcc8514690b4773a144a0f13a432c2f8d0c0805497b08027f902e10d7fd98ce40c0f10fe52f433620344787c78d116b87c4b5c65d163df3045e82f0e81f50f6729001d936cec3570988371c7dd177e02490ad9e109af04d8a8330d140d3⟩)))
  (.fork 510072019357485 526191410750235
  (.fork 510072019357485 517547850413585
  (.leaf ⟨510072019357485, 513763419823585, 31, 0x174b9b7e80da065dd70b69203c2200dac53fc0828f3063d115b62ca3c0cdcc87ea16e3328c9c116d2417f083ddaafd0035d5b14f0446842f480144defd9027d7f3d3c0c6daf899024a5af57c40260c99d0e738042b805b6319570a8d2065b00dfb3a9f20af5d6e6c417cacd12907e903e19815a11467d1940b5afe412979951f00d7b03e1464eea67662312665f1422561cba6⟩)
  (.leaf ⟨513956806954585, 517547850413585, 31, 0x3cf7953710fe401d6a419f0e8ff80ce05aaf700e9181016168c6660480d145c2d0085d43723012b0d0a5f0077a7c9582e7ac32cd060198433817dd1d5fc00121aa9480d389b2f111873d640c4a41dc182024ae2e77c3217ad9281591fb4fe82540be4000b21e47df80d47ebf3b2d27c619a806696844205ab132418093f9e0410ea0b1c5504f063458d0b7863040444b644717⟩))
  (.fork 517667399260235 526191410750235
  (.leaf ⟨517667399260235, 522082111176415, 31, 0x1958b9bd31088e4b2ac12e4a3c7704f141d458745a2452b13629925a8250de940d3852746a480f84c66a60e8b3aa95030407c6f300514cfd0071cb3e3071d005f88b41a1db7304192d8697e452967b4810a76c82e880384c7828113bb983584aa108bd30d1521d6d817e652ba101990df13453fc3ebe80a4ad5abb813afb47b5030248a6e03b2ecaae901591529e402c8a1d68⟩)
  (.leaf ⟨522102924656485, 526191410750235, 31, 0x347f1416b0ab40d71b04c1ca70bf0c9a5e863837333694a029fd27c1c6d8c9e38706583e1ef468a48bf3512bf82898824be4f8b8026353b22806ac4bc0216f535296851718f6e60cb9dcb96c2877169c50f568308dc6e9ee84a109dede8234263cb1c300180896e602a227ed4b03133333cc0851820d800e26b4d5c0d1fa3c51006e20bfc0d4a493aae09064cc48011cbccac2⟩)))))
  (.fork 526242914656485 604899905632515
  (.fork 526242914656485 567419529042335
  (.fork 526242914656485 548525871750235
  (.fork 526242914656485 538130570957665
  (.leaf ⟨526242914656485, 532360204556485, 31, 0x6052d52de0452992f40186379d5849c4a85b700b68b13892d668568ec8f4a01db10a86f4903017e599f3707fbffefbc0f9bfe5062e8be55ab03491673d4007bcbc9088b35619892cb45da18404040ab4e02e3e6cf104c12bbee6181870c5100e03ca955114800c39c359de99b918b76941303b4dd79872ecb02b56400c95216007485662dc18e32408a0b9eb0cb3441cfb762a⟩)
  (.leaf ⟨532485477867665, 538130570957665, 31, 0x96dcbfeb9264501a7e835273967d061e51665403373cd9307e7887188012b353821da2b2d3486ce80adf702e15b59101a946348f1b2ebbc2ec19da9514b111dc876383a06e1e77064dda917c288333a3a11efc5d9203741bd23116f60cd6a429e615c47026cd081e4071bc5c0f2cf3cc8cac17e45fe0d2880103e404133172270ca31ca0c8e73098b7e057144f270511232da0⟩))
  (.fork 538244303323335 548525871750235
  (.leaf ⟨538244303323335, 543538959457485, 31, 0x2e2fac8a40ed05f45f42b8ff3a9a070c3f52b06a42536131f963dc3d01d516ecc607f7c2b2700fafda03903e9d7f60869696d81502f6309fa80812ed47e2e634cb2c413348c13f1e9c81064807f16b40452e14eeba00225f00da02c28e8dd00a28d322f1e03b0539c49169e58709ac19188013e7644f1001e243a8878655c6fe085799e5889d1c458fb14c11968c408a1fc3c7⟩)
  (.leaf ⟨543777686676665, 548525871750235, 31, 0x5ce4eb0a00094a1ed40010a8d7e40e5776f9ad134130195007dfd17a433e2d0136099e6dd02415082c8131fef5967801c2e20c0731760640b00e9fea16906aeb70f28380395acd070f377ad82e29725e701977504a413632d93f0b8e316ac81c607c1b802b661973074191b3360561cfe55024e0e88f02486666fd418a4c77471077fe1b04702d07dec108d3a00f8005ae065f⟩)))
  (.fork 548721327145415 567419529042335
  (.fork 548721327145415 559038754032335
  (.leaf ⟨548721327145415, 554532740260235, 31, 0x1065c79a7082ce7bc54b3b1545503b234494d4054dfd96f04888086381cbc3c04d01f52f0444b2836dcc521727e5da45dc6f05e00e981f9fcc5d2314c820d2715dc7c0c78c22fe0f61b9ba041dd4653c80e134837081d6614d5609502f9000175eafa1a0f3e054dcc0357d822f1dcc501c2439f37fc56025c8bb4d43d01243b0066212f1d42703dd3a93fb83619b093e2cfbd3⟩)
  (.leaf ⟨554675477867665, 559038754032335, 31, 0x659c05e860ff1741618872cf3b870a835e2ad0010062b0c044ca5db3803060dadd1b70b9cbbc71e9ac7a70c3569cca896df2f3f71ae102c6686516635460a99cd46c02038c4a0b0ccbda57340a5ca4e78027454b49430766618f0a2a3bc0041eecea42b05af222c9036071559b06e6799da80d6a3252402101e7468112ebca90093953fcc47b7e66220025ed19c843281c9ff5⟩))
  (.fork 559143193045415 567419529042335
  (.leaf ⟨559143193045415, 563704097576665, 31, 0x17149a3811022fe10a441b294422720594f5f8c06b2f6f4601417318785add12a13008ecebb440da9ad848081f8bb754672e3bfd709eb1cef340ff14e8620e5ea348fc127023deb0472e4f04821e29811c01610ece5448d9b8f9a0024817abc02be1790b05d7abe868955494757036a69f1b40ab0b623e1eb74ec3180f5bd331e1a23753ea00090d6eec22c07bf0c44206f1068⟩)
  (.leaf ⟨563780516632515, 567419529042335, 31, 0x80d1233c1fc805868c21c065c0706aace88d40c0fa8c6000931cdd201c7fccfbd0145bc85fc035a4e900078b30c400035a4e900069c8bc1740934b352d1171b3e69402a78ac3a0ea2dd292c63b783f394edd6cb76c09452a611125b34a7e805e0d550f07b1f8fab48cc10c730044a1f665c0149f217600e42dd7fc11209840a06d9513cb017e51212015c183d9a837d87020c⟩))))
  (.fork 567477935650235 604899905632515
  (.fork 567477935650235 584112924656485
  (.fork 567477935650235 575765766666665
  (.leaf ⟨567477935650235, 571520455566485, 31, 0x7f529a5c1af390656808d719d631aef17149013936cdd7071f9a5710624a4612f056097d2941740418d505a8623db02b6f054b400ba34855c53d1266ca104440b86c96d2d32f71fdede53842653aa59a06af4f44acade464e520b504e644418bd59e4018c27e05044324a7fff0a4e74cc84035a4e9000194a0202c17da428f500d693a40008f2fa18904cf089ba404e879759⟩)
  (.leaf ⟨571630644839765, 575765766666665, 31, 0x35a4e900078b30c400035a4e9001db5da9924156a74c230b7edcab641758be7640ec549fc201a79d99cd104d76fd103687900cf0b37f2b21829b31682812a2d5e2549b25ff27416a1a056241b09c4f1f02107ae9fc224ec5ac40500595400664d778f907153c613c434461a6f09ad61bdb418323762b2b1f404f9400c0216ba005099c078179d0238a1a934bad401b113c189⟩))
  (.fork 575796686676665 584112924656485
  (.leaf ⟨575796686676665, 579506774301235, 31, 0x10f9de98b0242b9ade83f492e45c0af4e157cc697b1dab915ea6aa25442ea3b029018c70af840e26fced10089675e24428a91e781a387963f8311bb262d2fba1fc5847add9c817022b8c2c303d23f2e190140992adc2189f2f4400d693a40006ded7f7805d37ac620035a4e9000310189ff85908d0f000b7ca727880106a266b0a71189a540d7da88d30000f5a26c5358390ca⟩)
  (.leaf ⟨579685154188765, 584112924656485, 31, 0x3af74302608586001fc1a10089d51abc0ff6b428105a126085d43723000817593504d8d2e4841a5d2fa6001990df1344b4851610091128a5540525c4e6c0f04a9fdb813b37255b03d9a458ec5160fa47702281244704a37571b21ab9408c203d0fdf2ce0c8bc557e814048cb820fdfd7d5d434440be4102c9ae300c661bf710f101afae4fd44d2bc86402d18d27cc362902c4e⟩)))
  (.fork 584171304556485 604899905632515
  (.fork 584171304556485 592089319823585
  (.leaf ⟨584171304556485, 586929664276415, 31, 0x291208de60010cbed883181fdd5d136d389b4c1974e0f3a024ccdbba809bad60d804ecdc956c29762c789012d6b3ee804a4bcd080b394572b00a5cf52bc02348df4308b12707b30125665a1c20ab24d79102e95d66c0029a665f00b799d66c1fa742f510382b746b84a238af7624b20d6cfc00e66a6b70c0085bdcc3c32d048a0071631dcc0dd1903c40173d944f426d5146e7⟩)
  (.leaf ⟨587057154276415, 592089319823585, 31, 0x2a15b7d5b0cc3bcc044151ac445a019187a388175b1abc011cfe417a024c96e1e3179818eba402fbdfbbc4dba3335801104dcb0806df66c3605c90dfd3c01f9d3c91c190684d3e0e4a55a6386cbbebe9904611a9088314fdef52278c9fcd7065f3c796507dcd30c6c00c03692607cebb801405b62dc6a09c1e0f66c6c0352ed32597761bc838838e1781d96499a180a26fcb9a⟩))
  (.fork 592522250260235 604899905632515
  (.leaf ⟨592522250260235, 597575676666665, 31, 0xbda86af2008e43d39c44bec1867c00268997cc17df395020269f613f8d41b2be5900cdcf364c2f6592ff604cd38d304721d0739300e03e28cc096fd869b05c2f7188c1ead44c5a165b5a8cb4223cac0430c4aa4904080fa8ad312a1c1f5d6063ece478c00c0c3792017076f0720a92afdaa403328b36e091cc38e58bf6f543880feb41d9943246e4764167a1119b80b1ed3ec7⟩)
  (.leaf ⟨597665676666665, 604899905632515, 31, 0xe4de0f26c1cb613d5bc6537bb7f51f869daf641ff5582db02fa66dc10aa1b17a3212a621a45433e7c8cbc036cb977a076157bf5b17dc4500744859b2eb93cbb07a0a475da734100cc41951d007098580f0164f6d7dc16739e79e01f3435ea88b6be7d7b061f19464c09b081c40062ba2aedc72842f93d15933eac24068c5d004323a1838d4f03617f5011940c39d8701733ae0⟩))))))))
  (.fork 604998059457485 1227169612132335
  (.fork 604998059457485 919801410750235
  (.fork 604998059457485 763097164349765
  (.fork 604998059457485 683099334233335
  (.fork 604998059457485 646190838042335
  (.fork 604998059457485 625057380957665
  (.fork 604998059457485 615842619042335
  (.leaf ⟨604998059457485, 609386836967665, 31, 0x380f8a332191b1fa8c9d8fe1a6c0cada1c4602c220af5f04e73114cc4938b3a2d0466686e78db04ae38401163973841afc74fdf1792c31f7019f74c49b01adb16af017ac689861c05cceb80218711a0006a7915ae04644483950195a3f7b44ee2d5bca01e31dec700a63ed3cc00f32d82284161acc2007922f001c023c27a630861c4680023c56e98919ac7a1b5471f745df8⟩)
  (.leaf ⟨609896075343515, 615842619042335, 31, 0x3c99f3a6d010e28fb2c10cf40e010daf7097a4f40c90e0107e8b0ec886a6568b671cd10201442782dfcbf00df8dace05668c479305b1e31160768fe1de7206795426c7de5c011a2cd09398701ccdcff530645cbf23c14776bd210a20b08d240035c34882cc48dd158272af15e23aba4b225c043921ab5075b4e08540a01bd1ef01eea1695c42bbac0f51628de39a46505850b2⟩))
  (.fork 616127909357485 625057380957665
  (.leaf ⟨616127909357485, 620630644839765, 31, 0x54c5b02fb04c6ae53c48d223754e266b46a2941a1db73041a714c827877628457e121ceb63f83ff24944c0aedffcbe484f15f7cd016d4839d0152fb0e52009dff36ac13a5e8a6b055301fae02596d447f0103f2b97414be4b7210d811f65046eeb557d503137440782df21174f059956ac54120bba465100975c9d41fac70abe10c63670442e7ac32cd0bf8df9b283cc3fb84c⟩)
  (.leaf ⟨620868085343515, 625057380957665, 31, 0xb3f9a08923df373ad80974fc40b111a433e4428b29191a174f08e1b416dff3b940059ea370c660236be5011b194a7414b490f9217da08305837dc42b300af856bda437bf78a31052ca4cb542ad1096a4006e20bfc0cab639c890a72103c50160b18af3084669d5e8422392cab03a469c30016840cd790240990f045c0745b5e20132ab3940d41948c1074ee2773433dd12fb1⟩)))
  (.fork 625122017145415 646190838042335
  (.fork 625122017145415 636238460635415
  (.leaf ⟨625122017145415, 630289074735415, 31, 0x108c0982d04b3dcaf5c53b84dad80379bcd7c4062e034c71176fd186045488a982141c1746d4d8a445d06029f08b6543a4c9b24a067ae5ac6019ae48bd7107e0648842f9cabe452795b9d88026b36688f0fc3e02f70908f505d808d14a02345af00ed300db373ea845e8e5e01e03371784b84bb84086a0ae9a4d9e44b14d22e90cdc53bd9041b280851130524087c22c4d6a4e⟩)
  (.leaf ⟨630310056532515, 636238460635415, 31, 0x1f367b9d504b6747da824eb6e0b30676a5452c1c68d932b0625974cf012486387d17ff9a3d3401a0b7a422594aeea908d74fda96228e0c16bc526bc03c24108a1ad741dd9869b5058a54c00880f201d3326638e04dc453928bb004a7bd3e4447df9c4b038d79a82a0089a952bd14a0748c4c0f680e95a0e2b8a9c8809aabf3f722e23e1d7c4e23a45e6051d7fcc84159c3d397⟩))
  (.fork 636296836967665 646190838042335
  (.leaf ⟨636296836967665, 641119478823585, 31, 0x28d045a67032e82ea1406fbd8a522244a46690394532c750cae9bb3781485cab401404beaac40d95a92b83757eb2e040662d3de80ef4b4011001d61c2e3074471d95cc7528d9b82bf77a7e8c009ee78b008242578e83ba96d02904819f6ee410d878b341606232c6c7218dfc4516fe6360741a75e322815f0f9ada42dff5eeb60313f573583298d626b02abe1caa01b6a4982b⟩)
  (.leaf ⟨641189874343515, 646190838042335, 31, 0x7e842b180be6f2c8fc43fd771a50345539a8827dc23a9e0bcd77f7142a2eba9c70a6175e838301fb610a089a70bb60234dd81b50c2870b654e7261203003cfab39f04d515a2d0096869af784d6cf75fd091d8c697c1481de3580494e55894697129a2102229e22f41acb409962596b6deb04649254b502afeaddd0f76cb97410204bb51f85302bbc5308926e8fa082238b062⟩))))
  (.fork 646225128249765 683099334233335
  (.fork 646225128249765 665765766666665
  (.fork 646225128249765 657056667666665
  (.leaf ⟨646225128249765, 651484519042335, 31, 0xbb5b42c10030c380f48443892891356f0e97004aff347c02edb1dcb800706049402cde1f960a8f2b31550eef84443c289f3d1c005057fa134168200d7512ee3d5abc1cd4df8f935b7cb1b8820bce186102b27687f02159c4b38271d56f5d9603c836ea1217d8a7682d7cf26b505fb632e7c23945707d0ab308815c54f14398908d62b53d40fabcbe4317eac07ac0286d6a708⟩)
  (.leaf ⟨651671064349765, 657056667666665, 31, 0x43652915031426fc90204d499e50ee290c408035a4e900061418a28c05dc6085d00d693a400cc7db3983029d931b34170a2e416071681c21c5272b9ad10d0a7fc49000414f2590b264a01cc56a14c7580c574d9f0864052093e0749c0998c1ed60e0b3230974276c1293bd81c1cd7d997e80bba1b09c23a49662c8cc3d4a6f7054fbc97207f8390eb13c0f5220746198b41a2⟩))
  (.fork 657108508201235 665765766666665
  (.leaf ⟨657108508201235, 662017909357485, 31, 0xb41499d6114b9ff2e07ad5efd7d033bdabfb82c721574a0c510bd3c821e29811c149b9db130169e4a8b703237d5ef80d4a2611a03a8b9a98c1a41a000901d92a4b85021e8a51a02a66c68c81f77c257e216e35ef0c021a90d55227a3cb74c0f64bcabb4e95f250c41aca1c31c0edfc9b5101a1d948d1149039a93c035a4e900078b30c400035a4e90025d1276f5413725113a⟩)
  (.leaf ⟨662031919357485, 665765766666665, 31, 0x35a4e900034a7d8b9008309abde02348c88f8035a4e90006e273f42411602fcf329171e833003b776dd318d349d36813ae7c3691e90b7ea2401873e25c00d693a4000f6480e100438b887e008a10686e08bb8d705c24cedc38c14c102d73049f48bc43009aa8b17410d77152c3d1986cb5c38c85f0900f00cf083c0ef1052620569215898ae288431d065c46b16c08b70663c⟩)))
  (.fork 665796686676665 683099334233335
  (.fork 665796686676665 673710584443515
  (.leaf ⟨665796686676665, 669273462045415, 31, 0x1eaac40f901978671080e5b963ef00a15eee0c085fa74c220b8b65c6c1b29537cd0c7e7ced60947a39fa300de9889a44446f867808541a491821d43edb90f5ca36a184373fffb2020d0d82182bc8c889a062bed98343e8ec5a9c087019701c0380587f91081b2b68420ec4986c025ad9b44c035a4e900078b30c400035a4e90021e4ee355011bc0f1a4092dc33ba060d9b8238⟩)
  (.leaf ⟨669310228249765, 673710584443515, 31, 0x1a4bfe8730944537ba02ffc06d2501484f23a01d7344b5c29d0650f300eb6ad6e10d236d0e3826b586f6d060c8dd8ac865eeb0ae034ed395b820d05ab9009db49b39807d74dee31104b656c454bab5f36092afdacd40b664449b071fa9e90009743d22f057248746c08d719d6306994e5af0d844c9edd13b4a7c4ec3733604de0278c7a6a8076e603814461fd2f781f3bb87c4⟩))
  (.fork 674038978942335 683099334233335
  (.leaf ⟨674038978942335, 678157785443515, 31, 0x5fe7092d0d75e5364836128daf00dd355bfd013fd7d47f0923ec451056dfd3a05046704c8983ea111f3507b417668817c315b2d03d788ae40cf41fc6841c29a447b00d7da88d30ac11e7c1c2fde6320f05d0e8cc58056f31de30a47586a3c56882516b0954f56e709d0894bd10ca15f5264151e0876d085a61e588199bdf07a0bb8e860ac25cac442b0c6b8f26141f8aeffeb⟩)
  (.leaf ⟨678254028042335, 683099334233335, 31, 0x515c4b68001077022d85002bbd5108d9f1e0a8344225df51837987514be6a0e8dc07067691cc213e1b521015cb307601994d389b11293930ac1518e5ef204fbeb8bd808fd2e1bb306a8d6cac7f3ea2fd109aaaf2b8c3e77927a8083b74fe1494e852f2b047637f434332b941b120029096701674d60e20084e41de01f12c833d0f4ed296b406e9a21650dd70c39bc497eb5497⟩)))))
  (.fork 683264415264585 763097164349765
  (.fork 683264415264585 724073468457485
  (.fork 683264415264585 702117909357485
  (.fork 683264415264585 692620455566485
  (.leaf ⟨683264415264585, 687912064349765, 31, 0x34121fc5204fc72ccd813c57152e0861c468000a1494bcc03022fbf780f94a831024544b597408fb472f1029024a9901194f9715147ae881fc196d25edf02067aec843ec6963ca00ed19b82c8468b5ce70b4cd082dc11722e5060950d6da2c4593b93ec05e6d95508c60a6fa9703a45298c094c3ac7c41a7062da6849d6fa03317477a270872c9d1a3112c4d2aab836dcaef05⟩)
  (.leaf ⟨687970335723585, 692620455566485, 31, 0x2c189de800545863b1c80f349f7c1f102685dc5edd0ea3d1cf9c5c4840f005731600bef7eef01352f57cf00a9223614300a4c9ea0255b2f87c362b6813c030bc43e8c08cfed17004d6df840cf11260f3e1e277de2f027a739e97002797fe2c634f475ae0c0c94b708226371dbd08105ee7b8337150c841f79a539d826aa72dbe07fe13e0e037c95e46000c666a3f458526ef05⟩))
  (.fork 692793444467485 702117909357485
  (.leaf ⟨692793444467485, 696675676666665, 31, 0x3b9aca000861c468009661280c40dc306be681409fa784040aaa255c3c1db88c70343394d88147a2c69e001e12fcc0230cf138d06c4217cbc52c0280b72d5c062f3c2d7ba30d40190ffafd0b5e675050028dde8cd01feb5716a026644763401f450c280c4fef9e04404502c0f0a2cb148408188ec6050200018b642991e695a0c5b04766c102b545eb029a8710bc3246e4764⟩)
  (.leaf ⟨696765676666665, 702117909357485, 31, 0x2c030d02a343bf823d04e81ff0f0029ed25a9825cef43b422530c680c1271730830fcb3324a00080f995201e6e1f02c82db05f8307bf1267b818d0e424c01c6e81ba0027a1ebe6062ba2aedc66faf7d9e1a18a3dab01b0ba0ae0097ef691d84fe498420065ce0d8502d7f9dcb8272a0e86f8139cc4533060a36f0b4310fd7e0018e10d6e083aa4c13f90861c468012dbf9ea00⟩)))
  (.fork 702132432333335 724073468457485
  (.fork 702132432333335 711277664188765
  (.leaf ⟨702132432333335, 706339723349765, 31, 0x400360339025c5630f014c0f74250f5bcd23883a3476d1a0861c4680004e96c00f0096dabaec10e1cd66216d9af88481dc888b650379e3e0c80741e3c45032470b9b858023f99e13468f4768886efd5a309502f90009043fea1c09b4014d24117cdcaa9009799d01c0d20c314f1c8af8a8282224f68ce00738d505c13ceedadd143502ef8859527a23c3196bb30b02f9949598⟩)
  (.leaf ⟨706474622132335, 711277664188765, 31, 0x2acaf9f700782c2bf82235efcb442a3b5023804338a9170075a9cdec41f4bc616225760873838c8703770c270ba85c086d13e2a13d901dc30174b3dd2e21fd8abd483df5c21b801382fea00a097510ce01da8d8a700c328e297018fb937b05952feca10ad36599a0aaf78985a07d556b3002e53e14b10e8ff89db40adddb5c502e1dfd54087c39c4660861c4680025a54fb79⟩))
  (.fork 711387201413585 724073468457485
  (.leaf ⟨711387201413585, 717755931057665, 31, 0x4ed293ebf2fe119fe88000c2aab500b2ee8cf40a7af500531d2abb7cc7b87bae570e71c3d348159a67cf2009ef678881b6a1e3660e4267c8c000904ce4c010e28fb2c2456e1a9113e9f3627021ff612941edd83fbe04d8d3f18c1c90b08c682a329c9cb227acb7c20a171b6c630a39930d148c45012410803b7e9dc1ae6b8ece00685e07c897c5de8d4150622b089367eba9bb⟩)
  (.leaf ⟨718030243233335, 724073468457485, 31, 0x4688e3aa40df03bea6013c0c646d193214276067eb3e26512111ad4e891ce200fc1d43d8ef5405a7a9a6517ebfefff0801c10ec9184d86d6d875d0cdea10057e07fcc0a81db5cf05431da70c1ed09c5ee2813e5e1b800e29bd531fabc614c84ad5fc6af019ab185fc208190f3212920b1e9449396dbcb058eabf8c01a8f520ef233782510479101d16f293faef188205199356⟩))))
  (.fork 724366349201235 763097164349765
  (.fork 724366349201235 746032776313585
  (.fork 724366349201235 733818695443515
  (.leaf ⟨724366349201235, 728851780364585, 31, 0x27f2cfe4e05bf0d91ec167e799a402611dc82c1e1fb7afd08d0efae9c300ee48ed115580334c2d291a3d2022431ad4464cce61a3021c7e30249af337c7906e86b43d0374b5a0cd08d14a02340c3160a99028dfdb7181234f664e08785742185cc657efe4afac9c3fcaa47023950074a7d0f46a236f9fe0a8e87a2e00eab1f3770814aa274c23f90995b1323a789dc09edca2e9⟩)
  (.leaf ⟨728973594723585, 733818695443515, 31, 0x306feb9cd19de1e6eb0d8a0956130b394c2bbc096bf231103f9654d2875d8faa9d08c14a7c240746c6aa702c5af34b815cf88f27150a185904a71cf8b60009b40aee88fe91dfc3047b2a70243fe32022b085de5ab7c69b2380d8009d1c5b100c2b3c89f0a848f1ae0185d046ab154ea84fa431743a6da02063fced01e91bd72f05f90fc220d386865940f632e48f80330d2d72⟩))
  (.fork 733945564276415 746032776313585
  (.leaf ⟨733945564276415, 738914419823585, 31, 0x1ae81be3063ed533b4529fb064a037ae95af4cdd5128672b388205742091a6b9a1d3a912a103ef8bb47200498073f4476dd35790890c48d244135ab9f00481afd5d465bdaaac10a2f6f7440180c9b23c10c8904bb4247a88f6c01bc4f668c5ec59bb56002af1da8414d9b6ae712d6070eb88756164670840fbba9c2246e424209ae21c86831bdfc1e217b4e7f6145bf270168⟩)
  (.leaf ⟨739137712132335, 746032776313585, 31, 0x64b05ada3023b501ac8dd6755e9801a8557de019b4ed31201eac016cc3fa26d0f9047b04569458734df6e04478823d4859f6edff1ed499161c3d7985af3028fe586f14d559632a02a57755e01f555acc00cc07b57cc6b146f77302beaf6decc2491d0a10c23df71a40dd4bc0a91d13b3bee40467b25be0485e8ad140c797430a155d311b1467649e809437b0073a10ebf427fb⟩)))
  (.fork 746190838042335 763097164349765
  (.fork 746190838042335 754760792686415
  (.leaf ⟨746190838042335, 750208947954585, 31, 0xd35609e707c458923c152dd51d7065a3ae4a847ba3417014207af114360968d6907daecb26c18afba7be07d01a9368103c6468508e12c0c900d9286dae0856712ce07158e5e6d0a38ef049c870974a2a19a56724c4198dfaa340619bfde2c17ac7a79008a30305cc28d446e8614334f30681cd10983d14831785948449d7c300aebfd1a741101c94e0114d730e3412f70daf5⟩)
  (.leaf ⟨750301491798765, 754760792686415, 31, 0xf2334601195fee08808ab56ea30395624ff80ec18236413c56f50bc026aef4401489d9f1281601b8cf805a42fe99c50a1f5a892ee9c76cb8574802d013421b85e783c69f580a0bd8528cc4503f00ca0067598b9dc035ec0f851a86dbe7ac29307e02a1e742218a8154293e2f0d67162b84248aac4cb0b3b367f680008528270ca87d3bd8006330c3101ef136d344e5ce9de2⟩))
  (.fork 754784879288765 763097164349765
  (.leaf ⟨754784879288765, 758257030542515, 31, 0xdcd7b9ff001ab478c4048bc342106d653139418b1ef3b80a45626dcc1d94ee172115fdbb2ec41467b00702695d53cc1e3f1e796097c06a6a82057f9fa20f2fcbffdc1086ee83912bdd9b774266d1ba470ce02558cc2299bc52826c9e386c00b2ad78cc058405f2f413f1ab3e5116c37bc206af8c2e0500d693a4000cc9a79650ef9c0d09000a2066ba0c574d9f087740dbe36⟩)
  (.leaf ⟨758357011176415, 763097164349765, 31, 0x3b0a98d22163aa4c0044977b3f1321caa65d9c283e3497f014e064100bdf009bba2259e138b00586d552b09ebe860304526a588708a7a143d4302b7ca7f0d7688b28c01dc1646010b9c87980277f6416c04083601e436e8374d40883f3aa4458c1657d80687bc60200f7c15e24061a38f6cc040e22a8d1f964702b822ff2e19819f7160d3813f759069168693284825fc6fde3⟩))))))
  (.fork 763126377867665 919801410750235
  (.fork 763126377867665 841746455532515
  (.fork 763126377867665 802232988823585
  (.fork 763126377867665 784780521176415
  (.fork 763126377867665 773411684443515
  (.leaf ⟨763126377867665, 767649903423335, 31, 0xa4688b0c1ba81fcc214afd32c2a12dc16c80830c881718caf79c088c93d4a650a10db29c00d573b8a604f78c3178160e24325033c76d9186ff0e48be020c26af785f68c410100d693a40054cd1ae791246cedddc0a97af4f301673b931ca129bc45605458868440cd04e0ef00d693a40028e8698760320cf4e30bc6ae5769053fcb143806c85a1af04fb8497c0c5b4357c1⟩)
  (.leaf ⟨767808901798765, 773411684443515, 31, 0x177654d2f8004f822ac059bdcab1d039370bdb02c7e9fe680704443ef435f1928eb10dc8572c80064605720c43cdbf2003c5778170553de319008164ba942f73d38f6817b09ce2b154face4e82f04f5b2304fa68f46c0106c49c103e322b5fc2a2430b46030dd7695480f24740a01e240bff8ef5ec235a05d23975d88dc7fc760000b42af30e4442b9751858f633d01a95d9b9a⟩))
  (.fork 773432017145415 784780521176415
  (.leaf ⟨773432017145415, 778157785443515, 31, 0x5fe7092d1afa88a208177eb6bad0cf3076318248fb11440c388ad8bc25fda83d61894524ea80cbc3975302a32afabc2d08dc7aa0fa0b314088284cd6f41af08e20a04c7c2396d0eaea5228000870dd8b009272715c7595ace552232fc951441568837609690925c81e0846e621b780898e465ce2f1f50cc4c3ade83e83754c701be7c39d012fb70a0b0692ffa1cc4d7a40e5f⟩)
  (.leaf ⟨778483090642515, 784780521176415, 31, 0x991c729f610395570dc33147589a0266447634296205797084f889b98518baf34b06f9810aec2f2d467f3039774e8a8591a920d90023ca321c316c11d9b1efd7cd745840ca090e022ab682a44b09b60fb0a8bff31cc2f8dcdeaa035ecbe918c32a4ce5a1880b00bc41de3523020af6f8e1249f53e46a4075b4e0854a539308a50eb34ef9a80c135597804fd60efa0abeaf14bb⟩)))
  (.fork 785307155967665 802232988823585
  (.fork 785307155967665 793623047954585
  (.leaf ⟨785307155967665, 789481706954585, 31, 0x35004785d0c0c94b708080fd8243049a4affd03018a691e0ae124e36821be65e6803ee6d7fb40c06977a630665e536423c6a5c571fa9cf556c27b73c8640506879c580d6cf32ea1a62413c240d9f9cb0403dc49a2a085306c150087d5a97ec059e3840206fa3657f813e60b1bb10209457b48d6ce798d08ecf7cd103a31f93f1139880949406ab7150f1178cb35a0232490e06⟩)
  (.leaf ⟨789571674301235, 793623047954585, 31, 0x68a842b8a0df1cb835c0d0a0664b0ba301e1841481505490640dfef1c6bf45a77d02c55afa2c0bed6fbbe1a1405363406e14be05093bae60b403f046ebc01ae923abc316c11d9b232115ab981409086751d39ece1241478166e60953cb1a8436cfdd27e014d710c40269a86551075aa565c0b3cf41a4508342483081a92e01a3138021834c6f4380d30004c97335c0b98ae9b1⟩))
  (.fork 793707510711235 802232988823585
  (.leaf ⟨793707510711235, 798098049364585, 31, 0x2ffd56bfa0b26592fd482fa9ee44048f2bcb0c773acc46e00c97e94bc15bd5239401b8161e4c4a56f0f440365713bb81b3c9d1870668f9aeb4218711a00074f1b061c55bc731ee071493a594125b94fd2073917f0506f347c1400861c468007ce57309b051c1e08201f4f29ac0009b0320947598fdfb012e5e1e8387552c55ce089436357c6774851ef175cb5c9580c664d39f⟩)
  (.leaf ⟨798286786676665, 802232988823585, 31, 0x2aded547202caa0fd941fab47b6f082223e3106a23d2ddf0304231e8c58f40aa8f0eda5c342c11f868ce204f5a2db4834b512252028cb4f4e03748c84290a4f5ffdbc2597c9cd905791e4ecc54ce42a2201b74e8ebc6719383491027b8b6b8ba1f0b6760001d4e94c63b454c0f010841ec3c3966c96c4053006153c18bf857690380f2a9008ea46f77e03ba18841404b46242e⟩))))
  (.fork 802265444333515 841746455532515
  (.fork 802265444333515 823014419823585
  (.fork 802265444333515 812265444333515
  (.leaf ⟨802265444333515, 806191025656485, 31, 0x120fce305148c0af41c1bb91cc8c03fcc37b540bcc4133605f9a503c81145f47a0184d3a55100d6f0d1eb05f0b9015c0605a4b0e11326bb7285fd4ab5e52aaa158144172451fb20861c4680001e652fe31dd33bd3649ab0afafa0676eb2928218711a0003df41ff5c66639ef630db1bf1f6068fac1e4a05d589bda808e7c3f5d01ab390ecc0c1579e840322b2788038acf1c54⟩)
  (.leaf ⟨806697904723585, 812265444333515, 31, 0x372f9d5c70aa92cdc8441324a7e5338ac256600355c9d9b080e57632c0e52c2096096f22d29020edd3f85218d3e5f98795839a7a1c2cbf5a3c097d371fa0173fd2e505d5f8558605589c96e4086d13e2a0c79695ae852d9b560c2b2f25cbf86d418804b098dcb4c101488d201b01df8af9a4644645ebb0285805bb03e93f38f7198e3903d03804c06520448ad0c88f84b66014⟩))
  (.fork 812318223686415 823014419823585
  (.leaf ⟨812318223686415, 817575406632515, 31, 0xcb16d54ce207bb8def40e816fde41160ff7fc8496fa159303a31102786a3bbddc90275a802681b6a1e3660e4267c8c087567949223b9a5f4f84f8a0a8fc0931a128e47866848370594dda4b835b57d4a200004d9eb405e09d06a247772a04c0e55ad934098f24cb18218711a0008fdd3a1c80da23b211023fd1cd881887ca69e35e98c33e456196dd070861c4680005a98d214⟩)
  (.leaf ⟨817607510711235, 823014419823585, 31, 0xa3ff8d86c029299ac487ab70d63a0ce3b1af9010b2aed3e1e11be5e208479b93d11d74337a844dbb1a37800babd3ca007b7d5bec0b7d8790143126fcdf807a42c17200a025779013350aa9f40fffe14ab0498e5936c4e43e6d8e0cf61fa1503531703c30545af0f880f6637079054ff6ef1024935af8e00f43d11945757766fc388b6dda9c78ab24a030d7c64a3acad908e303⟩)))
  (.fork 823051746967665 841746455532515
  (.fork 823051746967665 834446931057665
  (.leaf ⟨823051746967665, 828860792686415, 31, 0x7dd1d8fdf064dca9c3471fa4881e0f4ee7176c0890c6b5130a001b48084c64ffe2080adb37242b8c43f6205012303cc32999d6ae0e33003a5c12964f39e002af1da84b82e9047f1cef25b2000fb5dc51d33e63b4a9c0d0d1a9b50a784b415c0b0594a085800c4dfd062cfb11a7013eb85d280eb890e11026eb5836019cb44b8a0861c46800113708af004f210259c71cf54283⟩)
  (.leaf ⟨829063468457485, 834446931057665, 31, 0xb19757ea60e1c77e884db063fdc522cdd625940a4b624620493d5bd54294bc71e20b5122462c0b3035f1a2e2df01b28834c499330279aae410217397bd92019ed550830560fa210dd30333901954026500cdda6c86c5ad807d7e0642e5652809146f36301bd1b84103ea97d9be19666bd1b8885cef5b7015ce9bef40529608e619e97c623c28981f5d101f791aef817643e4a4⟩))
  (.fork 834580456566485 841746455532515
  (.leaf ⟨834580456566485, 838067223686415, 31, 0x2682e1e7e01b3d5262c697c7724b0196bdea181c31146ed003da872fc44a50ce090298a303d0467452721058692871c09f33042708a7e0f82406068026c1e8a0c7f64398495cb9002af1da84047da991715ac0ea0080f4dcec3c0d0f44c9f07370be88e059ec6a6b428e6a43f3083540691c017b621191cf5521d10803d7bf8a033a24eb80083c476960dc27ed7a011f56fe74⟩)
  (.leaf ⟨838500921057665, 841746455532515, 31, 0x3dd585c8d06f052ec4c8c403b85715f491d9ec435251981040c1de8d82c8fbd27802bfddd88c1a331a65d05adf567c47df2f90ab01a7e0b8c419dc4f675003d731788240b0c072013057db806e7ffb06e01b15b0fe01d9710bee1712d1a2d01a7fd15a600802646a40bfde7b3811bad1ad500049ddc36038b9a21a85172a65b809bd852dcc00a26ce4701affbdee00a624eff9⟩)))))
  (.fork 841838219635415 919801410750235
  (.fork 841838219635415 882281287867665
  (.fork 841838219635415 858754443333515
  (.fork 841838219635415 849564674349765
  (.leaf ⟨841838219635415, 845863462045415, 31, 0x18e318823030971546000946be6705abde7bcc32a14b8450f6e1fe684c41a8be1c0380ff23c05f2fd8bae04478823d41e10eb4820814433b1c3cae0d189001388977018e3188230fc4c448041851e2c160bd58e5bf0286d6a70852f9c8a13811456819d07d556b3000747a385800005507582a8da865d010bb760883ac9ef7570b51bbf5884f97edde40a4a59c9a415ae880f4⟩)
  (.leaf ⟨845970656766665, 849564674349765, 31, 0x49f78cf0d15b040d178219f342ae00e862854810145a3850fa880fa880908ff9600e5060412821c7218de0248f3669c88b94913502a86651d40412458880c0904198011b3e7f1501e5d9fd5831d1953da14a7e182381ceff22840ff4510134411ad87f609588795ec2540be40000e06319f04c72efd330f0501c03c2299bc5280496557b1c3ecffa6bc08e3350cd047d62ab61⟩))
  (.fork 850032765160235 858754443333515
  (.leaf ⟨850032765160235, 854238617313585, 31, 0x11c74e0a101fdeee3902138036b404cdc490100da8f38b9070a8f94480a41f4c9308a1cac5d46a165334902146de6104b25a90f60ee001ea682d39f1c201c871f62500578042a1065846793cbba96248703a286aacc327785074048c050038036b6a5ec2c4e9b18ec74e3a16460081c58554adb93e51e00157d528460883139f0af6206204197d53bd50d0fcdd998002d81bbe⟩)
  (.leaf ⟨854334686650235, 858754443333515, 31, 0x729a7dc850cf763de1c12d4edb700b875744d839d6b29e300f9069c40765e43d500c824ffc701447d7b2b0d78c12ffc03a9d1f091f07b8a8c02d95bd1800a1a89c73c4064698aa254bc4c7b42ac12fc470cbf68884828f4cdf5621ed34f6dc035a4e90008cfad839c31b9e357c2169078e303bdb3517e02db035f681adeefde4006a504b70127cf23dd0659ad84282f56a74ba⟩)))
  (.fork 858794193045415 882281287867665
  (.fork 858794193045415 869116998201235
  (.leaf ⟨858794193045415, 864534333333515, 31, 0x4b64aca817d07ca53ce2d4a5e2102a4785678236cc8a4801690587d49211755e60449c40aa47c1e844ac04646700f00125b0c8b1cd81eb9100e83a4fa819c50f00f0afc86b5f013aff71cbc28d55cb59177e871ae44857785f922da4ed1e041fe2165f03a0017e64254a5b3be00f576ba388c78ad33d0861c4680003b9aca00014ca1690c6bfa9dde21d8f4d2234590d84418⟩)
  (.leaf ⟨864616761711235, 869116998201235, 31, 0x61183a9ac097deca6208a26e12410162071a8054952e09422d59b07d82bde8aaff00ec9e39904d412066100a1e99c8c9a7b589450d5333077c4228971692d35d053541b073fcf60a4b8b05e4044579c8d0218dda4606d6d7a502012690f450479902c7204502485c0035a4e9000bf84ec3141302ad5d5047a4c9f7c491b3b77702a5ebd3cc2aa5cc2020976e84840379041bff⟩))
  (.fork 869177293045415 882281287867665
  (.leaf ⟨869177293045415, 876449096576665, 31, 0x82f9d74af10762786e48947e16bc05d489711c1fe110d0324a8898d748924758d71d81e6d228305ea8c4c0c36dcc6685aa09907010b0710da403ccc6e653d16ac4e20c45efe2a6047ab4eab488ddecd200dfe51bd4c698c1374a23ed05eda85a1de316c098df1976c17b09ce2b0123bc0218483e2069e021c68c85889dd7751902b188e79c7db526a21011ef8e7e8f29ab454c⟩)
  (.leaf ⟨876482174735415, 882281287867665, 31, 0x1723fbc7aa05210825842884dcf8f30ca933968ed02118dd3fdcede6b4214679d1011b8245f883d8b54554058f9f7bf81964d91160897f7f6941a5e8767a057cd89c701e9dc5f882ecd92a2d8111ef71d006ce72485c08ad09f6b03b0e226902860b173e1b53a02e7415e5c9a4f0610440bac24ccd5dcc03dbc021087e34c8e8f00c50e94e42fabd890e081edb4b8c0246a7526⟩))))
  (.fork 882308558457485 919801410750235
  (.fork 882308558457485 900405966532515
  (.fork 882308558457485 891622568457485
  (.leaf ⟨882308558457485, 887546914160235, 31, 0x1465c9d7f0cdeb68c1062062ad0b07aa4527b45c123b07b036e064aa4022acac68077856269c2402ea4360142b9437c209dcb92511808170a471afd498d06baec8480159b48c991178f941840f298e9d31492dcc8fc16bc4a92f28e6a1bcd8931c2406d16ebaabaa47e64d54a4020d7d2a501d837550f072ab21f5403016e7270e18ac38487779e453708e29129293379e5148⟩)
  (.leaf ⟨887583686650235, 891622568457485, 31, 0x1bd112e6326aee235180881cc4191c1b33041426f8c50dc030c7eeb5c0e176ab1302f86535a452233c830075832481c0a6f03bac0ed8dc89945a742f94700d9403bf8189d54b22086538339009403255014d92d275c188e4b25f12e5b8479412692bff4066527767cbdb422ad40f26dbc5080ad55066501b2fc3b082c646bd400232e282c0022258b0c1374369a1898bd19eaf⟩))
  (.fork 891654517313585 900405966532515
  (.leaf ⟨891654517313585, 897089756264585, 31, 0x864dfc5914c80e51d4808823b7804feb1a79c0a1bb59d0152a7a0f340f6faf06024acbdf508adea9c17207083eb1d829ecdec090d670936b82b20c33af0a52506d4858af91ccd0fbae5f1b0218711a004b6fe7a800218711a000342ec11f808d94c0d30aebee4eb833cd57c82129a44f7e460d1a20bc011b348af410d6bad300d8f8d805c7ab329a0f09f57a4ab462c95b701⟩)
  (.leaf ⟨897120453433515, 900405966532515, 31, 0x2a37d3c7302976b5dcc15fb3333b067e3d50004e3eaf02d1200c9df501729afa672b759d6928526a283f10b988257c8354523ee3018dbbd83c0dc59f7d10fb23faa98018be82d607919936cc060e6d676088f460b941e9142c1105df6e1808595d12c1706aa75a34002da567a40a9aa4ebd43e2439a8f07264816180ab9a7c0403b1a0b4c838cf8aa740b976200ac046d311cc⟩)))
  (.fork 900882254276415 919801410750235
  (.fork 900882254276415 909924024656485
  (.leaf ⟨900882254276415, 903810925264585, 31, 0x2de8f296808fe8cbd6833271b7e70115f17d3402ea7fc280103a2671c13d3568b5036ceec52c03b9aca0002f0d6d75c056bf85e10415ef79202cbe954a80d9b0c61b0243c1e5fe07da4726e4606b5927607067691cc0a6a6964c008b46d9e81f59f63860654bee3384b19eeec405ac79384c20888f8c40bac7013c41ffef8d06182a32ae5036f7b719b18ab2f162437f4eddc4⟩)
  (.leaf ⟨903817888823585, 909924024656485, 31, 0xf137bcfa106b69b6888002febcbd0a350b3f444ab781d2409255ba0604931de75e1be86e7b146e5c475a723e25ba78815436900929e2766ec8863c8e6a80175304b4c65d8348b41934cf7cf4ba168ca8908909c8cac49c0d8ec5007079206413523b9883b47f8c63858ab064bf04a82c7c282422dca0a0861c468000aef2a51f073bb7cd7439b2b238e05e8a1a2c8219933323⟩))
  (.fork 909962287867665 919801410750235
  (.leaf ⟨909962287867665, 914312430057665, 31, 0x45a2682f302d689705c97bf9e02a0d24902fe8066f98b6e0437022db80a3b70324080b087ce0116d67b4b0861c46800c662a28e70450e3904856196dd070047af7208206853d7e0654bee338372f9d5c7039713241856d2579a8161304d3e010275cc1a22d259ed7004a5b2be804ba87934c14eaf59a5030e8e5b080c06b86500216ea659092c06b7b709c19e9b14c304bca44⟩)
  (.leaf ⟨914410355566485, 919801410750235, 31, 0x2e8d21571e906917bc56dbd0cda1fd92388880ccc92a0f150c0c8dec1008dd467043eeaedf00adb8ad8705c8fb737065c8efb43185880050067397f00805dc103f7d4d05b8c8b0007874b100e6352b200d440351d03d6020ad10720dc590067d04338e043defab64150c33ede0c947f45900f3d18e243e901427f053673e453092044fd6c3d3a892db0826a081d4113708af0⟩)))))))
  (.fork 919929115656485 1227169612132335
  (.fork 919929115656485 1071856066532515
  (.fork 919929115656485 996499059457485
  (.fork 919929115656485 957461040542515
  (.fork 919929115656485 938766350260235
  (.fork 919929115656485 929548434467485
  (.leaf ⟨919929115656485, 924410355566485, 31, 0xc204377a0089a6cbd7c137761b36127902036c19a4cafc201f891a8f8113708af0304dd844a41c7fff5d5031ca72eb065a88993705d6984064116fdf3a100234a32d88797e761b0cc6211d4411287d997113b6eb4c4500de69820c5e23112054fb4eb6a0109104dd480e610dbc01246313480f9926f3b068369b35c17195612107a42c172056d68220d08e67a7a9c4d0d7486d⟩)
  (.leaf ⟨924650733686415, 929548434467485, 31, 0x8e004b61b09aa6ac634136ac9b961eb18d888039618073810a08c75d43853be0080d67fdbf2011c9c3bc1035a843b8073d1c5b490f1ac7c80812c7ba573088ad63e580199495eb1eee8f799411e2583420ffddb6ae0611f0ae3c02ab68f2b007e8ab6f20db657667c344e1ca57061f56e0f8636f331033686569cc81313708b1092f593c5c12e77f333034346a6d4939d80b8e⟩))
  (.fork 929579756264585 938766350260235
  (.leaf ⟨929579756264585, 935441565532515, 31, 0x38099ed9f0a9797bb809570df84607058a05ac0d7b188130114b1c91dad60d3af632b37bcd80180e5395f035eaccd4c55aaa2cd61d6f45d3648d60ec4a30cb50d766872b06089708a9053e88483bbfabc0a1ff721043cd4f20062300e0eca00ff60128b02e1971be40a012317b0692c1cabc3246c90bb03fa47506803c069940046bd8234444600f93402f27564a4822582076⟩)
  (.leaf ⟨935509575766665, 938766350260235, 31, 0x2052bc57b054a62bdb82302b6d5f088b6445b8600a4828c054d53a8e041d7f8575001787360807394b1d4010a250ec836a96ab930b5b81f8d81c31146ed11f2ad4ff40833857bf1d55f971ec19cfeb109119ee260c827e04108e02f319dc6426aee35fb04b56c9af8205b05504281fe859a809b83dc0216b5893eb0039acc68f066816a4380f92da5e7067160b32400a2357a5⟩)))
  (.fork 939103225698765 957461040542515
  (.fork 939103225698765 948716761711235
  (.leaf ⟨939103225698765, 944142989260235, 31, 0x17573fbe2109d3cade80cc4d90af0545a1b6e40b601417a4309a4fcd099cd52d8740bcbbcb74009dff8df060384d90c342cb4d6c02238f10cc31e1ee80d071e15ba8802ae4fcbe37bb29093c1f6f7576f0a422eba54a6381508b03cb76d10c4192a8b6e01911fc6fc49cda19e50c6feeb5443d56920d90985b2569c248c29956034464eb8836496a41c02193437d80b2e9bfe1⟩)
  (.leaf ⟨944190893423335, 948716761711235, 31, 0x4605dc354168570c2401147181a709ff81cdcc45ea3ddfd01e5d9fd580428943b24789256df40c88ae44a02df908f140d5b2dd6c071c069da01276a58f62098a05d805c333b5a1002de687d00f627a1a20ac0a452a02ca61c38b06cc039f584a119d6a413ed75096ca7d3e171406e32f28140c67fb716160ac2c6d83e5ce862306d22953d43d91e830601977504a437b3155d2⟩))
  (.fork 948849508201235 957461040542515
  (.leaf ⟨948849508201235, 953287431542515, 31, 0xf0cf08a00f865987188db0204e824d69f3b840ca6a70570c3f57a9b0180e186860acb2c910007ad4957707f1551ecc5b89ba91800e6c3a0f033d5e449002c545b5c44f3ed02770b90cb2ee4014c23085002ebcc340394ece30b17ee80b21408f70ffb60d6bebcbb80d558c47b0a64921abc1e872a375035455d4301971f8c9d4a5499ad9c283ccd01115d0b3489844724095a⟩)
  (.leaf ⟨953400940542515, 957461040542515, 31, 0x3088e08112cae257a9c286a271cf010c8e7eac05881c6a0092d6123887494025ae0cc06555145c83e3f2a164731174815327e2100134c077184ec98032108a2789128038fee6890c025a58dc24aae29921857d33f700a448bf4600d2c60d18366a9dcb003df1891842ee64cc300a35b9a1e40aca88edc0bfb4158e8663a0316705179e9de84488f31b618ca252f3c03fdc19ac⟩))))
  (.fork 957620319823585 996499059457485
  (.fork 957620319823585 977296898586415
  (.fork 957620319823585 968549994367485
  (.leaf ⟨957620319823585, 964814223854585, 31, 0x38d85f8f0fd7b0c2b42a0e7273716641faa40334dbe5931f31f467b043026b2ff14370f0e687b5565b2b70074abf6867912fbb84b2abdc598499113a12020e62c1786b5dd22af03feb22c94108ab0b1d15604ca3ac458e97dff027f9a0e08218711a0035011ebb2c49501cd2207d0d25550118f43bf22ad451536407ad2b78c08e2064a9c2d2d157bb0e27ff34646f040e0fe⟩)
  (.leaf ⟨964902489288765, 968549994367485, 31, 0xd36e55db0d752c912c1eda4bf781074c3a2541a603a17c117192c7c00566d73110a7b7f05840fe93bd6b03f913bfdc1214e31ce0f54fc68dc2ee5d8eda00c9211c3825ead777a09439582341dd7bfcd50ed689bd4c86ea2c366077ba217d46b052337500c96eb2e41dff08972021ab2032c746ef7bd1017f0f3d74479902c7209e5bd38900d934064d1f89c26624276a3b871⟩))
  (.fork 968871523301235 977296898586415
  (.leaf ⟨968871523301235, 972994325650235, 31, 0xb3c94584b10ae6ef3708ce0a057200caa04a201d4c11a21010ba932684c78fe9150d371a439c13d4b1aed0571c82fdc444631d7300446ff1d052d9bb51b018c99ff7407d28dcde20b8b9793000841f4b01bed9293a82cdad477c037e6b27780d0268b1401d7fd8614115606f470122a4bb541ff68ff7608551a714468b4fe59502a9225744af8e848d511e778e0f802a6a96e6⟩)
  (.leaf ⟨973052040542515, 977296898586415, 31, 0x991fd4400aac8f94fc2b9dc0e98045a3f31401555a7f1b19b6e4e2e066e13ad8b06dabad46c4b856eaff004195afc404d0fc81c0a45c4d0002e912f2ff1c486ab120175225c4707f844340c2e15d05463b6c32dbb80e3ca7bbe0c553787dc3078239c8049bc24c443b59b825b0733b5e8c05f6b6a37a107b050b28966ca458c029c1a48b80d1224602014c79cc6c21527f481⟩)))
  (.fork 977308394323335 996499059457485
  (.fork 977308394323335 988154303323335
  (.leaf ⟨977308394323335, 982783622132335, 31, 0xb0f99a3fd03ff88f4a0074039d2c084fe3ed24351551a411b07c10bac678e8397d1e1fea341c04db1323500e6ca278849b5578f665d278be7c0dca9ce320186e15c886e59459170652f539acda7af0da2003c21d40839ce1bac816ef0672187e810edb2075f6a62a430568942b02ff1d107406cf16d1b0446d201280bb9ad9731aaa4bcac80f79de09807a57fff08024f2fd9f⟩)
  (.leaf ⟨983120570957665, 988154303323335, 31, 0x5b9ac58960d3ad432c00f91d7d2f228376b79067371933801dc9359141205d8d7b011134f1340c6584d3e0cf7cf56640f4afa0a1057d710d7c02becff2b075354db90c15c0d8bd00d74a57d428ba4f2e71d33c0335c1585ce39a05c1ba1a34578a9a8d70b00cad2e11453490c82a353852341a37d52930f300cef40328d27f0a09e65746ec39f5c57b815bd12b11c0cfcd4a31⟩))
  (.fork 988214184301235 996499059457485
  (.leaf ⟨988214184301235, 992818581642515, 31, 0x3943932c014b756de463e8be50c083032a158116f2b3bc03ed0840947597dd48e0aad6da41817fc68c0e03c53e4644fe2b76af500d72785b420fcd83ea17be62d184330c6111d03ecbd79e0ad22e8d1c1faa85fa4c2194e0ce40e742e6fa8066136aa600d8ff91200185315b40b4888f5b00bd7bcb984c047f75803b93a2296001f14114808085635f0cb7753910069ae6005⟩)
  (.leaf ⟨992948917145415, 996499059457485, 31, 0x167fb6146d004b8fe34459a40695a02cbcc1fb428c96cf3300f0252f7c1d62e3e8709a37a129c1415d1cfb05c2bc5ad0294941b52040cc16ac81f321569b0de7fffdf830960e86e0861c468002ef743e2e04a6ecb58039c528c060039a6a1380250a2545094e91d1cc016721efe2223b645a0188ede51d023e0cd38c35ad684b0035b0b38e003d7a02e602c3878b683d3e0a900⟩)))))
  (.fork 996612568457485 1071856066532515
  (.fork 996612568457485 1034057380957665
  (.fork 996612568457485 1014303984367485
  (.fork 996612568457485 1004101659942335
  (.leaf ⟨996612568457485, 1000405966532515, 31, 0x7735530f0543dce3bca90e3647904ffc7bff8213b622ad233374e750372dd007300412069a81bc95adea0da833581c1c1dd6aea00e30a5c9c0bd71077c09f7acf2f04859bc4d60de50c332802f1565fb26e20860ac1d9415f07006d068a2c0ed885400045cbc9d2c4941150950d27bbf7cc09423375200d1201ba04730e14e300e07e27605d3f00e87101a0b2d904ed5426f7⟩)
  (.leaf ⟨1000485786676665, 1004101659942335, 31, 0x24ab6bc65125bab24d82c1d78d4c0f5bc4fa500772f659400a16682c82eddd0058034ed0188404322752a00dc4693a81e15f75160f304fc63c30aa1a5e93015114a20218711a000d6b5a12c0184b5945019ee1ee10c1a2f82a390be125192c0e97fc4740d4107d2ac3ef72a2a90ad99fdef40f3bc97c61344d44d040da5007390884253a6453004b56b05d7576d740c8aea616⟩))
  (.fork 1004204071957665 1014303984367485
  (.leaf ⟨1004204071957665, 1009329433233335, 31, 0x2ec16e3d51413eff7a807952125e073c4f626c1e02dc6cc015208957867a3b8e7c03af2809e4458c73c1313e737afbc95f31057d00bee458e0a48f508a702ac14bf3401cd935db0ecaf5e7b4142142a7b0bb634d8b00eb2731b615c7bc30f420a867e2b0ff45101342752ef616143724c0fc6be3bba2c0a24a4983072f6758f71fbee748c45a02c96cc0c2a17b2088b3c72070⟩)
  (.leaf ⟨1009528664188765, 1014303984367485, 31, 0x116402581059ad9b844c78df443111c393bb023a7df5f20e998097d82a679225c05a154747027a3c4b1f0326c59030ae92ef1eb1a1eee766c07d4d7f860ce49d382825887abb6474dcb1e2017d8818e50cf5bcc5f01d0d00e5e03db717008209c9b676080a1310c06bd6fbb840c87dcdf280282ad6a4083ca825a46f85195600e7ce40acc29e32263103011bc0ac5d60f1c58⟩)))
  (.fork 1014391950635415 1034057380957665
  (.fork 1014391950635415 1023744915632515
  (.leaf ⟨1014391950635415, 1018539978942335, 31, 0x2c7ea550f08b68f9ee013f02461509423774ec22ec112e20263e7e65849dd3a11b060a9ec32c56e199cb124ed172124312be6cab183fc97d8c1030c711f0898a219e402a6556c20ae4988aa047f7b2bee441d2f4d749ec8f76b009b7e42564044132a5608d78b4aac15cdae5fd10bf12b91c007ad83d90156152e18175f15054053b867a3c2c2f878e7044dc22bc006db3b233⟩)
  (.leaf ⟨1018541314556485, 1023744915632515, 31, 0x4846723360892f4f4584451ff9e009ca3066680c14a0ddc080510388c0beb33f0d0bee19a08836f359ddd00046de5f86653547f206833ffc94040d820532cc26c598c34171d78821e8ba22201a9823ccf138a12b89c0c43e68620e0766b7a426430c1bb09aa6ac63404918c4d20a2bb0e7b43b1ffff431cb583023c2beba24942dd62ce63446dc8edfd315c9f23c865958a9fd⟩))
  (.fork 1023775628288765 1034057380957665
  (.leaf ⟨1023775628288765, 1028461082854585, 31, 0x444d1aa421ca1ca59c08f6ba350412c957cdd805881c6a00145b64ce81949d2ade1a490101ac0cc808c49026e0f700998fcf222607369f3cb42349a693c02f536afb8319d5cb2103415c0da40f8249cb60dbeb59688010c0fd9a0963f51b202a6adb393109c51f270160e11e030a08ff84a82c05be2c505f429b2c8307ac21bc0b3501ab54953030ccb0658062d08110fff3fa⟩)
  (.leaf ⟨1028553576698765, 1034057380957665, 31, 0x2f5d61ba0cf690cedc1c253b1b70067ab2fa464af94351058d00a644cacdef3601ed609023cc2d984f8e0b991198e83a233eebf05a6f16cac17d5c4fa83882ceefac1c3d142f90ff83141f8908d390a606fd7ad2fc00bcb3911069f8e5de4028070a170522dad86806e1598360a55a7ff3d4d34e188604f9b4ce305c2fa85a00065d164c046d43dd8d0f5d04c2ec028d7d8b5⟩))))
  (.fork 1034751111176415 1071856066532515
  (.fork 1034751111176415 1054780516632515
  (.fork 1034751111176415 1044580327145415
  (.leaf ⟨1034751111176415, 1038679583367485, 31, 0x2d3de7be01acf28023471ea28b4f03a90660380428943b20e68d1f88c28103b3d4186ec70ee40e4808fd006d95c71b85899b456508dc407a940946a3b5e010c7f640c2f4aaa7cf0032f1a4c83fd14404d01e75b64405c5a206c01bcac512f81a4c381c1026e0f70083c0005ae11aaa1960d014b9698400012ecdcd01ef3ba490047980a3b82be1945b312a530d0d8599b13e3f⟩)
  (.leaf ⟨1039056423301235, 1044580327145415, 31, 0x11ba3d3061ed9669e8003f37390a0e7947dc70066437c4d134dae984414df4b0fa29f7299d700d10b9a3609e0790b2840fad803e1a054eebe44662abc2c16b298d14011b0f49f413ec42dd30066e22d8103d40478bcd270129b20a18786174083010b11110ae8feac3fc997ccb043aa1c10cecf399a8f0599181cc8ad0023d312e7945912c242301ea203f29f329c0284c77a0⟩))
  (.fork 1044596015632515 1054780516632515
  (.leaf ⟨1044596015632515, 1049375493367485, 31, 0x283ccd0111605aafd205d25538240cbfe84a8805b87e33706e95d36e0328fd49b005106dacd01cd93f12b22bbd6587c8379f7f170d02e25a2c0be91e00e008252fcd83e0f086db0ca9249f2cc66f231201e7d9854d81c034166e0f32192df007275c6d3041c355adc44fa630830b89f8549431482b4320a0c37065c12f4d46f21dc0425dac1d8e45672024ff371446fb9e0516⟩)
  (.leaf ⟨1049523004723585, 1054780516632515, 31, 0x329e441c915b2cb2acc225063b60019484bb0d2255e22870a63c56d5803fdc19ac0e55801700650e3633806d6e621c803373cd93029c68f8500e17d866023173f703c1ce67646e066d81dd841214120291834edea442c1301b5011f1837e0c58cae785616c228a4a0097653cf5362f53a4e82e275bf020f2a77cf8c185e3d4730b1f7b63b027afa20f607972fc51c99a8f6c3b⟩)))
  (.fork 1054951728288765 1071856066532515
  (.fork 1054951728288765 1064218543433515
  (.leaf ⟨1054951728288765, 1059330433233335, 31, 0x4fbde91370574f3c6bc671dcf5b001427b74ecb2fe70c6500e38abd10340cae69a040a6a124975ae408ba05e5c85e842d5ff2b66050eb4a484a5643fb580929cebeb801ae9f0ae06f9632c34171c08a380dfe906ff8157e1910906367336602452f852702e14c70840211fb5e6075916ccbc15327e21000e0f8f68c014f1e0231b1b76f2ec337f7c957019be7795c4f167b73d⟩)
  (.leaf ⟨1059882254276415, 1064218543433515, 31, 0x1bb1a4c26000fb42bd41a965919710d4717188225621a96241a0e1fd8332f6a72012097ed02c191d23fd31348bbe2ec4dafac6a50ee79cdfb814dd5cb40028ad357dc0631ddfc200d2ed6ae83ab04b9071393a1037819d0d64111c86c4cd3c2028d99fa0e2eb005ac0be71716b1162e3d13483c7e9dfc10b3444f6008398b05e1ea859e6944c661b6fe0d80f23798044931f42⟩))
  (.fork 1064466120711235 1071856066532515
  (.leaf ⟨1064466120711235, 1067930771750235, 31, 0x1487228a5022aaa48740fe54b2ec026ed1fcb8262c4ad8f085a98cfe469717c7fe07db52d108191f41f7906165cb1b42b0d4961b093fefce3c0789239e80066eea25886ea2c366046d972bf07a6309b2702147d493c20202b20311d53ec7100c81d9fa2023b59fa3005bbeff4d2a56fcf5bc1743a331603ee6e38f84dab3906e2256e19040043138bc106eff3fea81375771a4⟩)
  (.leaf ⟨1068126628288765, 1071856066532515, 31, 0x1a3c754792d8f85881c80ad5161d0403bf9f3c0adfda4570b7b39816448f619d770088ef2ab42b8ddc19d03e96e0f740051e18b508e891145039562272901856eb9b80c59dd1b6279d692c480919d7e2f047fccd70034bb9123d0372477ef82386ab4bc065686aaf42baf747c506384af228697bb8259010d5f3c2c545abb57f10c2e5e8980ebf639e1064753256032cf0e121⟩))))))
  (.fork 1072119478823585 1227169612132335
  (.fork 1072119478823585 1148065812423335
  (.fork 1072119478823585 1108935482686415
  (.fork 1072119478823585 1090691637954585
  (.fork 1072119478823585 1081866603045415
  (.leaf ⟨1072119478823585, 1076580213349765, 31, 0x3adc822af04d131553024f42687704407b02342d405824001343f20702b0d4961b0028f7af002aeaace4400431b5b801be09e08b246264aad843cb0a9ee195b5890e047f7d3ac905edd8e08813e9c40a51a7a63713004f7505db0a373f364417828d83009502f900080c895346074c907ecc99c94b8d705e0a360c00f4d17d5205cdd3a92871ff634401b5eab01e87bedf4cbb⟩)
  (.leaf ⟨1076875667666665, 1081866603045415, 31, 0x1b40f218107da0414402e112d3fe064c03375c797a417b9088b8191b839679b2aa0180e9a49c40f2aca1817dfd5eb6c4376f48732b141902c81f2538cde0186e15c888714f6a4811dc20caac822381c6812aa049f2c4b4ac3b301686b4172c1e346bf2e0fe91bd73c0de698f8712069d01282ebecb4b312d9107a5c20e52fd610e23234eec47ce27acf0490c95c0c0e962d4b6⟩))
  (.fork 1082125633686415 1090691637954585
  (.leaf ⟨1082125633686415, 1085566380957665, 31, 0x53eb6684d00c19bce381b68e48df0c1f91bd5828444f8550bc0036294040b51efc1ee11a6d500dbe16d5c0068d96d842d056275a1fcc5285643aac9d8e80973e8eb9c275676c9b04ba2e8c48335b8e0831b3686eb5c054e7851102eb6a705800f3488480032cea768227c20e6c0206ac6ba012563d87f11ef9c32c40b4a1c8f20a9b0355c029b6272742512baed78067379134⟩)
  (.leaf ⟨1086001125656485, 1090691637954585, 31, 0x686c859d507a080c5a040b16805a190830fa4840e1b6403009871f44c43c61e570018c330e74344e45b1b19c6506b3c13137da43075670ad201fa78f1ce0061685098634cb507a0dbf88cd6c212bbbd840037bc78844e882819315dc9d2780069bb1b81109a86aa9c4951423f2289a521b2023476366f1011308b5c5782e186125487b83041a041f9aa00d74a57d428ba4f2e7⟩)))
  (.fork 1090765796867665 1108935482686415
  (.fork 1090765796867665 1100960061957665
  (.leaf ⟨1090765796867665, 1095885639364585, 31, 0x30a73d5600948d5d580615b02c106afac672042c469ef4047e0bc11c063d8d2b42445b1cb28473dddd1a0522553bb87aa75b0d4378f2f50a01cd1100252274878cc004d4747081e59a4928000168dae800246afc38805b9eb1800f070517c09949227f09a1b254300e9ae7f7c152d6b514c21234c3e10ef6b465380e0099da71cbde2f1d9342df4c590e830800c8231cdfccf⟩)
  (.leaf ⟨1096430574349765, 1100960061957665, 31, 0x666ea59540c8de5b4000b7d4393a1622fb1bc43dfea99fc22ebc65bb4184b06bcf20332a58e82ce25f203106886702c05e0d550f022447fb84364e4b7f6242621d2744022a538e0c5052180c29fbad0dc0d4e223cdc067e5eb9105e4a91bb00990c102203944435801640d7e3f0fe39156786768a3a1e0a6d2fd7a4338a4189e20b7ab66900c5ec18b701cd2ad4803c97a4334⟩))
  (.fork 1101139515264585 1108935482686415
  (.leaf ⟨1101139515264585, 1104973622132335, 31, 0x3ed0d41d40316e57b1c1cf51fef407c0d964900c4ca47d822ab53c250075ff618514bb00cc880284c77a00a4a3310341ebd72b680b6b96659002715c7a60192a45894d8c337506040aa954e42688069c70a0350b37412ddfc71e0e51aed1784d5e2edd210bd0af94407197906600f0249ac811e13aebc0757bf0b4c1539835da024753dfa89bd1c2f3602c57d1a8c87bdbd267⟩)
  (.leaf ⟨1105002166264585, 1108935482686415, 31, 0x66437c4d09b742bddc6fae1dd3003ba38c10c1205f2255010d1d73902fb2cb0900ed5eced5009bc578d00963af176018e905927031884deb80c20f8cc60543168a593a3a5616a0887eff058089130160078399581847c2fe7ed2d231c3ffc127dbf62d0219ebd19009374ea3d19b6f3dd180507ec2e6002e7c30001eec201380aff1a69d85cff9e14f03347db37451a7fba74⟩))))
  (.fork 1108962330057665 1148065812423335
  (.fork 1108962330057665 1126755931057665
  (.fork 1108962330057665 1117441314556485
  (.leaf ⟨1108962330057665, 1113640795676665, 31, 0x217ccb175030802d5183ee5436ee2bc5116004326cd6d6616b5687be8259c6a19b000784eed02e801f9e2013d1061d025887abb6223af0df5011775cf8e009abbd10030828f491056d7d35b00f5e22ad221ac00ba340aec488130eea5b40a43aba948a00653204ff80dab0d5e712b096f694688f8434c094484a6e441cd7d7830bd7f592883bc7ec5f63db9b1e10c09b081c40⟩)
  (.leaf ⟨1113736508357485, 1117441314556485, 31, 0x74c0a61dc0be4031d7c0d48ef2130908c8ae2044e43e57a014e68a07c11fd8371b0c2ceafbcc153a9d82b1bcf274d5033fa09f96028196d510099911d8d052215ecac0ee5be5c00ac05c7e6405881c6a00bede59b64465e1491b075fcf68003c25dcd4606b386b7e41052a85b60e4af6e2a0160e11e030cb0597e8c0832280ff22487c0d5c2687d8df50d7de9cbd076e73ab7f⟩))
  (.fork 1117711709635415 1126755931057665
  (.leaf ⟨1117711709635415, 1121937959457485, 31, 0x367ceb3150232e282c06038b512e1456a18f48356e1cd800aaf617760024fcf44607fda3fdd800bf9b5b500ae8a02082388e41390884c77b28371371eec19e91dc04c0730ad610212ac6c7f804457aa3c24b046623c7acfba3b1162e4be5c827a5511a904a5f277001537588281c1fdcb0c80dad11bcc046a1243d06c46bb8231b8efcabf804282c5d602ac1d2fc00c3b5fa47⟩)
  (.leaf ⟨1122016480957665, 1126755931057665, 31, 0xc33e2e6129de710bc82c4ea7c331a9b8044d092e8d443b03e09272d8202f2bae90220d978c4a1c04c119058384780c2823fe12a03f8cfcd7c6880661d7017eb8d1c8441ad071c01ac33146083394b0fa00d481b4fc459b85b50074316616438c40316b06ccb4c1c8011c0d8780056d1c870124f379650da95e8b981498717ad007055e0e80652602cc29e1c77870da27594fc⟩)))
  (.fork 1126837903188765 1148065812423335
  (.fork 1126837903188765 1139048074735415
  (.leaf ⟨1126837903188765, 1132068756766665, 31, 0x7076a08c30a9b0355c0078abc4262400c722046cad68e9a08dae5b43c6b0317494011867fb743e264c36f08bc5482940c2a593e803d09ae9a05395c50ce38e22d41bc414350a5d09351cde784b03047790e50f1f9542a525933911995c914c2565bea690033be91b8ce1886cb3041c2cb0e407dacae382d13508e04358a3f5fb05bc601eb0105f7502a05a011a12c27bc2065c⟩)
  (.leaf ⟨1132101921057665, 1139048074735415, 31, 0x69325de6331a7921f415c665c2b41e2e12d540743826111c94e66744201072d1b1941fb5c84032dbb5e9075c85588c7dc0f131d01cf34ae88238b06a61083d3fcfa952ab2b4290cbfeef79817e8cddc81746bc2a8d7258ca9180aed83bc0417e23b3330381783c8c1211d0c3c017ba9875c5a65bc87b156f4afd24305a82b0128790a255c4b97fa2811f39e65930210190d63⟩))
  (.fork 1139310056532515 1148065812423335
  (.leaf ⟨1139310056532515, 1143757458457485, 31, 0xe7c84eb1596e4c2704f99260b608f21c361c53acf25c10114e9ea5c5bdc384ed0e3992be300c7acd4d9007c842ad496ebeb94406d4dbe1301462c970900eebb7f58458d68e550cdfa8cdb41e8c9890c0a9e986d2441853fe0a052172ad000cd2e02901a694997f00219a0f990732759c500a8bfe7c83eab64b94068d73faeb06e61e54842e846f65a02ae9fc88c783584b24⟩)
  (.leaf ⟨1143803564188765, 1148065812423335, 31, 0x272516d9c27a7de4a143635ab5fc0291b1f3a842653ffde19604feda0377f7715f1a7c9ee864323ae02681b7f2eb9dc66f856e0a00976137480203aa6c40590a8635402ac2ced007a2576a0807c2e0c830a61529ebc0ca7ce29b06e2437bf012f4d46f206fd1360803450a892100382d76881349e6f0b164282393cb355857511cb856d3e008af92a4c0b097ee8cc1c3901376⟩)))))
  (.fork 1148376786676665 1227169612132335
  (.fork 1148376786676665 1187453433333515
  (.fork 1148376786676665 1167156596676665
  (.fork 1148376786676665 1157341728288765
  (.leaf ⟨1148376786676665, 1153297917145415, 31, 0x1e3045083040c2e1750cf26ed12f02719952bc053a03abd07927344b810aa51ce20a90b66864178b31f7001b8a109bc4abaecab3008879224013f6e674e0c4fde9a44101a2f3714d8f17a9c850349611310856773e42c2198d2103132165602487f4f91286236c9b427d89fafb2c320f06ac000852827048641b79c2a75f3ed80d6c700e6c5a667a0151f05621f781a7dc29bf⟩)
  (.leaf ⟨1153550478823585, 1157341728288765, 31, 0x5d50f986705e5c85e84137627e7a0602cd2ae8161968b53056859893087592d4de0502490d480ac22dae003916556a81d942bbbb04994aaa0c4170e1c9702726d2788f5904bac90bfc935db8038d2f1e9293c9744dc245e4df6c0372679c701bcaa1bf70af4a8be4c06f1accc007577346b013a322dd5013befa7046e66e4e220d8b3940c011f31160204f953cef839819548d⟩))
  (.fork 1157758888823585 1167156596676665
  (.leaf ⟨1157758888823585, 1162437531542515, 31, 0x554e020140cdf20eac428ba87ad322fafa5d8022570f13f2ad3e6f1580089fe13a014e064100936317b1b0b0656dc204090ecb41292fafe968d75d09cf6120dc0d60815d3cf1af06b136c5581e85092ec0b74fac5b8726d27b2f019a90658c2f007dad804efa8a5e8372b8494508fe90502c08633dfd600d149e608151e523d6066facae0c0b6a05b4101563848781abdff235⟩)
  (.leaf ⟨1162597569942335, 1167156596676665, 31, 0x5328e809404f7dbb7ac019f2380901bbe51900507a190b700b1fb046c1091a185f015b2293c0b409a18840a7c1f0410011ccd5170a0d3ce1e820b4c34d405549ff3687bc8f31fd1379cd371439d62aeeb0672e5e34c544fe633600cb710478226f4d814036a4f706425418ae42198ba2d4a06e0ffc4d402f22601001c6a2ab791edfaa19ac9fe8b0e38269904ceec0fcde8913⟩)))
  (.fork 1167286482686415 1187453433333515
  (.fork 1167286482686415 1177460005632515
  (.leaf ⟨1167286482686415, 1171180703045415, 31, 0x81d5250e1908df7ef826da940fd02d42234b44172d314d1136a5f1440051e18b51bd9ffb1840fd6ad5ec010193d75480af461a4027a5876b44bb898dfd01aa517f440eb7686910802c7991c19b0c93b20b4c85279c0941191eb105e4fd9fc39feb9a6d03eac8d66032163e2a417d521a6004f04036df02ad59ea5c44f0ec2970941bf8b44645739db416711e41c00829a812c⟩)
  (.leaf ⟨1171299494723585, 1177460005632515, 31, 0x25afe1b8c249e3ca934089a3b61e015f6741086b7d691cf008894cfcc86f48caea0534aa87a8402627207136234c970e5d04564b00e7b529fcb56d36ff10e589e3d6814c34a3d50b4a5a6bc84007d496e05e0a360c0068856d36400192013c2256ec00e39096b59240d0669777008dc36d8421459fa31033355d45c08c4ecc670eb2c864d04c572d3f4270a356520b17fe894e⟩))
  (.fork 1177479680176415 1187453433333515
  (.leaf ⟨1177479680176415, 1183157985343515, 31, 0x26481969d01834f136464edd63a813929cd5a84f46a7f3b22f177357441ba9e2931a39d65558d2d1d40600d9d357e8810817d39d16e0c4901803fc456d51978fa501c71ea9a32405a0f162a801750f95001d41a9548716a8a54720cb1da5a4bd3e0873e0b4d2250a82e57027ee138935831c043756e5b00639c25c81974e3d8b13e994f4b83ccb19e8f163efc3df80d8c8ea8c⟩)
  (.leaf ⟨1183189334233335, 1187453433333515, 31, 0x443b2eb680bf76f65443af59894509fa1cce1429d9f1a220d2871be2c0c56a37e0035f5703c0035a4e9000fd5fbb214b15852d5c040b653ea45076ea37005c455185003f442a4310cf7830b06804e2a100bd59264dc07f7ee86105e318b4d820a4580dd20186ec2f8420feaed80f681019b416146505701175052248d5773de00427be88e007a780b1e172d2db8743deceea94⟩))))
  (.fork 1188155812423335 1227169612132335
  (.fork 1188155812423335 1206921919357485
  (.fork 1188155812423335 1197449521176415
  (.leaf ⟨1188155812423335, 1193628664188765, 31, 0x1381455809508497580320d26130fb0a2dba0505faad9802e108e4d41ed676e2c1d32ada6dc1a849e43003ee419a64460395be814035e29340e0099da704f4af538804ab9c6fa082964d59430b0f0df312768444b836e447c3c33a215da58694307b283ab67604082053467bc06f8245d40da8b23ccb0d14657e640b2f9e0b302fb97ab34191a7f26e08056ebccd2802cd372⟩)
  (.leaf ⟨1193658271711235, 1197449521176415, 31, 0x4dd4ac3a1035262f57c18dbfc7260fe41da6645173cb7bb0dc8966fa411b0c843f00d693a4007e1cd2cca0a542d76ec08b7e58e300b465a5d80971bab0b0f97d9bb800615b02c1109fde5ae418d0f72831295fca844026f66ba2032eca4f6c0b1ef149a003e56cd2028595fbe10c2cc6bc1c3415c26070e446ee894a7812eb680a53063a781d74afb1026963bdcf82295dc816⟩))
  (.fork 1197716240798765 1206921919357485
  (.leaf ⟨1197716240798765, 1202888654032335, 31, 0xc1902962b00901e9b244b8dbcea011c0f905b464c4da7db07bb72e440e62f3053c00f0ade2942cda68d8a3ccae5d3b45c1b18f1306707bbb400b4123ced01121e5eac2b5e96dd4155fbaf08043c83864f057ca222e44de8d4cf7071b1fd9a85d24a150d14855eef2c0cf2464b80dd963736c7b21098750952c64354067e5eb910168a684d40c4c4509200be26873c291ac8765⟩)
  (.leaf ⟨1202930425650235, 1206921919357485, 31, 0xfd43135b011acc177c388907828267007e85411ff335c00ee16afdac007d050a3020eb8210026c0c43b50266447634148857b2b0b99321384472f4ee91051aa4cb202b864d5b335273c16181dfcf2a3c0509d3860404cd309d101be3f28d8133d3851d01beb231d46a6f9c9422542ca9b1c09f8adeb8032150b6283783f398c0539f62d005c4e496db0a227f5fe883c9e34be⟩)))
  (.fork 1207000234233335 1227169612132335
  (.fork 1207000234233335 1216980933735415
  (.leaf ⟨1207000234233335, 1212399078942335, 31, 0x109e601b7d017f2028dc12d0941550a2b9efdd000f30e5b41fde0ccb2c0644c160e0c58b78c54added305b03c8d6f154466c8670809b20953941ab6bd3c016d2358c708e2108ef52a71c84a744960b4c5204a5f277006c67b4077100d8b44901284f8b881573c75e383f4c9aed2000ce09228186d3dd5806f294fad42dcfaf0f100c4c480f056189b43817c17af44c35037b8a6⟩)
  (.leaf ⟨1212500355566485, 1216980933735415, 31, 0x12afd1d7602cdc8575456725bee90fda4f0e900ea706d5725d77af11408c116f6b033ccb91e05372f6b3810f6ec5658465e1491b04eb81d14c3667ac73b0e04052d840c09ea8f00a34d2c9a01767f74bf0165356a68a087a366002f9b046c400bd252c80f5c735c547795b220f01fca0f2dc1b6b836361abb867f88106385cc50e865c8b585541d7b24119f1f69c88d4278c60⟩))
  (.fork 1217127909357485 1227169612132335
  (.leaf ⟨1217127909357485, 1222068756766665, 31, 0x137968de40750193408367ceb315358210908419c49ff0f112f60d5480bc02527906522e2b08746feacd60b8285b1402fc1de12a172e4acad4686a3b3aa006bba50e00e283dc820faf1cd0a42d631c9cf23e130856819220a14b315b6577e41f555acc00948b53b683cdf8447221d63d866c1c38d415d06ccb4c1c827bf702f404601baff8004abbf3b05c0b6e9245dbdca793⟩)
  (.leaf ⟨1222798974343515, 1227169612132335, 31, 0x43ae04fd202696331d0066e7611e01a6a254700aafdb6b41f706b5f3c5d2ba036f15c5c78a8c2b2b619760206199ff02a0184edf367bcd1d9c2929e07111622a922b837db6e97805e90038c40dafd4d6b02b56793f04ffaf2f7012856cee3806b0cc51812be6134f02dc4495a8029edf3858468f162bc01673559680019a02d21c08a145c45d8d233f8007055e0e8648074f0b⟩)))))))))
  (.fork 1227383759201235 2485809445566485
  (.fork 1227383759201235 1848644001798765
  (.fork 1227383759201235 1536399113132335
  (.fork 1227383759201235 1378756030542515
  (.fork 1227383759201235 1307126628288765
  (.fork 1227383759201235 1266633555666485
  (.fork 1227383759201235 1245719296954585
  (.fork 1227383759201235 1236955421176415
  (.leaf ⟨1227383759201235, 1232798974343515, 31, 0x3d97adb9f07c8d9b44c191bfc1a50bd88bd4d46acdb99690974544bd82d30ff99e00589bb9180c4384a1301472532ec18c8bc9d607d556b300206d2eb7508f23c45c47197060ff037c8729843cdb0b2a3208fb4ddacb1b3744fc2c883715ac9fbd9767642a8c934802a720958c035e41f69854d96249302a05152d04f89cac8f06d08f63cc09cbabb1a1cf675b53822a3cd30d⟩)
  (.leaf ⟨1233034343735415, 1236955421176415, 31, 0x423571ad0235fa5ff02efe55bb32e7f984ac425d8609c007ca3708b413bf1a338195b43ae4c03120f7a0086fe5b540177cf7c9d06a74c26d80643cc9ae2c6f204d304a0113dc114c767ce140a46a55b719981ff0d4035a4e900015e3c087818b3d2ee200d693a4000de884d8426a7d0842081dd8927400d693a4001e2cc310000d693a40025b76dc9f09ff8bc1d422021691c⟩))
  (.fork 1237106010739765 1245719296954585
  (.leaf ⟨1237106010739765, 1242343233333335, 31, 0x35a4e9000c2b0bd77c4d547d8940f8399653c598a3f17f03ef60cfc84af8b91ca22629788746dfd545e004152c9f3425dbe144d0af8c58b1c38d11fb6907414943b410f29e0f415db90ba6c10b900f4f05114e0f6408033ce49221a0b7dfc290c45422286f9106640cf6e497a02075494385df538ce711b8f631a446b5d1c0303b000f3e41e62fb4b954cbfd5274125ddd008⟩)
  (.leaf ⟨1242424233333335, 1245719296954585, 31, 0x393b5374a00d693a4002970a09eb023611f3b81312c8dfa069dc1b2380c1137cc2073d3f397c33ec7b84d00a0d031b019cb978d31961d3b0ec10ab20db70177d3336c7b70f380600dd977df0088d4505e0d81d0c6b81f511466d1b13bca7384468ceff40a58717c3c303eadc1c00d693a4000578f021e062cf4bb88035a4e90040ba92a81020ff2fecf019ef560b4035a4e900⟩)))
  (.fork 1245986831057665 1266633555666485
  (.fork 1245986831057665 1256430416632515
  (.leaf ⟨1245986831057665, 1251173491642515, 31, 0x95625710027c2ec4c0c0f25173bb23bd616fb0036e3e2c606a5349d205f76f800409f93e6f5c669708b8a032c170b7c20db46ebc105a420e180655ed8c40038e98cf8302af8e0a03f4c5caec08227b3d90f7662b52437338c5221f690940243e77828401f606e56340cabad19606d5be0d6cc0604d93b0e1b0fb3589b409410a0da453ebb40454c22ee0cc5aa427016aa0c553⟩)
  (.leaf ⟨1251345556666485, 1256430416632515, 31, 0xf9dfb12590bbd786c7c220270bfb06ab31c12c62fa8dfe2106a676e48001a72d6d054ddff3a456cc10662079fc04a4405df4ccdb13da1359dc21c97529524b0d3e224b8cd687f0163580ee0406a2fc0eb0dcc81e64002db9c89b0572c514f4311061ba5014b2fc6345e8426b3703420be080112b3e2a31c6b51dd1412ee67c77017db64cc4deb80da4c106381d8c801bb3c2f5⟩))
  (.fork 1256666865160235 1266633555666485
  (.leaf ⟨1256666865160235, 1261238196811235, 31, 0x27bda66ff01807cb4001f188d660014e0641004210d33a13f6feff91c2bda6ab2a1fbe776bd00020961251717604d741039fa43a0e2764195c2b9ecf9e21318a988a0902f3a3d3224fee4cbc424b996fc0bb02017bc0b868a4ab0357adabf45f4bc6246031fbcb61c00e85a2d80138f538d411419d90e0fd50bcdf878405c248046da72fa802657ace41377f801f80d1e9efdb⟩)
  (.leaf ⟨1261278943467485, 1266633555666485, 31, 0x15fe2bd4f12a9b0556492126b00c00503c508c5854cf2563373d5ca188cf68469c07780a79f44120cfd12207fd721b001e05bcf5004cb003081ad8b53a90b18f421e48caf626bf02c12ef1644ec820fc310c2dce20c27d34d0b504656c09ec13900e66117db03baec2767f5e9f15faccdc1448cf2aa1019e95e26844a70ce7b004b442e4dc694b0f42909c0491ed8051a09454⟩))))
  (.fork 1266638323854585 1307126628288765
  (.fork 1266638323854585 1287578666766665
  (.fork 1266638323854585 1277460005632515
  (.leaf ⟨1266638323854585, 1272065107313585, 31, 0x2b930915218f949cb740baf64a110ef9716ce068a4c2bbb17bfccb2c427787ea841006380e64679c235cb01ae8248f02028074070f2ca6876c247904e1e14ee136b60739464b15081013519c2fbf1a9b913449c46fc6248307fa183c2e774c5aa7769da1043c350cc0cb235bcb10bd07858c2c63da0c00f67426a28e3da2f13402c61e44f000fbc7f6212e783da5c37343421d⟩)
  (.leaf ⟨1272133933467485, 1277460005632515, 31, 0xd1b53742412fa4edff81641f65d90e9aa954c05a65bc87b252973ce300be818f5328dc4289c04e1dc8b5e097e506bbc56f3207eb1c7cbfb53800abc76a10094c0dd746c0edafff0320b4b81074fad819f08fcba14c43ac87712f17bf9b73106bbf245e40142da61b485bfd2349002c06ee140eca4ef7706dc542f4c2dac2b5e40452816584176f755bd0b6ed050582294ca8b7⟩))
  (.fork 1277754915632515 1287578666766665
  (.leaf ⟨1277754915632515, 1282345084367485, 31, 0x1f087d22200a25337d022fbba356037df8c3b00dff09d520ad05aeecc2615187a51bd5a3eb2c5327eaa2705fc86a7284a5ca21630a9e5e4f8446d91209601fc20415036cc5dd861df4ec0fd8148b30b751219fa9b7848c10dd590a3643200c2eab171f7001c250a582df8d632d0502b2d6443c47c0f360ed33bea5cd463275b4239c1e853008e71192d0f0c578aa850400f913⟩)
  (.leaf ⟨1282616240798765, 1287578666766665, 31, 0x966729d300d693a40021e66fb00113259482094fdbeb3806175d9c845d2215f9f00d693a40031dda700d130fcaf2f4253669ce505d08b25100947d7938008bbcb4801ff219ceb06b7e24d50e4e3701f705c466deb404e4b59320bafd413141e746b4001c3c19e2e49e210da1216400655bc77fa2ce9c053a304cd07d6793abe011b7067f074eb75eec073cc72d7c5fc9ea2af⟩)))
  (.fork 1287703444467485 1307126628288765
  (.fork 1287703444467485 1296553433333515
  (.leaf ⟨1287703444467485, 1292098534467485, 31, 0x560220a5201f97f8e9c2bdb32d0d23ddc1abb41a1fdeb8e02d82f45443845d130d0b9202e1cc2540be4000121f5e68844b4c1ec828b4621bf0315dcfddf0464e47c6020472c7a306f2524cd80939c9887034fc0e03c61198935b011867fb741d6f1f7610750a1baec6f5519efa09173c22c0737c5baaf32566ec6d020c3df76200a94270080b4ce74da19e4919dc8123d14911⟩)
  (.leaf ⟨1292209639586415, 1296553433333515, 31, 0x29c875dc002f71cc900803bb8e303d80fa9f084344ae1502f550e44408b7e58e300b465a5d872efec7a1075d97af1010593481914aba43ec40f4bb44471301b38030443d695ce03a78ba224621246d56086165e3ac7908e0e8003323661e018423dc7003ff1427f02133c0329094f57a0b4166c8d2a9004e3e4024fabbcec320f3956d47130aa4759800326595b4016f21ebf⟩))
  (.fork 1296578666766665 1307126628288765
  (.leaf ⟨1296578666766665, 1302625744839765, 31, 0x8b3fd12708772d1070b216a1390096efa76c40c5d842c21eaafa9984105553d8c048bd333f0744c13afc10761e7d242cda68d8a23ca17555c1d1ff448911b8d16c340d65503210f94599c0c1064624ef0453519d2813b5cc4734b3264767854506277709502f90005e560809300617fad740a888cf340c814f31c44173564d716323256c818a0c01e227bdd7f94d34e38632b⟩)
  (.leaf ⟨1302729723349765, 1307126628288765, 31, 0x4c4290a4801fab99fa8061d099231b7731503c21e1c955b0cb7f38edc5cf4b83c5005a7a6bd80dc05ec9c17f8316934075ff61850772ab2bd4755bbd19307826facdc18f47eb52010a0928506ee039e580aa5951a4419c67d1060003943c8824159ff9c1661bd5b0889c695a530610e5c98c281a53cdb2b061a21b45255dbca218818ded10117aca766021d800bf831f269351⟩)))))
  (.fork 1307142541542515 1378756030542515
  (.fork 1307142541542515 1341345556666485
  (.fork 1307142541542515 1324808589249765
  (.fork 1307142541542515 1316248888823585
  (.leaf ⟨1307142541542515, 1311752619042335, 31, 0x6c2c2264b0c6ecc50180c997d08f09e7c65340264b2e2ec01536e6a0c28b308dfc0f36ad260c18bd59e40111f093cb02c353b98f19b40eb71c04fc52581085dfc7d2c38dde02fc140d5dd8801e8bd976305c76c727c2130836020cad2613085e240bcac04ea51ecb4025514dbc0d2a4f0004b32a0a96e1cc634b1ac5460a0be000e32e93501bca53eb523b320fb085734c43b6⟩)
  (.leaf ⟨1312034892686415, 1316248888823585, 31, 0x51d356b300374a846f828a68f1710a7b3d32040d2a8b146089ffdecb05097f3f6500c30f24982441405ee0b2fe17d500768df89e057641ae305eb9ecd9d0b94602a8c1df8965df188af428a40ca3e64791763788ddc278364c580bfd8e25543790e1cba1c7c684b7484886ddf703094e57f82fb635123044f4cc8f40b6528c7c11b3428b2021c8018e2231dc97f80339afa2f5⟩))
  (.fork 1316256796867665 1324808589249765
  (.leaf ⟨1316256796867665, 1320548434467485, 31, 0x3b7f3d35c1566ebc1c46b105b48409682fc7e03739e23ea07c63156282282f562310a94416782dba864c7006ca0df5439b5cbf861a36c0240078b4ee8e5048f3d9cd00e3b6de4211d9ef9fbc12321f9ff0ae4c245481d69cdda302722f6cb05596de3c30a52acb4d828ce06582014bc9682cb69f4f43300c2a804542e60a82c61a6b93e42020ae379f30203c3ec98229c393af⟩)
  (.leaf ⟨1320867293045415, 1324808589249765, 31, 0x23398ed652376fa8dd8035a4e90001e0be880410a2c0ef80181c2001c035a4e9000043d7581c614b8b00e0a67e438944bf8f6eff149c77f71c035a4e90004c35636680b1f6a36600d693a400081f5288f1194d9280800040ffa902a946557c6e4a65f4d02248b84ec01c1cb6cd2a21d7e5b0593229adc00fe5db2949157177c9021b9c27049e1fbec0c099c5942c8613dd67d5⟩)))
  (.fork 1325020413188765 1341345556666485
  (.fork 1325020413188765 1333994325650235
  (.leaf ⟨1325020413188765, 1330299494723585, 31, 0x34ef4785f029991166c08a8958683c6b2b16305fd56b23d1a9eb412941aa9d68d00eafa8bf289ad75e8630cad1344dc0c2daee700377cdf2f855e0038aa01c333406890bb92ca126acbcb6a811f503c3a2402121c60289d7fa3d0881e5d92c033afbc9c052f734fc0243a5c5390c3d35d8085f2d377b91af0c2daf4014272fe204d0bb8c9c59a6c7da10c8938afc8203958a96⟩)
  (.leaf ⟨1330531360413585, 1333994325650235, 31, 0x10ea7e1320d2ef190f80b967a85129427b9224035a4e900078b30c400035a4e9000865afc4f0083efa53401874879d07232ace0208175bbe583108ac5830db66b2404035a4e900022bb5296c10f054e170123666238035a4e9001117e0f48c72eb0d59203f46a35701a572d34807d556b30025d346c5a2c8b504c10053f5ebb80d496b88bc7033cb45705900a117405fd11c35⟩))
  (.fork 1334048196576665 1341345556666485
  (.leaf ⟨1334048196576665, 1338048978942335, 31, 0x24b83200a0d8e89e1300fcfa18d602ee30d590a271cda9d0a95208d143a7dd415b0638b1f7241abf0aef9071cbf2a5c127ab2379172c5387f00b9c4bfd51c26b8c514063d8e62a1b2d729b4c12da1be5f03e5389690160fdec9706eed699b026ee4691b00590304cc57276b9bc177ee3899055d30637d04bb3fd59c95451d3eb00304a949811003c1e800db05467c615bfa7f5⟩)
  (.leaf ⟨1338186975343515, 1341345556666485, 31, 0x15c02b6af0201993f7438db514260d69d57de802e181c8e16a1d637580e67acc0e0c90eb81c0041c0382f01e7736868007da0dbb0ea0d49fe41294542b00af146dde4020df1f271dc2fbfedc028bc305e12d708b35ca38c192e608a7174cb01f0f8d42e072f20eb603348944960c4d97179803ba8a4ce06d3ccb4c40f1f8140311b8f631a40823c02940d1799d7240a33aa3a6⟩))))
  (.fork 1341350204323335 1378756030542515
  (.fork 1341350204323335 1359043879288765
  (.fork 1341350204323335 1349697170176415
  (.leaf ⟨1341350204323335, 1345566666666485, 31, 0x5f5e10000d693a4003248e86d907a21ad0fc0f01646490cecee96f42015467731012f4e670368e0e2030934456740002fe7978016bd94d8c17cec17e418e88c8088139fcaa80029e99099c214b943d30db7569f547e4b2bb8f029434e82c266b03da70f34aeecec217f2f5760de26866286bbab2c7a273fea4c281409efeaf24cb923c0c30d3108632901a74b080e7ea2184⟩)
  (.leaf ⟨1345652314556485, 1349697170176415, 31, 0x68ecabef066574d630369549f700976f85134012a41dc003ca9c283422c3689df254a36508c2895f971e0259f1c01c3964883970aef1508f473f1c714c0aa536f0582d813f77e008d3e5f5c19e3569691b8545978c1b56f835b04ed756968431f14c550e81cd5c780acea94e412c45e34f12c412afc4016d9eacd015fb3b1ec0641decbe0259d5ce480997b6b888019f0caf8⟩))
  (.fork 1349734691413585 1359043879288765
  (.leaf ⟨1349734691413585, 1354489153032335, 31, 0x44166eeb02b4b08d603c117feb3045b7b5f0c35229b2bf056855c81c1e3f906fe10dce7b2c80741245410ebc40775063699e2350b9a7d9844361b2d20a0b9b56e6bc0c0e5f6be1719c604345cba7e50b0fab42437c25a6915cd038eb486d803e26e5e2148f2ffbac6d7e577f11587f4a0c036d07841802523b7f949f155647803eb9edcb849e8560720f99a6dc38e0ebeb847⟩)
  (.leaf ⟨1354502803188765, 1359043879288765, 31, 0xbcc5a81b3df38d736404c56dba70969a7e72483742a40a0c26a992302deac5bb006d1698af01261814ff06a608f33c2e92c00dd10225045d850c2415310879175c2c45952e24a11b87df658432c5aebc14969fff040e55068f20bae05988c703815b7303ca7a63905202b8c870ae9270e9817c0c1bba04b0b240f0172612f9c1e033be9e41290148d00b75af18bc0b7ad42cd⟩)))
  (.fork 1359139938042335 1378756030542515
  (.fork 1359139938042335 1367723174735415
  (.leaf ⟨1359139938042335, 1363272594443515, 31, 0x17dc615c819f841106004ec3b4890ed8499f1c6c4d8ffa004d006cc306d45c901500cc0527c809070ffe31d8136f0082230e6988039da6935c0213ac813031799399016f3ad3f208c9713b9021b7a7499072b1df5d836eb8dd9817444429940f525bcdc0f8551db18679c235cb3b7ca76874185e3d4730fabe897102a9a31c3c0e2764195c1ee9d6169031c646ee8004367cbf⟩)
  (.leaf ⟨1363584033467485, 1367723174735415, 31, 0x864a832e063f85567c3967a5b83139201de8404f7025b915ccdfe15c1b715e44317885d69bc09fa88113026cd59c04f623e52ba0c339c514428c74f2283dae6903982869d21ac073be33bb008fb024e116606a57ec20b2ca1e80c58dbab30215e1f00f010f09738c03a72bfed08efcd50940132c00c206b62d4ea416370c7860035c707605aa099070155638b1dc030259b0d⟩))
  (.fork 1368024119635415 1378756030542515
  (.leaf ⟨1368024119635415, 1372960296954585, 31, 0x4bb3c4f931d5eb2b60c3928fb1220afc7659f40d8ec58712a46fd923424a262ca70a75f0e35861bfc6b8702b188e79c69a481d97048342fedc8da3acb83068455b78448140758111eb8fad8c0e1b53c2a001b0f935432fc54520021a9aa524279f194d016b9274d90166af275f16fd0b98688020fce0906b25f85ec1799533a6224d57ca3024873bd6b0f6b05a60c0703dd360⟩)
  (.leaf ⟨1372967859201235, 1378756030542515, 31, 0xa71a6bd2278c7b50d017d5c4fa805a6f16cac088423ff5259205bec013481cc560b5c2c98742039f3f62129b0e5ddc07dd722380c1012edac253a5d44c08c490d6e412d913b2a11b62acef801aeab77005cfd23a2055759777f1fe9fbead8b78dee92547c9af9728032ce15b70a9df238d419797399105b35a5a680e7354d663a0e73b320670ce1738148807a0509e60c1f29⟩))))))
  (.fork 1378843085839765 1536399113132335
  (.fork 1378843085839765 1454956423301235
  (.fork 1378843085839765 1414860637954585
  (.fork 1378843085839765 1396008534467485
  (.fork 1378843085839765 1387800125656485
  (.leaf ⟨1378843085839765, 1383033432333335, 31, 0x359ef5ccf221bd4e5bc94e51824312b734be841478bb10907d39032644c1c318311530514a900252c2d8405fc86a728468e0fcd10b9202e1cc4d1ef03081af18026fc3f44e02bc014ff40b8c56d6a0df7053798fa080665cc67306c6a0d104268234feb10ffabd83c1cb29edd005ce37d1c800a875396027dcd754c16bff6ebb15fd2df2400f3cdaa9f11831bcecc1fcdf998d⟩)
  (.leaf ⟨1383162096811235, 1387800125656485, 31, 0x24043c9740b9eeea5880966729d300d693a400051ffcd9a02a170701c052f04a0c0613ec110c398b61518081ecba18013a0e21d91bde3e63505d81ce5180fa79a0b80151665f8625a0dc0e2c7c2ae527d1330acc9c84310447e306108f71c02b07096bc0a9d0cd7542bdc495ae30de8de6c414bb8e0c900adf93b5c25142e1a41266dfc07877335a57d0d12901df473daaed58⟩))
  (.fork 1388212313323335 1396008534467485
  (.leaf ⟨1388212313323335, 1392132541542515, 31, 0x24ebca6d60833cafc0024d8535d2102717e7d822da3e7b80003757dd41045d3e7f11e1fc61601a1fdeb8e00c3196928609891d59013e8d12802e902c48e080ba365841c10f287e16bbd08d543309f49d618ff27e3d400ca2d45e0811cb1e8c250312bbd0df9ef70143e2ec23a80684b307ec12fdaa9070f3a6f76e44d8455d2134f3220b98034f281390f872c71e4261a2f63f⟩)
  (.leaf ⟨1392232988823585, 1396008534467485, 31, 0xf9ee45bf1e8de4cdd022698d72d0462d36da020f6765ba07b3115ef83c863cc950a9244603428928664a204a1dea7c438ce9c21024e9be64827b75e6f804f09a57bc0517f728d204f4f079c01797ef28046a7fb5000348bf58109630e06ac49f8447130cc12b717c247a292360023ad2c140666add0b1e1f3d5008237830c20160950fe8c6eb5273c501ecc31ec812e9d72c5⟩)))
  (.fork 1396183600739765 1414860637954585
  (.fork 1396183600739765 1405714455666485
  (.leaf ⟨1396183600739765, 1399303739586415, 31, 0xa24be82203c3c378b40dc3c23960eaea522800c6f9f9ea0296da108805b06161507cb80f020116d4d60b08568140bc34028314f0685d258b01422f4ce90303a2ea44462052e400b56100c2045a7c659c050f097908260cf4f0b0e1b4fc55873a585cf5109e012d988593ab8d809326b92d0114a8553a06c83966c814c47cbb60dd00375a40b0a551a5004d55c8a83ae837dd4⟩)
  (.leaf ⟨1399308362045415, 1405714455666485, 31, 0x541782e381844125d5c63e1bccec019633f83436cb45ca70100de62341c584f56210b7806910cdc6109281e8bfd1d4056498b9c31b56bce3402647a34cc13b2cffb94b18f113d2016382751c12a3f3a74076188f908b3f7a814d08ed6cd748aee589846089d98725c2f400019e1531b5b4ec3e5cb71f70657ad19e867fc083890dad10608436f1be1402168f188b0510757872⟩))
  (.fork 1405880020711235 1414860637954585
  (.leaf ⟨1405880020711235, 1410191140798765, 31, 0xdd35927b17d47734ac0507f409a0f4a0e7b6043af1c54d027ad3441823255071f09b51f8a7c2c2bcd2cc0b9fa3eb3ce0f4f9105081596419099d23cc960757bf0b4c046fed18401c0f74d8004d4703fe0a37c0e9640bd0451ba1a42d1dce81b72126870a9b0355c00070f4a7a01381e6b4c0eb0ad2dc128807f25c91b24c42007f30d8c84337e6805402d5a6f950a99d433cc⟩)
  (.leaf ⟨1410430015656485, 1414860637954585, 31, 0x94d75bea9060d6f0bec214ed837000ae1b318414ce41df103eac83b5cba7cbba171970313da007cffd9db044a1f665c026aef440099b33f69048234702d151188f68c27c45e1283042f9dba8058772e2a1345d8835809296bd5f0805d5c2200af6625cb0269afa370e66bbbb1100708989cc16bfe706f0ffffd78fc1a4b1ed2c0b2ba29dac2f23eb585107218d7040e63770a1⟩))))
  (.fork 1415068009357485 1454956423301235
  (.fork 1415068009357485 1434218901798765
  (.fork 1415068009357485 1424450903423335
  (.leaf ⟨1415068009357485, 1420548434467485, 31, 0x21bdee3610f4d192cfca76441fa81c720655d4ffeedd13505da17ad9c20f258bea107f526d6c10ec9b0df0929d4542039eeb280c0b7c5c156420f7bd7e10150e080e00c141147f0a37e9717002e09a32d11958e82e845657a08204e22703583114c49f41cbae59b0c2551eef4a022a74c21811ec06b142a43d9c8604f06c5382287e5a35241873690dd138c96994487d3183cf⟩)
  (.leaf ⟨1420581644839765, 1424450903423335, 31, 0x37a87d9a0cce29713c1b1374e06040cb80ca08c86efabd0e7d25662c0035ad5c21a3661d18416990b4f502c21af5502f9ff40fc05950b82e8a64d8fe1e07067691cc096b6f05a24fe0e2a7c47152fd03005b0611b0017ff2c58146c5dc2b4142ab340d0fe7ac9d302090be9d21197af92bc0c445d4b406879d0cf0019434ce8120f6061d807d74dee306d778ed785eaf0b34d⟩))
  (.fork 1424476544333515 1434218901798765
  (.leaf ⟨1424476544333515, 1428981110739765, 31, 0x500127c51144728712436956e2c50a5c03cd98534fc8b720059881934025a2acfb0bdf9935002040c35d107839effec1eda5394100c6ad40140bff7aa6b412bfccaf83327718c90a7cb6cc342a72104150e834c1fe441cfb762a07a92e50d81d4b729f6020190fc3807cf3da3c04a89527500596a40ba20cddb2df4803aa147e07f45d6d844fa4659821630a59eac625d0d8dc⟩)
  (.leaf ⟨1429207423301235, 1434218901798765, 31, 0xa142656605f917f8342879470170bbb99a0341b7963687040319f6a000b4362200797a484742adc45d3335237dc3641168fcc50141391634860a5e9ce51ac4d45c1006cf16d1b00f90da36c06f0b286216d1c37f480372738d71dfb748b6507b54a093116b4ad98cb965d41bd27a62c0d744ae64b0c206088c8ae414ba036e6054df4e1a40a9f904850471965d28230bc857c⟩)))
  (.fork 1434674519042335 1454956423301235
  (.fork 1434674519042335 1443877982854585
  (.leaf ⟨1434674519042335, 1439401709635415, 31, 0x8447d5c2014e4820ac6ee0d77ed09f972000832813035709e9ad00280a570c71b00eea2933815e1519480c495c9108326f892a70a4db62d44016192bc509cb6ac4ec01036ae8b01575b2889607610ffb0f228407ac0f106c10a43a4aa5d8018672ae0c03a6e0490499081b5e301e8ec9cbc294e9f5de106ea77a6417ec083a5051aae8278341dae61d24a77954ac227bcf766⟩)
  (.leaf ⟨1439679566766665, 1443877982854585, 31, 0x1be84c5be00a2571b1806eb545fc0b9b1e49e4173bace7c10e3a92bd43fe40185a03376dab841624123c10074d5574c1c30fd4ac1a2393a9741f213cdcb07bb72e4404cfffa54d0493d9f52035934aef40f546d72f804aa0d9700c4428f5280cbc4d5c12044ff592452dd23e4e0e568484e0ed6c685631c550d7afc0a141f0450322d87da03687771f410572ac4d436b2163b2⟩))
  (.fork 1444169505276415 1454956423301235
  (.leaf ⟨1444169505276415, 1449582174735415, 31, 0xbe01a2233a96859c8830bf1bc3210ff9e9b9c7ecb2090c0711422ecc8727b9efa075b67b6f026c0405c70c96abcfe475c77b856113577b0084b1178d3c0e90c595948e8358cac182be1a2cc4eaa442a20d35967b80019f0caf807fa013c2036c26c1c615c88838142358b8b50018607f5d81edb08ce50534b229340c9e0226a00572bed009432f448818362fe4f41a7214ccd⟩)
  (.leaf ⟨1450505966532515, 1454956423301235, 31, 0x9a47c0c10b20b1551c6dd20352b0abd6c85b428fb1110600537fb068024c65b1c033022b61062a3084f2130d458a9c1ba91f68c09fa1c27d45c9e8cf320d3c3a6834171b7ceb607791913bc92cc7368801e489a85802152b8490b742b50a02958de97609d73acee84f13efa8a01025387e03837f2b1a0505703120fc54609ca14bc93e8d81b7ec97950e7b4aca485996d17a0⟩)))))
  (.fork 1455168009357485 1536399113132335
  (.fork 1455168009357485 1496008534467485
  (.fork 1455168009357485 1479461204556485
  (.fork 1455168009357485 1467290521176415
  (.leaf ⟨1455168009357485, 1462088569942335, 31, 0x8875df18a0d22f83078030cfc58d1f98f43f8c832610aa2008d8b35d48960d26e202cb07df3c1826522c00186956a1c0072a044d01c72c766494e9c46223305de5db8efb9896ba10794bf33c186eb731913587b47a52423f9cc509514ad8281c0ce577e0173aabc38132d8ba1b3b55e705140b6d71eb7285c729c58494c0edef00e4332f389b5f5f5c8184b2895ac396dcdbd5⟩)
  (.leaf ⟨1462196564276415, 1467290521176415, 31, 0x28b66a424064d471ec415f3ea8ea0abe226c80132f529bc15452d2b5c0d611cde73bc60f9114066437c4d0a925451ac537e404c91dfbf1078453c0054380a2f2ee760018c6ebdc158eca0834114e54ebe059593348420b2ca1e8231a3c13008ede7f876050a7f169c35081beb00c5dd2d804428dd86bc09877240004662cd73c0062925c5411b285b8f1013587140d0cf745d6⟩))
  (.fork 1467290705676665 1479461204556485
  (.leaf ⟨1467290705676665, 1473325584735415, 31, 0x23db0563f00d162d83c5d424a7370242cb4708465a4b5af4790d483b86a4d2eb5018593fcc78624aebdaf15d54f65400284c77a00cfb5fad24188af960021ed27accc3d737cec71572649e34006c3e4d501216841a45408ef02c0fb267bea43cfd38dbe012272c0cd005451aa90318a06f401c4be477c17f26aecbc6a517cd6f046245289c7034cb1ef0eb4a390d85de4402af⟩)
  (.leaf ⟨1473704097576665, 1479461204556485, 31, 0x90ae6b7a3f69eeeeec2e99c01e215d0beab6c35131c05a03e744d69c517168f7f07f168155c34eb50cb0061e8c8a402d70b261d12f70009bc01de013a539343ef0e075ab18da302bbf02bc4556fb687504957f7c3845ec8f3fb066ae4850c1d5330d07119176c82060f7b282909352158ac35ea208351cb710f40c43f13c7c61234238b7c289f90217118b41f1b09b25ff274⟩)))
  (.fork 1479481324233335 1496008534467485
  (.fork 1479481324233335 1487936154188765
  (.leaf ⟨1479481324233335, 1484057399260235, 31, 0x1a3a3f42e10817b14fc05794f9241dfca1fcec5e13d334436e1fc9cf80b0b82c470018591ccc11a7988e247ac0017b013fbd03180707253aec1c03cc65e02ed09f7bc0a392b9a903855c74403169ed86507059d6660182d964a90d858f71500c1bbe04738f9be58c88852cc1780fc7623e041dc35f9a0023bfd1a3c54dbc666c02cef4993c00fa151a3039b2029f400247fc7d⟩)
  (.leaf ⟨1484112924656485, 1487936154188765, 31, 0x818c026606aa75a3400fea1a6361090e142a483686214e07e34d2b1001329fe560aa6cfb3f8206a872a30ef98c6f2c00432fb62165b20a3dc1168cf2551092ffc0443047677a1052d47a75031299d98b1e706322a06f89584d210c4111f8c066078d7112069077601f42bfdb8005c5b886c45fceb04715a8372f54429191a04051de5982800eeeb66a0bbeb189ac0d99d8cec⟩))
  (.fork 1488023608201235 1496008534467485
  (.leaf ⟨1488023608201235, 1492361676145415, 31, 0x2b94888df035eaccd4c1c4cbec100b6b81ebf045917ce0a0a585736b03176dc61902bc2d9df803bb125f701ce6332041fbe9cf2b43ee226fd0a1d94b755263f13b664734b2889d005c79fb74201fa73e3044222b32811846a4220c53f7bd483f02056e509e0d9e038466cdc36605e3f7fe6443a78be350440889b580a6dbb8df0cebbd8e68270e91068083d6359142462639e4⟩)
  (.leaf ⟨1492475033301235, 1496008534467485, 31, 0x2b2ba0fc4120a8f4f3423ad5d54a09b205cbb41860e262b060d3b1fe05cd16380501a8f18dcc8653a79090af45d60e01bb36f77617649595540855a33a60f2527bd5c6da6bcbd5001084a19416beaabd104750e8bd80972dd4dc16c8f0bffc179fbcccd03ce1f822005f1c2f6904059f503c10bf7bc24019bd500d896554b453034bfd1d7040bd216ff021f6d9d442647c6fa3⟩))))
  (.fork 1496470054188765 1536399113132335
  (.fork 1496470054188765 1516290266313585
  (.fork 1496470054188765 1507202829823585
  (.leaf ⟨1496470054188765, 1501047985343515, 31, 0x33f82f1103f3bc3f600d8ad1b7026e7363dec06ccb35a80f10d3b1881054b27cd02f48a73ec18c58a73e0a070af31415f48dd8d0150e82b402c86c73ed241dee7b24c8fd127860130bca0b422ebc50e740a52cf3b85990e505b050f097908260cf4f0b117b7b18f05aaed10ed0cf8dc78a80c7de65a80272bca95c7cba5692b01fd2d55683e13efa850fffc8a8c8003e821d9⟩)
  (.leaf ⟨1501190266313585, 1507202829823585, 31, 0x52d81ebce009fe40b8435ff663390303c43f941b75ef9e731b2c896747d357f431197458f7cc30cb02363001d936cec35709883725a1fcdf6459c9276fd0c0b2d9d80245774de90c59f977808d401837d0c9af87f904d17aeecd3b1fffbcdc0cfcb6ca709bf46e1147b6c2ce830065d6b09c07d00e85a26a0a9114479993286906b39ad1482999bf81b0bdbc45b944c3969f6e⟩))
  (.fork 1507420684443515 1516290266313585
  (.leaf ⟨1507420684443515, 1511907914160235, 31, 0x215834a5706bef39a287f6602f2f0526c36f240426d923304e8fcfbd8104768e8c03d729a768133935e3c0099f7a104410926faa08fe6bf13c62f0db783290f6fb1300ed56717704b22994a4417cf6fac108c0b7dc80e559c046065490a36c54a3217cd1a616682200223e4f112550904af09594f655f069dd61390320d9d6810a398abd742e39a6759250256100c0e4414bed⟩)
  (.leaf ⟨1511959884343515, 1516290266313585, 31, 0x1f4d4c2ba1f3e7ca62c01502e131024ae2e77c559a685930cb14c9e3c3ce39206416d3571a7c2fdd967bb12e833e9946a6568b6703b940fe5c3e5a4688a0986c9c78c44b64471709e8aee54c37b3b56a10b197876300a1bb59d0072814a3f0070972faf24ba0f8ddc036b14ff01ed0060120097f0ac0910cf6631ec79d6b6c90091531750c1c54ecafa031b6be26409296bd5f⟩)))
  (.fork 1516355084367485 1536399113132335
  (.fork 1516355084367485 1525132014160235
  (.leaf ⟨1516355084367485, 1521448750798765, 31, 0xa8e281b1320cf7d5bc6927b31d801d162ceec1b505145b03dd5dbd480dd244bba0b16a97a6830407c6f304d6eff134d3b63082706876dcc102dd8583cd0db77088b00a646949a1c834cae240384c78280cacc0da4c490839b290d377c597cce763ea750ecbb2aba4082cf67e113f312faa80c1c4309e10369367b43a3fe276d0a398abd74a0976c70b0c1658948c1806610ce⟩)
  (.leaf ⟨1521732746967665, 1525132014160235, 31, 0x1bcd93ac11a2922fcd46fbc59b1a026353b228037a87d9a0af9155e0871068e11c2b117685845544489540656a7ed34277b7a08d0b0fb5df200fe682145068eff30180c4ccccf3021460836004a27b18700df6fd24c08891698e3a0d1521f81241f53400472f32b0807c0ed9a706562e6f4c142fbbcc7005b0611b0017ff2c5805e7408e28136ac9b9604b928f1dc13c507516⟩))
  (.fork 1525419575766665 1536399113132335
  (.leaf ⟨1525419575766665, 1530189874343515, 31, 0x2f91eaf205f9667cdc129c9566702e8ff897401af6c32b0ad962e999e195d937305db01ab0419eb96b1800c340177410cbaa3170f041d8d740bbd411a7181870c5106e5b2248100e8bfbbf00f1a2fa7001ea59982062dda504c296a099444519b0e32f07485662dc18e32408a08ca8fab944d203be1211ebb7eb301c4fc67382da682523402e6158d80354e2856007e568115⟩)
  (.leaf ⟨1530632744032335, 1536399113132335, 31, 0x7fd87d9500e1f962bc1a946348f05059bab3858a4805ed0676a5452c4d8bb1ef802cad529d425c6fd298064dda917c3957c9fb21b8b0f8c0485be491f00433c1f220b3cf3232b2eb45f04c040463be9409216c36ec0e06c1a7710a76feb6c44296336812607104541d190e97d03e4edbd14e010067ac0452992f40186379d5803728bdfa5194871ef302da2c4e24c70b72cd4⟩)))))))
  (.fork 1536691456566485 1848644001798765
  (.fork 1536691456566485 1699490544433515
  (.fork 1536691456566485 1618185176650235
  (.fork 1536691456566485 1578434686650235
  (.fork 1536691456566485 1558110505276415
  (.fork 1536691456566485 1546651759942335
  (.leaf ⟨1536691456566485, 1541875757666665, 31, 0x470e16ffb074693d8f85d77b9af604cd2304fc3be7ad0cc03e29d88a82effe0e9c1e3c2ced0497a322d4810b8b4198c0225f00da128e6228ac9c1ff7f4a05abd432f0ae23b93f31ccd5c54109bdd67ac905038ae1f40491b845624357b9f18518cd85c802142edd1c40ab8bf88067e21b2b41b2eb29d0061e51665403373cd9306d9ba55a405626da7b0e13d13e1c3e3b8654b⟩)
  (.leaf ⟨1541889494723585, 1546651759942335, 31, 0xb39d32c48048eb98f90295ac653302be5820f02d0a352911299941274065dd41290efb1177fc2210297aa1226a3560870c03c5c42486666fd418a4c7747093db912e80c4a6414905689ac72854928eb3405a5af86b0391b179db025d2c3308321959a810c44694b3023f37af550086143d2039292c23511f03c3d18848b0711a20586c8acc1fdf0ac9c223029d74006bab120e⟩))
  (.fork 1547303086145415 1558110505276415
  (.leaf ⟨1547303086145415, 1552755028042335, 31, 0x15a63369704fd898ab085c9f976912f66ed9c4035e80da203a3ad0734978393475044303e764239047d46031e308bf83d86e6e810775194f20384d20dc208b93c7ab41fc1e12a91515b136348959c26040ac8b57e2809722ed350f40490ec0408c2901e01f9e72f0c096ff68ab605b05374448d0143be17393ac280035d153341f92e4039872ca9909f16e238b9ec1aa4dff0e⟩)
  (.leaf ⟨1552891465532515, 1558110505276415, 31, 0x1208974b600189da50c0e533988d2c040d3d1c51bc55ca903b6d720c428c802a8d32aff6cb4c374ef90581e19d902a4332f695cd02972939e009d152d250c1d99863c364b53ef2030909f59805265d7d405af222c9051a0fbd05035a8c9490084079d1a0d8503270405c7287bd1fcca106103281c9ff519917ada8c3956005c053c20edd3017e02ad790d0b0eed285de81edf9⟩)))
  (.fork 1558116377867665 1578434686650235
  (.fork 1558116377867665 1568288933301235
  (.leaf ⟨1558116377867665, 1563853835650235, 31, 0x1b503f14c0589b1f45c06511bc9a8752a80fc8621e19f022338181e480875b7e6201492891d82287d175710bbbb3458067ceed8b049c08f7ac3932670c3100bc9f41c23595e4671b15986d7c28fe32bf8036a69f1b4578b379461022d6687865f1df15209ef5867683560a41b3071ca3382c2176532130c807ec3b8cc49ead8812c919489c3c088e9600a835e2ad0010062b0c⟩)
  (.leaf ⟨1563909106576665, 1568288933301235, 31, 0x7bc751f811bd36eac0c2ae51aca6060926f90819e7fa4d21b7532476415327b76a0d35d50128327035157111aa053700934b352d1858da20bc2196667fb038fd274445b18eb3130d0a1939002cdd2adb407c4b20cf431abe55060596d532d46db56fc0402514a9844359eda45204f37e16a005e0d550f2f2c5b7dd0014b646d00c05488f6c17e51212015c183d9a807f12531d⟩))
  (.fork 1568410413188765 1578434686650235
  (.leaf ⟨1568410413188765, 1573220553433515, 31, 0x610b24d7b1936e978f026b586f6d060c8dd8aca25fe1b6302b7503cf0076ace63a25b4c1691c0c52449cf033964d5ac17c9c98020b599f9b2c3e67c328f0235c6758c6bbc5c524044a1f665c026aef4400a7e9982248190ea3e405a8623db02e57d760b0236e23b4c4ebbf156001428ce6c81ffeaa38907bc2ca1149023f1e293023182e9841c5c92570a2b998d304370358af⟩)
  (.leaf ⟨1573366349201235, 1578434686650235, 31, 0xe26fced10089675e2433005825c20b51440a89cb927e1713a2fbc9e82f292dbe003ddf90d543693734cf117488e4941d6d817ea304f0197c42acb04d0018366e08e04d57043391679a25be0121c5bcd500d3863d382dfb72ad9149b7999b016e2fefe909b3f57250548470d6303ed406b986c2a24bbc092f46de488c08ec0ba0dbd34ea401424c0d9507c2fdb8b4234bb099e⟩))))
  (.fork 1578457500739765 1618185176650235
  (.fork 1578457500739765 1596106308586415
  (.fork 1578457500739765 1586818712132335
  (.leaf ⟨1578457500739765, 1582869884343515, 31, 0x64527097001063438700fefce1810274441be816837be020740f3bf7852d7a02ce1ab9408c2006856eb610da29c1db43d314955a02409630883f7f5f575008fe9e37c3d2b1d1650f43ae36004d7818b8201264f926d5c3a8f515165411330425c47a3aa0571fe2bc8090ae6b7a03e96e0f742fa37607f0af4e157cc54b7d7d5c0530d1757411efe23dc116e7212e4409c45251⟩)
  (.leaf ⟨1582967240798765, 1586818712132335, 31, 0x3181fdd5d0f3b3aa6ac10c7f7d28045834f484114744103026eb5836013b37255b0b8af65d0c04a4bcd080dd082bda008d237d0c22c49c1ecc04959968700fdc7b6605d9803bdb1ae53af520be8136234037bf98a0c065ec157a0f0cb412280f971cb370173d944f42efac626b03667633b05c58c30a533c1c979a414dbf8035030cd176d802b27880a025dc9c91c523426da2⟩))
  (.fork 1586819416632515 1596106308586415
  (.leaf ⟨1586819416632515, 1591839290364585, 31, 0x1b60e2d3c05d6c6af006c08fe7cb179818eba402fbdfbbc17c770f4d490c29612401bf9d19444abee4bd40193fd9fa81b7d9b0d81772131a602e2fb73180295c987c41cd86d6ea17ccf5164c228cf50ec2556b08dc8027a89ad30963fa6ccc25afe18c615991f34ec1c30148db206b15c830b2fb39516066c8ea2b438838e178202008c8802f7e64d40077bee3ab00b224ff3a⟩)
  (.leaf ⟨1592089319823585, 1596106308586415, 31, 0x3373cd930bd964bfd81334e34c11b83af8e3c46b83b34f165b5a8cb41b98e5cd00df3961e0c409a98edb1017fc79581543118220499cb986c59f12923409b5451b9c15bf8a870144c19f5901f508031208806b9024261b1200a0062a1dbe840ea24c5905e7ef33342499f916a09736892242f3e9fe88054cce169017b9066a81e87dd4904120fb3b9102c7b4fb1ca14776bd1⟩)))
  (.fork 1596675676666665 1618185176650235
  (.fork 1596675676666665 1606665676666665
  (.leaf ⟨1596675676666665, 1602635584735415, 31, 0x51af59505029c43bc542fb6a895e601dceb45c0b6b217232c889482340e7a6ed300cc41951d007098580f0164f6d7dc1e40abf4822daf9f5ec222ce6dd30d5564bc407a6b68c5f0c6fae5238068c5d00431550576103444d12a211d8ea8ec46a4d159630984cfe89862961ea390ee4b615080b73e662e0584cacf48e1395fd9113218fb1bc04028ee8d04f72a99d409a7d84fe⟩)
  (.leaf ⟨1602754084367485, 1606665676666665, 31, 0x218711a0000ee2d3d1c02ea7fc2804fec42d241aae8333a0ae571416c0215b889b0be94392e4237e9ec63056f46bdc8159e2f46c0af0df5ed01e48bc007008f09e98c17b0c74d802759294a01826a452c1c942cacc89687f37d918f7ce5b04002b3e56452f0b7c9700d20c314f0f1bc1b87461a0c809702fa66dc101db852192167443e8640eb32cafd08f7a24e280e5eda7ed⟩))
  (.fork 1606682638249765 1618185176650235
  (.leaf ⟨1606682638249765, 1612728791413585, 31, 0x9721b668006a5e1a5c3734424c10c4dc62b5051929d76840836ee65c12422edb308481c4dc80bbef986b035b41239d036fc586e01eea1695c07eb329860ad4246caccd28e5b5f14d2a69cd06019e3bea132feec9e43dac1698341852974c0139cc4533018fb937b042f9cec410a398abd74bcf84ca5d01aff615a01f555acc00b94f852c42ff72b32b02922dd10897d761d15⟩)
  (.leaf ⟨1612815190364585, 1618185176650235, 31, 0x39b79a1fa054bec39485100c1b4d06338595f836047d9410e15e36be43693c7cdc0e8ff89db416655ab150351abcd0804c50b12317df4440c15718506860ca47f1c1042c0b090c013314ab7864a0f3a3e07fc5222f08f1d186290c4d3c6e38393076fd90c1131ade042ff414d90ac0459fdc02204cdf007df7022c04b924354b0ad221285ccce5b246b045f6d339c4c3865df7⟩)))))
  (.fork 1618345482686415 1699490544433515
  (.fork 1618345482686415 1660633879288765
  (.fork 1618345482686415 1638418791413585
  (.fork 1618345482686415 1628716399260235
  (.leaf ⟨1618345482686415, 1623667011176415, 31, 0x27358a3500863cf1e3822fe70a1b0489a31c0002dca728b059f7e23082be15af690b70544a5409fe2779c052ca4cb542ad1096a422109ae8486df49217b0582c62bcc3fb4560ec08e23904e40e91a70c004e05db8287996b71a71010fe20e8026642fa01ae863490c1ed09c5ee161d05d31c29dab3bab07b8da153d3ebe6f4b45efb2fc0740ef1d567e0aedffcbe41536ecae5⟩)
  (.leaf ⟨1623734465666485, 1628716399260235, 31, 0xc80136e60b7321ed903399df6ef1c653141988719f888905cf3bb65c00c9521600d811f65042ef5179ca1018c475e8502c3e85e08d14a02346c7d203d109502f900013709d84f0e33c6717c124ea6b702a554c424c25fad326717fab755203e2d46ed60709559b9032e0d92fa108ae1e79453c00543804f0ff187c0974fc40b0bd8c7f09c3db87ec84174f08e1b47e49d353c⟩))
  (.fork 1628766255967665 1638418791413585
  (.leaf ⟨1628766255967665, 1632654517313585, 31, 0x50f052d505b9bc505019b8e0ad9114e4a2ec0237c7a1260dc085cc6c1f1d171b2046245289cbb52d378c14a0748c4c51c0f8473098e9f1d740da296854008d84fc7811a161b3110f51bf57c1a0009c530960fb28c02315ad28401896879dc0f769b52001f43eb9f8108c0982d051a1cc3a42d7b4e0900e2e3d7fb8155bfc5e453c454ab1c169291c050c2718b21400864c65e⟩)
  (.leaf ⟨1632823024656485, 1638418791413585, 31, 0x5750acb1b0d4f6a3d9c8265b8c240d0ecdd8341aabd8eda0b742b50a0299c5994305b7342ff85c6677c8016bc03b4c02dff5eeb60313f573586e71da4070c841364fc136d189fc01860b10080b66292b50676a5452c1c68d932b0ab7b02ee4008d05d5612b57a4d2c39a088cca61fb9a961c5518e854806a0e90be47023385693ebf98768c296cfec3a0062e2bb982d92de3c5⟩)))
  (.fork 1638532017145415 1660633879288765
  (.fork 1638532017145415 1650961005632515
  (.leaf ⟨1638532017145415, 1644442140798765, 31, 0x129a0a21f30520778d6016d9b3de5193ac2c9842355b92531036214f1c89b4188720485d8c0a00abfab77414ba84f070ff984ebf608926e8fa0788ddce3427f8cc7be41df2d90312af7a7a86c00389d057176a28f5a445e9a71280429cb03c40e225203c02381830a022ae08c6107acd206500b2d4d48208cf622a34611d877662f6715796c15413d16b01990df1340861c8831⟩)
  (.leaf ⟨1644918889260235, 1650961005632515, 31, 0x171e4807100fce976f005c8b1b142fce29135c0ac758dbb1b6afcf5844bfb574df058fe7bd143587effbc10a5931f89384dfbf6900b2dedd9c29d2344787b81994c60b4140cef908908a3a702894af8bd0dc59497cc286d6a7080317b89da8006748cdd01fa10ac600de2f26ee0aac0a63f40e8976ac60e647f7f542ae282f110716bcee943a03477741f03d427c053ef9af4a⟩))
  (.fork 1651451040542515 1660633879288765
  (.leaf ⟨1651451040542515, 1655830494723585, 31, 0x852ab725073bca03543429ff124049d70622c03576a85805c352c7a41a1842c7a127d2128f423f1bb8630556cc1ca456f727607053672c9c4126690146141e671e70481bb21ac173893f1a82910d41ac02d97a066c005432f01141370ae202b0e803fe04cd85a4b00f94a83102cbf14ecac1eeb40e8402adc1b1b457503c954335e4aad7840406b5af20e1b1444c30090a044⟩)
  (.leaf ⟨1655936696676665, 1660633879288765, 31, 0x409d812831a99a17f302d90b13560ee20b32201f77c257e0199676110816dcb0d40f7a3800783f2b1c41403353da684dfa1165011a86dbe7ac56494306006876523441c9f22d3803c150c994867d7124f0aec8eb6c83092d298601a770172c0cd490b6f04d3f98344043652915031426fc9077823dc8a09690ba8fc90103485707ffffe12802872b92b07be53c6e021fab8172⟩))))
  (.fork 1660743649739765 1699490544433515
  (.fork 1660743649739765 1679165979249765
  (.fork 1660743649739765 1670665686811235
  (.leaf ⟨1660743649739765, 1666155223854585, 31, 0x24b70cee8070da33b942e2a37c2d059e3cdc981c0907ccc082cd214080f33a2f2304580bf3cca813f0e9f1dbee8e10ca80cd5e5b11ef447e8c53040b5cc174da7f7300a4150528287e8e62ac31702f6e005ae98789038c85f09008b70cc5a90e0d38ee1014e064100391f4ef7205d41e9c7047b1e0ada0c5902e27c01c003a040ffb4252889f09b54f005a792a2dc19d81b8d8⟩)
  (.leaf ⟨1666169204323335, 1670665686811235, 31, 0x122bc7cdf1472f0a6f81bb28344b014d67f6e431fdc07250278c7a6a8076e6038115f1d7caccb9c09592b14eb17747c0d6f4cf53006f127a48085fa74c201fa16ff48637021cba0cacebc970c6742dafb00de9889a40d8c6e3cc2a430887100e459db6d12ea0d80e044787eea713b4b2df000ccbefec5020c32205c2996c8c410e5712e7306426e902c146e65b4ec0c86c7109⟩))
  (.fork 1671115120711235 1679165979249765
  (.leaf ⟨1671115120711235, 1674510905632515, 31, 0x9e6dd5940bb8e860ac12251fd30084ea1833460e21573201f3cf68f04814b46de034d19d1b0301c06db403d051669c351d4360d075cd12d70186be54ce05255b668c3327718c922974c5c0426b586f6d029010b6300df1f489f2197bac2b82e0ba90fe03302e73580c52d4a7f035bd4dca44cd46c2fc152ead7cd830123afd0025353b1c0391c9868e008a4e4fbc1a65396bc⟩)
  (.leaf ⟨1674612829823585, 1679165979249765, 31, 0xaa99f460c71bc235028730699b3e35782ac829d8d96570d75e5364836128daf012d2b511cc248fb114409480b632c27b7f444d06e8f13c4c17767614e09caa6f79c1ed05d9a20ff08344a85464754961d0142ca282d73866171a7b3522982fde6320f072cb543e40249c9c5709b4e5f8e0056c8a4f0181d09d530b303dde9c01a4fcae040df4a9c840cc6ba50040b2649b25⟩)))
  (.fork 1679275815698765 1699490544433515
  (.fork 1679275815698765 1690582174735415
  (.leaf ⟨1679275815698765, 1685973622132335, 31, 0x25435b68b174bc7a4b958a6a380e1e9e939c5ca6f4e29f51cb27468c44b134aaae0db72bbc1492f96690b1cdaa0d5ec0ec19ca8c0960224da540c902ae006f5d8d3541f079fa73054779a30c2f86fe3680546397bc8044c443e503e8da7c4408fd2e1bb02fbfff85403486b07b4c6c1b71b026aabcae301667e7d24afcbb8a9e06b00655dc12b8299560698f064143c107635d⟩)
  (.leaf ⟨1686020453433515, 1690582174735415, 31, 0x22b02a37112afb92f50554d569e4049cdc04a4f40e043e6016dcdb4205295c4b7f08105ee7b807ecbd3aa0ae124e368a49107c3407fe13e0e01a92d39e7292da385441db356ce204fc72ccd813c57152e05ec1f9b0809d69333e096c7efae85721d0548135acdb9a8049733907033f71783851eba207f0100a3ba34156a9705202067aec845057fe1b7271f01aec00742f020c⟩))
  (.fork 1690685020750235 1699490544433515
  (.leaf ⟨1690685020750235, 1694361470957665, 31, 0x46d7ae6760d6c0cf94c313fbe7810e5c25156859bb9f82317d521a60048a72a4c3014224c1ac27e3abbe105a82fe31048b750c880044c93120175a1629b09c2ee3ca4151618ec704ef7607d43147ad69f0eb4a862f04aa31a61c025b0807ac285d614bd17f30bf4705f6f00a3b0e71d0b61c02a488d850ad094b380048813f5e000ff976b00956cbe1f12ca99893c135b7e103⟩)
  (.leaf ⟨1694516980642515, 1699490544433515, 31, 0xeb14956be09456d5058364b27d1619974492a0139cc4533060a36f0b4310fd7e0018a587a8e443a5ebe8800d834b3a03e87b15c10fe16d4e08797d02271191e95b8f00d0ec87e20861c468005c70f691f01a1d3e7243368e1ddc02d166afa03fd07ab361312184878218711a0004dd0bb0c810110e68b05f77c69545868051552cbeb4002c01d563f820ae98fc5483b6436329⟩))))))
  (.fork 1699541925264585 1848644001798765
  (.fork 1699541925264585 1775699445566485
  (.fork 1699541925264585 1736935565666485
  (.fork 1699541925264585 1717544343333515
  (.fork 1699541925264585 1707246596676665
  (.leaf ⟨1699541925264585, 1703458138288765, 31, 0x287688f83045f3e5a54002de979b0b24c46f385ab68812c00fb0e977c40f09067417838fa2681ee4d00180ec240ee3495217d01e16755ef37c29a18a52819f7adebc80a7b496a607b4336c40067e5eb91001ff1f44c52a7d215203233082d836a743c460bca8806b415e4793b300203e65480532c8ef32150f1326c37cd2dc3a010fd702287946885c102ee5757601cf36a4f7⟩)
  (.leaf ⟨1703660276650235, 1707246596676665, 31, 0x3a3fe276d02b776d7141d149fffc212a98bce80020a79e800944075b06887c3d961000d80ce4097158c3c100710600c1213ea50409b828624039c452e990096dabaec10e1cd66202e998e97821956293b0b8abdf9e41dc888b650379e3e0c836e21f598036ef06dd0109af749218edd2c234886efd5a303e26999a00861ff69a0131f35334d37c92e46034830c53c10de21764⟩))
  (.fork 1707370956532515 1717544343333515
  (.leaf ⟨1707370956532515, 1711387201413585, 31, 0x21d81ca309ac31b73c26c3501a911175edf1c0ea31390f00f41720684d4322b091aab9416b043cb63991155b137a2833f1343440e321c0ddc1a822a3bd058681196813f531ad101feaba61c5fedad230153fe0bdc8642b35d7401382fea003070226af1de45932ec12717308304fef40c60161bcd4e3049431add01cea9a932122a7d3f8c1965cee591d0d5702181f555acc0⟩)
  (.leaf ⟨1711418675766665, 1717544343333515, 31, 0xa19e0570e03b7cffeb40f07228e700030aaad402cbba33d029ebd4014026fea1af3136b131103e382a2af1dc5a801e8159a67cf2009ef67888cd3b5d5da03a3b65138137087e4605cbe8c1fd0a1a6bacc067f00a14c0cb6bfd8b05958c58089110d95460284149924027c5af4a2464c4b6600351f69380d4c30f7d80e698ef6129ee8267b0066e0197a7b05193b6c2a8f1e2aa⟩)))
  (.fork 1718116998201235 1736935565666485
  (.fork 1718116998201235 1726826531542515
  (.leaf ⟨1718116998201235, 1722633638249765, 31, 0x957f2ed0d0169ea6994338ec6be40b084d50600a924c6de15e91bf6a82369ab27204120bca844b6995ae41d74337a84015f81ff307e3947e481ed09c5ee1ca9529d242766554b40190fdf1c400e29bd53038e4eacac2977f6af909100faec422bda835d12b57f1abc066ac617f1ab26f5b5c7a036faea0233fb45c0281bdd74b16fc8fae1879101d16f0f8f34c37866c1e8b84⟩)
  (.leaf ⟨1722937959457485, 1726826531542515, 31, 0x560bfe72072027485021fd7549e089223141c178e9e3c7170e4de5d4d0a3a791c05774fea443cfbf4381070fc6f2a83b2eb28d90074a7d0f446de951f008d136a0381c57f01dd03788b9b6c12e72beea035a6edb780eace078208fe42656c4a23677b5009acdab08770912f7011a238ea9037c0efa981051fc4fa04b3ddb94f05f97e684c3c088e960077832fc402a639f62a⟩))
  (.fork 1726902835650235 1736935565666485
  (.leaf ⟨1726902835650235, 1731078756766665, 31, 0x8b1748f1047b2a702433dd12fb11a31c3495411d8dfd0d0723fbbb3c293b4f0fb03dda6d480185d046ab154ea84fa431743a6da02063fced01e91bd72f3adab15870ad0db1875059f9e6690223162b30015cb3076098a8a41670b4a468f480890c6b51193339868c36cdcfaa11b25d8378402c0c89630638391e441b119969a02183e6d3c371deef7101656bbc60069bb1b81⟩)
  (.leaf ⟨1731171470957665, 1736935565666485, 31, 0x7c3b1d5500641098db01206bf5750bf912c67c2b4998f7a1334b252d866242069701bc4f668c744b19cde3b4edb3594226708dac17b344c7a4bac60feed0bd0c9e7681f60c70a70ef602e3e0cbd8966b41ff22d24e40fe59534a08fccb690c08e6ef33c123fb774780f455c93406c1a501f020e645c5505c65a1798364d7067e1734aaf154968204284019842c2481b4388782⟩))))
  (.fork 1737106480957665 1775699445566485
  (.fork 1737106480957665 1756811066698765
  (.fork 1737106480957665 1747460066698765
  (.leaf ⟨1737106480957665, 1741502085839765, 31, 0x7539fbb8400df2167cc0e288bc3500fbc5bc4034c8cc37e0ada489efc10e111f7203aecb8464164dafc2201e94a503c0c4afb20614c2d72cac16b7d59f10d741c4be4482287db27adc59c6d020ae5dc6502251fe844064611f0f01e964deb83295c246e04875ae4780607259f820c6afc38c54d49ee3c0a6dffe7502e556994d082469ae682be49798b12416b43e4161a4a1c7⟩)
  (.leaf ⟨1741580470957665, 1747460066698765, 31, 0x73a96fd8426fd6c2f9c1213329e508908a3a708bed0874510f4e00614b73ca77c101bc4050502d8bf72a715471532e0d4ba0deb101ddff9d44111e208f52167dbb7fc013333ed51e87cc1ac809b73fe2e0c462c160c02a9957420c0a36e190268b7c43e17c3a5fc5c06dd11c8b330a56a4205dd890a1109423774ec13ebf6bec02beaf6dec1a95d9b9a1f7b7bcd084af62ac29⟩))
  (.fork 1747569666766665 1756811066698765
  (.leaf ⟨1747569666766665, 1752118664188765, 31, 0x4e552fcb140fc0328019d662e7700d7b03e140b63457d12d7ecef0d04bbdf4c3a0550a4f8bc5a2704fac01046fc49c5b85625d0071dc1a100426bc230809d22adc84343f3766612b8e02d54163f9ef450d61fbfef00e1514e2209b3488dfc035ea6b90082c9dda6c177bc22c102eb497b200d02948f60bdf33ad7c5ff7fd6295e952c634025afe18c603114623e43a3886903⟩)
  (.leaf ⟨1752657085343515, 1756811066698765, 31, 0x522f058ec01efaade3880ddc3419051453f7502892374eb02cab5e33007267f98603ba660cdc521908c8501e26059a0670e36969031ccc7990079b5089d0936e91738170b5ee56023e44f42ca94018cb21bd97f06a04cbc5250e152495c2281601b8cf805a42fe99c0a09d9c2a11a606f97c2b0e803fe08305b8ae8434c585c90b22b5bab416ce8171a101e60579c6ed8f677b⟩)))
  (.fork 1757077389288765 1775699445566485
  (.fork 1757077389288765 1766169204323335
  (.leaf ⟨1757077389288765, 1761377537954585, 31, 0x58c8fb2a40b4d9db4dc67c52a97c198167dc8801dc164600e1a31629c0598a1276003d5c1cf403f04ac0609dfd905b01020d8079163e017d944094c69f902262883e0130339bdc0ea0d49fe407bc4db4d0018cc30c4a1584a2461683c82a4461e931b280ffc86d7cc535c42854062c7bcee09b6721a8b0c824ffc7009a5754f3078fc79e5825f01a9aa0815fe7e88350705055⟩)
  (.leaf ⟨1761508049364585, 1766169204323335, 31, 0x2c00f0ebb169fd40cd00ebb31aad1e4b403b28035a4e900153346b9e40928ac9a5047b04569413b4159ec093a85ccd00704403d927f09a95105db2c4475187ee9cf4416f341f140605c8ac9009998d5d108fcba14c40fd130ef9122d459e147d90e198606892a795471a3e76610b4cd244c059d6286560d27de2e30081e87a890e8389283c283e3497f014e064100bdf009bba⟩))
  (.fork 1766205015632515 1775699445566485
  (.leaf ⟨1766205015632515, 1770805836967665, 31, 0x3aa3127a202ef9e006002677b41c00d33b7b00382db59c704fa68f46c3ab78028600b1e5fd44096fc5b041abde664280a184a32204dad99f70047be39fa10cb7497183ed11750324be9670907b2788315148218ee6c923bc7dda0029e7bfa415bc1444a19657fd16c3b3b44467000291a22c37c61234201e65a101c120e282292a25dadd7c340c9550209120e7550c7df19198⟩)
  (.leaf ⟨1770869429042335, 1775699445566485, 31, 0x249c9c570ad4fed0e04a41b1a1d169a5bec202e6282a3d11fa9ebbdc6973def1901899541b414856130909b6417ff480b8abd0417697e0e98029b15dae041816b174278ca5aa90223d84c2c37aa3891e071ec747d0186ab8b26083aaf55684ef0b5a1f36dd483b0c570631ba202241131d034f3b70db1480a8e2a043d6762240d352b9f7c1d65c46f8032751d9dcb13206d63⟩)))))
  (.fork 1775700861711235 1848644001798765
  (.fork 1775700861711235 1812333423333335
  (.fork 1775700861711235 1795100893423335
  (.fork 1775700861711235 1785401491798765
  (.leaf ⟨1775700861711235, 1780919695443515, 31, 0x7737746451880b00bc449bf35b4b07067691cc50eafbbb50c93c399f01d6d3821538019b1c3c090962c1600c27cb58813f583be80a8e218bc42f00a168f0dabfd990c1c01d34f83ac606242c177eb6bad2a59e90bc82ee68749101a39d243824ccd5dcc06a7ebc2bc387af57d00f6757ce2c29a6b331a0096cb4e9803a9f824e14b63d37985c0aeaef0170cdc4a943aba948a0⟩)
  (.leaf ⟨1780976657666665, 1785401491798765, 31, 0x10350d33c01b4d1f2bc00f95b34802c8b82b4c9fe12334c0913aae024991c729f609bd5f9e5419efd74a21ca62505b81150e60ce1c357a21b82f2d467f3039774e8a8591a920d902fd080bd8a1fd0dcfd18ce708ac82c77aecc9065071ec787d7ac3526026d5cc4881ea7ee39b05a6e41cbc1ea5b2d6306356349703adf02f480a8bff31cc016b1f6ac0ee777891036ba813aa⟩))
  (.fork 1785606998201235 1795100893423335
  (.leaf ⟨1785606998201235, 1790550296954585, 31, 0xa281a856c0516a8c6681273701290318b17aa41acfacf671f03a30ee038f40c5fd049aa6f1dc4367becb710a074a44823a322c7c01f85c317831781be550d9a6bcc48bafd075c4183cf9a1e407bcead2b1a4f24fd047c91ee58f0b810213b01a38663d20f3cff624820d841e2b01aed82f482fcee47b90b55384d540f1d11ca72b9d1c4c441067b25e905c6ec99bc67cd4ac6f⟩)
  (.leaf ⟨1790616259739765, 1795100893423335, 31, 0x25eb266fb1e0db99f7819516fd3c018571347c4c58b26200264b7954c2250d8d5f07c8add2a8a5c4a4f9b252163bde844d13472210c355f6a80eb5b01d004c94a8d344fbca9e9b0044c931201054c48e403437623ac2130fcbab167b74ee9428df006e922af511128c2de291a40ac0b3baf00ec473ecb09793204d80c8a2788d082e2a92880f788dc7a0c46f4a9fc206d1ad39⟩)))
  (.fork 1795340410750235 1812333423333335
  (.fork 1795340410750235 1804228323854585
  (.leaf ⟨1795340410750235, 1799988059457485, 31, 0x409ee2dae147815b8446393d61b11a19a1b4585247e9722062fe15da40e03caa4012906c68746739466330dc56813a42ffd56bfa0b26592fd40555b89f9133a561f30276adf55205334c782419e08a0dd20f784bf381b441a5480806f698440ef6fc3eb0365713bb81b3c9d1871619d91cd03f348a79805a1fa29582eade393722beecd61004cb5e84c17c4f1fa503baa86b8b⟩)
  (.leaf ⟨1800136087576665, 1804228323854585, 31, 0x1c3f3262b12b2c0c2ec1042b9df326ac2bebe819dbaca4a056f55a5480bc9bb0ae03df41ff5c28c1b6e3300bf9132e016c24fde616aa13f9a868fac1e4a080f7abb1c06ace43b3062810f2907acd7ddbc07ead1edbc35496324133e136f764264c2b5c607b4336c40067e5eb91001ff1f44c3ee7e5f8a07c00e39bc014c7540f197458f7cc5434605f80756e56e302ff42873b⟩))
  (.fork 1804233423333335 1812333423333335
  (.leaf ⟨1804233423333335, 1807784396954585, 31, 0x35696c90f0778ec8494a712bdf1d1a3a8df898239e337ea32aadc9fc4120fce30503cd5d2cdc42fab71d0039f927ab40d3ad2ddf02c9e1301004cb892d102f3104cd817e6940f204517d1e806134e9544017db5e54007783589b01e944bed8101dd10a10181692c383020e82e0052a31aba81e56b90060028b708c437e1d3d76023e5098e0aaa85605105c9147ec8218711a00⟩)
  (.leaf ⟨1807835187576665, 1812333423333335, 31, 0x1952fb8ce083efc42ac248ff8e2204780d4c2c0a5fb4aff2bc5ccafb0b7ed12d420492b019d80ea31390f00f417206882649cfcc09c19e9b143fae30f8f001de6d6a0399e90d4c078913f32c0fd5602f1006af3e400199adff052f187736c4790994ceb20478aeb40056e8c14f01410dec780e483e9c4200b0fb9b41c06fde84029f09c45c2a8ebd8fe0e5458ae483e93f38f7⟩))))
  (.fork 1812423423333335 1848644001798765
  (.fork 1812423423333335 1830450096576665
  (.fork 1812423423333335 1821355455532515
  (.leaf ⟨1812423423333335, 1817422208586415, 31, 0x82fd981250204901ffc7959378e803e2a37ef408c78db01016e788b8c8ef39f58503a311027813b4eeb5c15a1b3c9b41d39180a52a55b460f01f10ed1e12f7528fc1845628316d126c3ee1480e85366aa080c14a4ec16537692e0ee5d432e4268cd09b21934959280067ea39c114a28b54fc27867392d03688ec844218711a002b0b1092b811f726e770660b1e75056196dd07⟩)
  (.leaf ⟨1817425510750235, 1821355455532515, 31, 0x67140cf690fdeb0de0c1cfd17b2d00babd3ca007b7d5bec08f4705ae00a245cd4d0833b2936810583291e07a42c17201aeeeac700baac5c7dc1cb18d9fa0022b4f95c1263964db107e88a0c021afa026114859cad30018da03c80545af0f880dabda7540f2c20667802ae05f3e1564c41c786f0c2e20b1d397bd1e80b2a56c6b001d498eb8a2fd3a2d52e618f4b0c37d72f704⟩))
  (.fork 1821711066698765 1830450096576665
  (.leaf ⟨1821711066698765, 1825868840260235, 31, 0x45ce4d35f03ed77147435e7a03e611be3cf9c41b1374e06112c7faffc29e12d0570715fc07742e3315ca307d6bd0c58057665f2118738392187819fad89053ff7564c45a6445700a7b73976813b37255b026eb5836019cb44b8a0861c4680024ff49457047faecbfc1228885e2136a0426880de7cb3a828ffe361b0b8903ad30049274c8043f2f7b9bc0648bcd5241e5d663c0⟩)
  (.leaf ⟨1825934565666485, 1830450096576665, 31, 0x5c7aed784055bf288445029e525d23742595d0b4a9f67a816a74c68902c32c14d110a0a43ff423d96c4ee07067691cc4b3e2c5ca0f4ee7176c0890c6b511c7fd8d1005080a38e0079fa9091804e9235e403b293bddc2e2bd9743091a1803f85fbc3ce1e0ca6675ab80371d01d50c06fc46a0053e3fb1a02ab68f2b007a14228e1572fe1db4066eb7b7b15483088f81d38880ae⟩)))
  (.fork 1830724184301235 1848644001798765
  (.fork 1830724184301235 1840034966698765
  (.leaf ⟨1830724184301235, 1835582004723585, 31, 0x93a4cde0699ee11b8066d495d91c382ccfac350612e4713e9d816d40ce893ae00212b3f77036fb72ea222a0612e14a33b1ed980fff95bf2004ac242240ffc075b0825a6292a40c315f89cc8b375896501a770172c3f48bffce0e1d2fc294527d25f7408e2204e1842b2193d009f84916a832456fb70151ffe33d80488d820a1b99de93ec3dcd7285e153fc7c8482f178b33d⟩)
  (.leaf ⟨1835750595839765, 1840034966698765, 31, 0xa472c3f10e7a1cea457b807df4025a655b6c1423c9f970da4029f0c43524ccdf069ff456980200991a902ff79ece080ccaa6ac048d37bf383b6d2b8ec0f41db66706ce9d8c6f0bd11d2f2420d05ab9006bc2d6d5c3ae5b2f7503befb67500d3526d19003da872fc4f0798efd1723a723a032993449c1e8a0c7f640ba51e6dc0b77ddd77400abc76a116cb790464b6fba0746⟩))
  (.fork 1840041254276415 1848644001798765
  (.leaf ⟨1840041254276415, 1843901940542515, 31, 0x1f02df0cc3080527ac861fbf794c0bf991fd8430c45de270df8999ad40001541d60aa36a1974042edd8220eb27bdd5c4dfd518bd006d9b59146c030dfa10543aa64584af62ac290644bef95402ae4fcbe1dab04cc7c11a51162800fbc5bc4011ba87def1185efe2301f9ed307608ecdfa42c3cc034cae00f76829b00721d6bb7068cc6997416b7d59f11f7cbe42ac03a36eced⟩)
  (.leaf ⟨1844013168942335, 1848644001798765, 31, 0x2aeaef28524d6b896a8343655ee8046cf9fc54079767f561a1001b5ec3921069710ff451013404f8367e3186130163875353a7af0f0501c03c73c30caab11a25eb6bc24d9840e6080bf98e0c20a214e9d08da6ac9c82d20bdca00160236e9404e3788670e3541c4e8c41a8be1c1b4cf55278111e208f507843ad20820510cec702cb401d643d43aa232035ba757f42df562c69⟩))))))))
  (.fork 1848990079249765 2485809445566485
  (.fork 1848990079249765 2168734371711235
  (.fork 1848990079249765 2009054068942335
  (.fork 1848990079249765 1927580213349765
  (.fork 1848990079249765 1888700294323335
  (.fork 1848990079249765 1868538170176415
  (.fork 1848990079249765 1857045565666485
  (.leaf ⟨1848990079249765, 1853006308586415, 31, 0x721c7d894015e010a84196119e4f075839396c1aced75030fe2d3a0743a6a59d390260ff6f4c41019fb270566df97e80a8c4cafc0787b4eec8888f4bf8d1d38e859180207161550aff17b9ac5ef2fa7b408b2793bfc0055f54a118220c4e7c1e0d29d3509d22adc840d58393a2057a5de9ac112b084172b9827935c4292e3c2c01d92a4b8478603770c00e862854810145a385⟩)
  (.leaf ⟨1853127712132335, 1857045565666485, 31, 0x14e35781225db20bf886ab67c40b0982b9d97409671674f0eb8e39cf44bd01167207e86bb3f0788c4fcd10986742b4c64e03270910a0f613f40eaf8e39f04a4e4c020096957347044baf2a40264afd5be006a504b7009505410e024b278b3c1966b610a0bd5a9d2e8359130d42033792bc5821617055f03c53d70c028e5520c20b7237188071684e4b512c96a43d83b8007a9a⟩))
  (.fork 1857306555532515 1868538170176415
  (.leaf ⟨1857306555532515, 1862581706954585, 31, 0x2fbb7412e062e8297180e0977aa502f97f71b90b70d6ec10bb1493b2848d0143be091fc842d42349f008e058c42d5d8d3c0b3a710f46198c701365c12dc095296cef803d5dae8e039b95f1e86cbf883f70452b34b30218711a00023b0c910c35fbd967b0d7fb11d9c8ea310cea1029e9feec2c735d8ee2234e0e95024e9175a31671001fd8765e43d501f0d07191803a9d1f09⟩)
  (.leaf ⟨1862815593367485, 1868538170176415, 31, 0x399576c430162071a806af8e14c70c6b1b62f843464b5050ba24235f80107fabe526eef973d00ba223c7314f5989a604a0045991025f3e4ef83a4efc67c2364072c70487ae5afc0218dda4600e1b76f2b0dafecea182d2c9386509ef0179280f371f4980861c46800005f5e10000d693a400a88005ae314205b504856453d50b5457b126d8236cc8a480f792463d4cd97b2248⟩)))
  (.fork 1868754443333515 1888700294323335
  (.fork 1868754443333515 1877898362045415
  (.leaf ⟨1868754443333515, 1873970759942335, 31, 0x508bea1dd0a7aee7d1403ccc6e650876a5f0a4ae56c737b3a22141a2811ead3aad118b6e41b842b033cb20dfe51bd4c046f7e94b3d342b25a42eb2c1d370816c43b940b1010550109dd4d23036142271c03897cd0d004040ab4e2493c69cbc0ac6239e712566dca301b1a8344106503b0d50047be39fa06e6574808218711a0033081616fc60e851eb90256df42a81c9c358de⟩)
  (.leaf ⟨1874012924656485, 1877898362045415, 31, 0x111ef71d001f87ef0a01357cd5ef01a1a10de80d9075f3800d66619742860b173e0511d1af542af75bf6e0b83f781681c5c95477047291230c24ccd5dcc0212d272b07020a4ac006130552782fabd890e06f9ce24d006dadbed52beeb65638aab211b5905d489711c507a94cc40f8c8112e423d69dee3161cec18283eed6ce8b067f4f25ec59ddab2b90913ad23904411084da⟩))
  (.fork 1878400905632515 1888700294323335
  (.leaf ⟨1878400905632515, 1884080113132335, 31, 0x317dd2943058c1b08801150e60ce090dbb95f00cdc5e12e00c05b9c9ca59b2bd180b72eb81ec04fa592661f617c6b9432ed7cf9a16ef4a17002c77aecc906ac3a6775578ed2dcd06d7fcead021a909e3c0c315870701b2d76bf900e7c4e2c0fbea5914e0c48abcb8cc9ba895b81a51a618d859daa714e12f5ee23e0163e7defe06593644580343bd7e513db830d581e9dc5f88⟩)
  (.leaf ⟨1884473090642515, 1888700294323335, 31, 0x33db0e3b40f26dbc5080ad55066501b2fc3b0837524e8fc3d10368c7447e0a4083003dac65cc610f7939807aa4527b45c123b07b0668766bb4142262dcb08ebb14e2025fcd5ab208edef5d38224a484db0672edd7382a728b47e0b5c647d043281685e0040b6a967c33bbcd29b0c08d651143151a87cd11a3a2c738333c97e0403ecc22ae430d8a5dda07c2dcb9907410b1209⟩))))
  (.fork 1888804984367485 1927580213349765
  (.fork 1888804984367485 1906735063032335
  (.fork 1888804984367485 1898245915632515
  (.leaf ⟨1888804984367485, 1893935971957665, 31, 0x3661990f9042b63c32c77e14a09d0861c468004319952e803b96f97002362b9cd914cac8b2786d53202042c3c57e8980e77c5e5e1ae38ac1a41284f8b883021f603c86cc2f90e803137512bc26d69006306925997a80be194d6906f44772fc9151cb05d18a9f091cc12168bd0d027af2744c2194e0ce401814170f0033b2c914119da11f9871135c63514dad1b6403b6b922a4⟩)
  (.leaf ⟨1894009453433515, 1898245915632515, 31, 0xaa31c4440546b111686db14a3f702e4ba68f02a6a93af5057b4cebe4097e7f1a20a9f7c563818ae095cb129d586f2c1cd2b1bcf031902ddfc15037e84616e14643386543bcd5306d119b89413fac69e707c91d8f5c15e23bd490e4ba6b37492b2f7d420bbc1ba93c73dba7d31038c18f34442fbfb5a022818a72bc2d6d52f660ad08fb59c3eeb97c6c0861c46800536f6f21e⟩))
  (.fork 1898415480957665 1906735063032335
  (.leaf ⟨1898415480957665, 1902333423333335, 31, 0x3b9b1faff0a3472b24c0ac92f66202fa2d5ec46f3948abb0345408c402f5d8b04a090d8f60e836f7b719b0ad99fdef437463cdcc00f9069c404166dc30a06f4c1dab06a8908925013065883843327ba340816382ab807612b64003fc8a201402a5a15bb1faa85fa4c1797be96e25bd9245f433dcdcc7a1325c9eaac1faa0021103ae024f841b3a44e2b0682b7c2e06fa684314⟩)
  (.leaf ⟨1902417581642515, 1906735063032335, 31, 0x7c3ddbc6a0e37d4ef84158e42fa62e85a32a246c034b1f0017db5e54009cffaa7a015353775d0900ef35b13daab07f05099189290989b155f415d8d9ac906a87c9a9403ccb608a197c03c3bc23fa32f5a0cc9c6df9c210e25e8e03e0d9eab81dc1d79f900f14e801c15fc456c205b093f7983c2539bfa07a0c589c03d822f7800e6065523424ea8b495029a9a5930022d1b67a⟩)))
  (.fork 1906750715698765 1927580213349765
  (.fork 1906750715698765 1918981110739765
  (.leaf ⟨1906750715698765, 1914285966698765, 31, 0x57a53170214b27f0bf4aab6b48d50c80d44c8c2508ddd3b2682ece048083f395c20450e3904890f37afd51162fa7b341c3fe9e0a5177c5a31c2d2be76b70216ea659020284c4300c1d20163c42239edf809c19e9b144025cc53715f0b8285c395d201d443048aa70c002febcbd0a350b3f4405c3d565108f489773c212186904375a41b8ec7b8e1dfa8690c853f98212f5425e⟩)
  (.leaf ⟨1914456566666485, 1918981110739765, 31, 0x2ea1804ba150c0c8dec1008dd467043eeaedf0007f5fc4702970ac5000075263ae021f4454c80e31b63fc0024bf8ea86535f1799185880050067397f00805dc103f7d3142af56306f0c25ca0001e1d2c40398d4ac80318664b8a00e26a23a859e39211111c474d26c31b62e9cc05430cfb7800a3c07df0c6b8f26147f31b889f2292ec3e0453673e453092044fd6c5dd50b350⟩))
  (.fork 1919232261750235 1927580213349765
  (.leaf ⟨1919232261750235, 1923456566666485, 31, 0x49268cd381cb333dfd4167b0d6ec0a3ca706041b0f4d47212a64f1314094a742bd0383fb3570116fdf3a100234a32d80783076bf08fcba14c495f3f5267029bc122b0508b8a03d019ce4c6283dfc844ec22a6070c9c28f2747530dca98fb3420c93879c01246313483067f141505830e97247f283817e04421af98c031c709f013bcbe2134309631a781e906917bc56dbd0cda⟩)
  (.leaf ⟨1923546566666485, 1927580213349765, 31, 0x1eeae5bab04b1ee95cc175353e45031c539cf07bba3de650478960d086bbc47c321001f525b807a14228e00e073a98c524a29d0a0b8811a4ac4aa7bb53c082ef5c0987d965af781323a6f81808000455504c4dc22c444b1febff18c33e53d030908769a12154d70a4113708af00378770bb405bd277dc03a0c63c24143bd709c16a339407066fa737ab118a96db6c03b9aca00⟩)))))
  (.fork 1927656030542515 2009054068942335
  (.fork 1927656030542515 1970883119635415
  (.fork 1927656030542515 1950506985839765
  (.fork 1927656030542515 1937925187576665
  (.leaf ⟨1927656030542515, 1932355564276415, 31, 0x113c654970e5f6507b053e3582b70cb50d76689554758391c2ee70bf402f91eaf20650fd601c3a95f59d41c815af9841b7c5d984028048c5ec71eab7995140a7949748dd096574110998c5d049d9e84a709aa6ac634806af051c019940a76407610cec1058b36325c1707bb13e01c7b99024080fe9dce09eb1cef343646d8f9118529e94d00d6a10ee008bf0dfbf05217497b9⟩)
  (.leaf ⟨1932891491798765, 1937925187576665, 31, 0x3ad1fef4500be774a402a742aba65a6cbaa3b40d2d5143e09537e635812d5b26be3036a9adb8648e62bae01fe470ae024d4e52cc01378c55701343ebc0c0068d96d8400a2357a506557d86dc3b38aa1a401f79f86a419efdc7180d7dc52fbc1b015fa2312765911384a3afaf850930b536649ccf739aa073ec1c9ccb27c90d800ccd0660d89799d5b2a05fec00d1000135361b⟩))
  (.fork 1937942564188765 1950506985839765
  (.leaf ⟨1937942564188765, 1944190893423335, 31, 0x11d87f3b616730c9d7021db5fe6802d80505e83a8b74a4b2ad8c1a644c0056b8df32d9c428205037f17f70179cf335842b45bd87098051bd3c1c7856ea200ab93f2f8fe5c199be0a422eba54a6381508b03cb76d10c09522d46e4b7e3ce2441412e873a10d6bf7bf8000857fc804e2c5383c90f40bbff033768a6a40cc1625452319a2bacc6f122bf9402655969a800c0216ba⟩)
  (.leaf ⟨1944516259739765, 1950506985839765, 31, 0xd545e7c858463986883716435920a0f33404438ac7aee00a97165ee46a1fea68f1181770d5030de1f1011858a407c021c3b2cb609502f90000bbffc308118c523f4c1de6299f614db83af647327c2a2506365c04c4506853cf8628625aaa8077810bec0ec43ce15804c1c264c0a38921bccaf515e90909b384cb0c2297af4b503b15228f8301fb610a038f4c94641db61d59b⟩)))
  (.fork 1950675176650235 1970883119635415
  (.fork 1950675176650235 1960471204556485
  (.leaf ⟨1950675176650235, 1955306399260235, 31, 0x38fee6890c025a58dc24aae29921857d33f700d8fa428c03675ea6f428cd232f303df18918457bd334a902c490329407e351cd028969e52082a52593390e895f1c68010a9c709066c5cf68856c47355303c33c22801c97d252c53ccb602e830fd5ea6c10ceb2ab1807ad4957707f1551ecc92faad5e40a784170b45eb60df740081c58554394ece30b146822cc500e1977971⟩)
  (.leaf ⟨1955361082854585, 1960471204556485, 31, 0x3eb97740a01ada280040ffac8b250422ac2c74a50e32a6c0861c46800dbf9e4a9d18277f1a90bce0890cb01eb4ade30379ad95de0646955210389ffcd193321395588789bfca3a0fa78da4103678db5bb0162071a80229d29ae903c4e09eb06798dabfb0814aa274c08d5e049a0276431b606319b1f0e0cc427f36422939627a04854fa2ac04d301dc613b2600c840e2ad993f⟩))
  (.fork 1960573019357485 1970883119635415
  (.leaf ⟨1960573019357485, 1967091234233335, 31, 0x809c99eb02054ddd981aee484ca0b8927583486ea2c366077ba217d46b052337500c96eb2e422b3fa8d800ed75859402084fa15238648a8a8213ce79d10861c4680016b5c0db4115d1a96204645dfa4e22ce0a979c0b5aeb1142ad4bced447d06a24e124f7a9da64084ae3b8a1cc2a07e842c6d7d4eb0d927b4755b4b3bdb6633e85f34dc9d086cd68067554e91408398b05e⟩)
  (.leaf ⟨1967190705676665, 1970883119635415, 31, 0x5c9dd1bfe035f6777b40c8ada5392401911cb4383ca549301d5ab2528189fe362c08551a71440c19dc008060a3b16ec218711a0008bac917483b0f9e63c0ea4b3d06c4490a044f025bad6cd83e2f2dd0800a9aa5b9877c7637bf10c2e5e8981eda4bf781c485a1914282d8239f022aaa48740566d73110a7b7f05840aad78aa9014ef0cb0821f9321c51dd17aef881e033abb7⟩))))
  (.fork 1970951021057665 2009054068942335
  (.fork 1970951021057665 1991100025656485
  (.fork 1970951021057665 1981100025656485
  (.leaf ⟨1970951021057665, 1976875667666665, 31, 0x8fce0b57323e697c15804d0fc81c02027267ac160e11e03033d5b78b42c9af90e414844c729436629ebea093d980ac8290080f97137847b0b8110fa160d273f2cc1c43154de1f70fd445fe586e56a43643c07a435b83f7dfb6fa1245aa75a98363a1a99081da4b2a43234a4f520017682e0047519d5c902e80a57ec13d4b1aed103e29c5cc1914ab7f7168778c5b007d28dcde⟩)
  (.leaf ⟨1977039515264585, 1981100025656485, 31, 0x1a362f2170100e57ac82892ef95800ba28bb5481ffb7b8948c53209207474cb039242ad71984631b695ac003c21d4080a95825a406db31394013cbd46d40e9de83d6c0f458280d047fbd9478481bda0ad0803e95a1c16558f67e051b8d73ac45627140601b3c5b46c42f19030e11232525840f057e199001d17fbfc1e95fffc20093cbf67c044851a3c0d110ee5fc2b9dc0e98⟩))
  (.fork 1981122740260235 1991100025656485
  (.leaf ⟨1981122740260235, 1986032140798765, 31, 0xb8dd59f4229533c1c41706e868d10a7a29d4414ec101860b00cad2e01fe40037d29dc875ab04cfd2b69f07b2ebb85827cc0e53f1f1d3e4f2c3b6c83c1e0cf835faf0618f2297315bd12b11c00cb3a9da030c66815c7d85f1ae5303def8494074039d2c084fe3ed24351551a410c3145cbfc6f0600889032a59d28805e81baab08543b464c436348c9d04c9169e8421f8058c9⟩)
  (.leaf ⟨1986119483367485, 1991100025656485, 31, 0x183c8175c152dd5c1000a4234421307781e4881b6c6e5cf04a5f2770071d3592580335afb0ec2194e0ce40e742e6fa8066136aa6009e03688000ebf0a283b5aa673c01ea063bd726a58128e44181111a82d99a805cc22e01286f0936753d704253f361916989842d80cd4b8282065e098f0010aa5898b0cf7cf56640f4afa0a10284e3b8d00ea1054563471e6b8300ce1c6195⟩)))
  (.fork 1991123517313585 2009054068942335
  (.fork 1991123517313585 1999228234839765
  (.leaf ⟨1991123517313585, 1995366391798765, 31, 0x2ad737970c3418f6901d54d284d34d8944ed82fbe2fb23296323d2300c03cad490219ebd190086ff350f02fcf75c2028f20b8b613bfd9ee7890c3eb47a035b0b38e003d7a02e602c3878b68716006dfe014b756de463e8be50c07703d80c802ffd482422acf0294c0ccf0f1da071711e45034a32a9d307d6450854066437c4d0cf9d035d0230258b6a2061244ed4035c9e16d⟩)
  (.leaf ⟨1995532740260235, 1999228234839765, 31, 0x809e4aee0152e7c73c17823d6850da833581c1faa0021102f5c41df089c380014038ee3f4e80fcd9110e247df57f48153d9358305a30fa98c06d2bd870020171ee404beab102a10da1196a40942337520f0ad5ecf411cc02a66128e50be281305bdefd022c5a0ba00f14f5c3008b43f6b1405ad668fa14db62431825d433bde17d4f819e85a2aca88a229533c1c42427e74f8⟩))
  (.fork 1999271470957665 2009054068942335
  (.leaf ⟨1999271470957665, 2004101659942335, 31, 0x15d8d9ac903b4a48670496eac9361c3fe0c5d002859a0b2029a3f8a78395353def06942f543c461f1e45c0ac45d4c8c156fc1dc505bc4f63e004524347111493d82c49b625183001938d34a436ad150a918e190988c2f849464b10e706e47c6a5da9a66148fb6484c0a10418f40bed6557486a5da90c80322ba985804c19620e081b7f4340dbc06c6a5236d7768bc35b84ea0a⟩)
  (.leaf ⟨2004396107313585, 2009054068942335, 31, 0x187c6519300869a181c07961963928e1b612200368e5ad10948d2bdf02dfa9f9163963fbc5b002fb916382bcfe8e1d009410eb44034bd5e944268904a33050850a9ec069838dda0a1026a1480eb2731b603d6fc914001dc57e71064a5528642cbd51f63082a19f8ac21b07ed9f0788314ab8e4133e08126e241fc0c7635314f424dc65022c2b7ccaa8d028f159fc00df965b0b⟩))))))
  (.fork 2009139947954585 2168734371711235
  (.fork 2009139947954585 2086533879288765
  (.fork 2009139947954585 2049267481642515
  (.fork 2009139947954585 2028214360635415
  (.fork 2009139947954585 2018133396954585
  (.leaf ⟨2009139947954585, 2013640795676665, 31, 0x64cd94852004b39c3583cfc2f7651d2cceaed40851820d82b9e769a2c170bb1cc20721b0c52025887abb6223af0df505a1ad05cb0e8c2627a417d8818e512d6070eb8058bd7c2c140cab5aa030748058f03af1880984de2cce8102715e6850071d465040f43ae360055ebae7ed0d1db71108057cb3e710a78c898c4530a8176d0ab239bf48648b8b91004253c705007405971a⟩)
  (.leaf ⟨2013728712132335, 2018133396954585, 31, 0x1c6711829003bf5cdbc43282d88c1d7048582c2acb4f7d108692f4ce847444fd3e21679294f00c8cc26d2027286505028c9363840b8e2de5a8a47f0de96074fef4b78264c8a15403b96f97003380a73ea0b7ead4b6489b6a04d40bf81c7f542839d631802ddbfd5245944d181d0156152e182c4d2eee30b0be1e39c181243d230831477da42a30f0fc00a357c6c50834759a07⟩))
  (.fork 2018402095276415 2028214360635415
  (.leaf ⟨2018402095276415, 2023744915632515, 31, 0x2fef636ef058ebdffb09bf74cac7080510388c25288d043059ec35bb09d5865f4d15867f853caba1b19ef363ef438045bf80ee6700d4267e1848562a085024a065e54038f881f2075b4e085442d2035290c7042f8e84115002550afae892502623c6da90a78c898c44cee90bc9184ff21f9c7d6b666280d5bd314281297c9dc0196562a7f4007f5fc470b1fa9543c06def71f1⟩)
  (.leaf ⟨2023774366313585, 2028214360635415, 31, 0x5aeb005d50a915aedec245521298213c8ba81c0704470600162071a801e60abe18317a78eb2152b75901407369f3cb460bbde04b03415c0da419221329307c4b20cf404a02aa74026a068850010c0fd9a0261f3ded80f81221650321b8b6b42a6adb393109c51f270160e11e0322cf871db4113708af00377c6164c05bfeb5361e033c8ec84fb85a467003fe75cb81088bbbda⟩)))
  (.fork 2028541314556485 2049267481642515
  (.fork 2028541314556485 2038270276650235
  (.leaf ⟨2028541314556485, 2033163303323335, 31, 0x4d33a3f6a05fec00d10635d23d4b30b6613e3828620593d10095feef0169bc5b2b0233fb45c010e781420057b5ef744948b05cfd02061f4bec2d989383a070f450be430a3ea5df03cf36aa7c6effcfa2e0d2ee448f409847720b073faa86401b6cc4e500c855d5868eb578e6cb01387c113c543c8d72114b63c18881ed4d0c3a11b50f76343d74130bb00a35f62d4049168b54⟩)
  (.leaf ⟨2033303313323335, 2038270276650235, 31, 0xad6578b1bc48afe50022a974300ca349dd0819e2ce2a113d37aa508bcc49bfee08dc407a943d8f125620d1072ee68026dcfbf102486a2308079d6d91032e14d2df860047b8a41fd873c1d03b38aa1a4087396a3043d57479b1034f5eea140663b11dc14cdd8b18c659fd150904fb5a850088e20986a0db40655c41dc3e7da01eb8e5b3881f19bd528002fb7882c29994ae83⟩))
  (.fork 2038369355160235 2049267481642515
  (.leaf ⟨2038369355160235, 2044629570957665, 31, 0xc8015ce301760aed1811ba3d30612eceed7f8c125644260537d2c3e8797a980aa0b98839ac80d10b9a3609e0790b286c0ec1e210f4054745845d13cad6349f01ca58370b04cfd11182924147f664ac0d03b26e2fe8468d832212b7a6953e83374e9ec91a6c809eb5102b93ce21eb72a0cf002cd7ef4803e07153fc8c6241b1f0330589514207c8569b03014b52743a4e95cf8⟩)
  (.leaf ⟨2044803069457485, 2049267481642515, 31, 0x57afea0c00019b07a20f854730991bcf3f1b74078ae19650c402e9c203d8189161117e1bb6d8340b8968b02fa47803802094bf361295782edc3fed61337478285ea9808cbc5b680700d059b8403ba47f900ed0729580b60d91da08585c157c1d54f9c3b02d4fd4f182e27e1525165e41d7245e6a3a3010133e414c80edb67b4c05f82aeb781d8e45672024ff371442297af4b5⟩))))
  (.fork 2049375493367485 2086533879288765
  (.fork 2049375493367485 2067875667666665
  (.fork 2049375493367485 2058985928042335
  (.leaf ⟨2049375493367485, 2055190838042335, 31, 0x29927662412467a473858cd3128d15b2cb2acc6e3c2350f11425a91a42e848adbc0281b9e5c8468758b31129e7e5ecc3508de3e21832eb3d2003b93c4350022533eec2904794190385f619808c5cfdc0f122c23efe001cd3bc0317c19efa38f24557a0a0fb7657cf0d35c7f6c0015833c9e81d3b6a196043afc75b03ca9df3e311370ab57c27afa20f631b25a2bd4283014a07⟩)
  (.leaf ⟨2055319543433515, 2058985928042335, 31, 0xf202556a0f4e33bbc09784b7b380820e9b9a0038e2af440d032b9a68234d291bc0f945636ac0323a61460fe253bfc8517db93b311744f2b583d0151d1603149226d000e9e175a05e5c85e84137627e7a067a72b3b006d2bd870035a0542c455076700504e37d9260220d9133f0fda230ca834b0345f30f2e80f38859704df0500847ed7983296d953f04c71ed5fc5e2462502⟩))
  (.fork 2059057785443515 2067875667666665
  (.leaf ⟨2059057785443515, 2064972813854585, 31, 0x1031ae76d0b32aa500c4c5f2e8a0010c4e2f041bbfcffaa09eff18d8063a224c861789bbe3b88dc5052f0093e553e70332f6a72012097ed02c66401388e136beb1a94507bd032e028ad357dc442ddf3831393a103781345bb30019f2fb76ac10da406b5043846a2445bd729206137901a0b89c799d5e70883b7aa8c25edd0ea408254fb2e4b88d0b82147e50349e015d3cf1af⟩)
  (.leaf ⟨2065181304556485, 2067875667666665, 31, 0x401d1110e0a713652c469717c7fe07db52d108191f41f790a1e1cf6f81aee484ca028e912de41ac57a81600103fc1c48fce0b573046d972bf01c7cbd38f053b8d245430c11197e060dc194140851f524f00233cce2c1f9337e7802bb4790603c67dcdac0320767e8808ed67e8c016efbfd342a592075f004ff54e3056d92561309ba7631c40dd0058fe04d6c82e2c05d235ccb⟩)))
  (.fork 2067930771750235 2086533879288765
  (.fork 2067930771750235 2076580213349765
  (.leaf ⟨2067930771750235, 2071785639364585, 31, 0x14272b9bf2885baa1202b75f3ad409c66ce44844ce4c08c010f8db7442507797ce1476e198083d575102700147862d45cf866c3d01856eb9b82036d9d7722a629fd441194941e402611dc82c34bb9123d12aa78fcdc2750648e707500eeda004e1355d01926a0b2240525badf900bcb094085077bb18f0562babac8555d5cead0233fb45c0169bc5b2b04d8d6d21848f655c5d⟩)
  (.leaf ⟨2072119478823585, 2076580213349765, 31, 0x21bd532e909dc802b7029e61a2ad04407b02341088bbbda105a0e501c0b2da9096107fa47440067d0545f246264aad843cb0a9ee0cc5a5475c110fa160d166f7756e00f812216502020043c02399267d715ed819928172ad7bdd09141201b8048cb4d2305e0a360c0090b0172f12cbae334c1aee5c0102e33ce1bc8c9fcde86b06c5c2c1b42ac1eaef210ae3046207bedf4cbb⟩))
  (.fork 2076862101413585 2086533879288765
  (.leaf ⟨2076862101413585, 2082774366313585, 31, 0xa055d7bea12b8a9857c067379134181fc590903aa9026910b844b4ff8023dd915905bc8cf1f89ba847c27083acd845c187c6519311bd94ccfc5f7f57adb04ee313540b00ac851604ce5650ac18ca722942b156d392077efab53001c588eef0bafe790360960a4c3b05472d3b460169ff2a145dd8db4fd0379a63e1c76d93f4fd065ebfdce0f40279f03001f06d4300491ac090⟩)
  (.leaf ⟨2082838219635415, 2086533879288765, 31, 0x5908d0f001055c3bf00237b474e002270c4ff01ea2ac84901e9ee6104212e382d3169ef7827456f1d5bdb06da39237c12fcdaca50196173fa017290f2c90733540c300b76ff5491e49d3841835687b1ef036f85b5702ea8c82bb15e2988678044df995b08d63b9980607c413cf0e8fcc3eb4755001ffa0c0d0801c40bada9c16003cd2212000cb3a9da0aa5b4a5504ac9e6444⟩)))))
  (.fork 2086600605676665 2168734371711235
  (.fork 2086600605676665 2125588315556485
  (.fork 2086600605676665 2106045360635415
  (.fork 2086600605676665 2095854912423335
  (.leaf ⟨2086600605676665, 2091843134839765, 31, 0x212c83cbc18aeafade090ed2788416596aaf4c3ebd3823b1a1b2167541219abb3c24abfa21142a4ba1e8501567768dc3a162c2f40ebb26b60400ebf0a2801a6c58fa0e70bd64f20162f5f0b10addae10d15dc9d278023c50e2280022c8255422016bcf100ad0c76e8b8b3bce2008fcba14c40851820d8121d5f455421d90be8202992c6f780ef9d72f70b514fd29c0cc9c0d4a⟩)
  (.leaf ⟨2092151746967665, 2095854912423335, 31, 0x1abeb19c808f7d6326c1ee511259060d6f0bec219cda0a81bde7b48880665b7cad10360981b48f30affc22a8bdae160340d51bd004374ca4740bf3dd7080026a7d2208e0bf35b0142f47bd0028c0010480068677248066437c4d010e6009146735b346a035e106a600d56536de053f9d76181188537861547440fa00e3384fe70772e035a0012457b3a0f839152340e0099da7⟩))
  (.fork 2095871245967665 2106045360635415
  (.leaf ⟨2095871245967665, 2100870664276415, 31, 0x1ccddc8541377612618182a7e47725a2a583b48baf196ed0506f8c8a8b80458b190edefb4b5005e0d550f2ed307e8ec6be42e987066ae4850c29fbad0dc07f7c0d0103cfb49dd209247a2e7c3f8e4559e1dce50f0ac2071568e2055bf07714178d485d304e10b35402b2ca18d10064fcf2d84299eb6cd04e4db375c23c3da07f1c3fe0c5d0363f7f96e04640cae8c30624ad72⟩)
  (.leaf ⟨2100960061957665, 2106045360635415, 31, 0x867af4640cad292afc4266659aa07e98434e095cdfe8a217128a78744b2c6a09b073d47fbd01f03659243cf2ad12cc2928cc40d07af5cada00f4209c19079b13f52c02715c7a634da1922100f14f5c300cd0c695dc1daed8e7202979a79ac9982e694e1283693adc03c0926b204784ebaf006d2bd87005a30fa98c1539835da000103fea4aa34c5c1301730c481cca97bd66b⟩)))
  (.fork 2106094997576665 2125588315556485
  (.fork 2106094997576665 2115195639364585
  (.leaf ⟨2106094997576665, 2110545427145415, 31, 0x9acd7c0512ab138a9821d79e34c013c21c6642512129b910735f5e0c2f5fd64a23d48e5468c473ba08d607fec2c59404aecb30404a5f277006d9a9a45e0084e0e34820eed5298010d1d73902fb2cb09001990df13453fc3ebe80a4ad5abb80c62137ae2054606b244295697d012dfced9e06cd7105d600528c77d4089130160028cb264a013db9bcde209dfab6b879d784a3e⟩)
  (.leaf ⟨2110630644839765, 2115195639364585, 31, 0x2888c4ce4036ca4c6c0266626e670430ccf6641ab0a7eb10ebce382880b34e7b8c1f7b421f2c3b92b92f3083b31b7d820b7e4c2829dd02f01007be3b9be14002f231c5bdecb8c407440768848434480fc09967613a425ba7dd4f05bb6784381792818d4013d1061d042a005b3a1af50e214011775cf8e1228dcd8f48fc964351044c427884022ef2d202901d867040f96d2753⟩))
  (.fork 2115320243735415 2125588315556485
  (.leaf ⟨2115320243735415, 2120842214556485, 31, 0x24311761f09e59de3880f7cfa60a19e91dc04c0730ad610212ac6c7f804457aa3c0b399221e48302ea6820a16fa026870b8e7eca0753001d4c27a5511a90dbcfce558df7b3f99f0c3145cbfc4a28bd69a06f765c5e9849587a24055a038c002a012e0a421efcb77a433fa09f960a09f137f00ee5be5c00ac05c7e6405881c6a000bdc636c42cc07d928119785246c1d7f3da00⟩)
  (.leaf ⟨2120931919357485, 2125588315556485, 31, 0x628f81b9f28701304643f4b97a171dd28769304a15b3b8e1c8d15534017b5c2142123b63223c420ed349803f6ed82ec2034b3d5b02522cdd6c10b5b17f911aad73be888379ca4c0968785a7025e5785ea2d10783c480f1ff96ac2b68656d24195b20755084720201816e2e547701f2ea42281b1f8d5c7003f6f822c1185286a40aaf617760024fcf446031b6f33c81702968bb⟩))))
  (.fork 2125591637954585 2168734371711235
  (.fork 2125591637954585 2150141914656485
  (.fork 2125591637954585 2139661539364585
  (.leaf ⟨2125591637954585, 2132190521176415, 31, 0x2d5c5be8f14c09432500da5f385908fca33cf01dd298e300f8d2b34b8be7bd89ed239bab868c4287ec24c03e23a87ec85cb8ac0401d5ab25284cffeb1f0059c3dd3ac506515c95088cc1fb1c440bc010f09351cde78ae99259071b268acca873e5592c01aa8f818b0bc280d1b907a84d01b89affe07c0122c999ce09749e864e15ddc510c812f6ecd020e60d09b182dce123e4⟩)
  (.leaf ⟨2132568786650235, 2139661539364585, 31, 0xaba7f2231e0d612c90682badd640b15137564752a9a3d429ddb30f701e62fb4b96044a6e964032dbb5e9075c85588d0470568150a8b0625f064a366d392bf2d503408121457ea00a131de8010cde7b3206c81bef6c13b4159ec4aa4633d5031561802c050a35dd2403b963bea0805ec6d7c2052a89d310006e81fc279720b7c17a0237b3800d58670d2843a889283b955ea17⟩))
  (.fork 2139715190364585 2150141914656485
  (.leaf ⟨2139715190364585, 2144327903188765, 31, 0x72464d9eb022be4a930485efcda927c5bf55b4229d29ae9068771dad821e3305a50d875a6acc145bbccc511e01ee0a038e64af8c039b377e3843c91141014c8b694d01eac79d4f05312b4770458d68e550cdfa8cdb44906fa455005827b02054aa6bd4205768287a0609dfc6a40086683e641cc9d67141ceb78ded41caaf2ab91d382ecea8846fb900c06161be284022f70fd9⟩)
  (.leaf ⟨2144329529042335, 2150141914656485, 31, 0xf1bbf9459195d1695b0070383b2d10988719e8153d9358309ef61acf838d8928d41ec986207435f4a994401381e6b4c3903ad99e112e43e2684a1a3f25f1b49bb2c904c5f2caed278e9668641964f5c3328f32bd7ac31e7b34f50688fda1b86955dbbdc104fadd5b87908e0e8003675ea6f42e499593c050aa732b4590a08e4f026cfc0538200472b610e3a89b33c50b2fbdd3⟩)))
  (.fork 2150476633686415 2168734371711235
  (.fork 2150476633686415 2158473823349765
  (.leaf ⟨2150476633686415, 2154640903423335, 31, 0xdc99e71c06f2a86fdc2bd2a2f93007459f6b0052044f1405d66e04481e96f683001de042fb09d6fac54601e667eb9cd7a79ccee21241dfafc074ea3a1d165288c1e8053a03abd07927344b810aa51ce2107382e62406e28426f12aebb2acc24b7009b608a85132e4101a2f3712bce7ece4c54211381a064c0b60a4401d63d460a721529a43c8a62c2f000a9af940318267f9b⟩)
  (.leaf ⟨2154738529042335, 2158473823349765, 31, 0x66a4196310afc81148372b84945179feaf2f00b6a05b410156384878b243ac4ba00f8768d940c06ec7951a384ba1cc137627e7a0602cd2ae80c50ca0f607da8132a43f6600db906926f29c441b2940060641f0c2280383f8035077fee66304fe68691416d9246ea066ca66f930829550f240b4dfb6eb044dedfaf01cf771a8904beb6f394616a169c40b32aa500c1a4acc559⟩))
  (.fork 2158780984343515 2168734371711235
  (.leaf ⟨2158780984343515, 2163891465532515, 31, 0x1c6a2ab79140ab1e4b4213012e4a04a392496817896bb82064b413e4801c4da2003af21a5d30ab5888fd71052ca297c00c0216ba08cb0abf588bebe97600895c3c4fc8d4cf75a403a482204c0f709be9f07227e12d029e38a82e1fb441daeca6921e51701671b1760392121aac08539f88ec906500e9e096a62b07431b24cd16047a7bd8a81a6e963f106b136c5584c58f445a⟩)
  (.leaf ⟨2163923096811235, 2168734371711235, 31, 0x32163e2a404a88189487fde999631adf8f876054b6e406525a55d46f0838bcd32304f7dbb7ac019f238090f9f7bed7418ebbdb9a063185f9a83743086ea0adf2303207b27cea690004ae9db4011ccd5170a0d3ce1e820b4c34d40e409e14e05818fa99f088d8441d42bb123d5003b493aff0991f59ef816ecdb79341343ebc0c01f3a2f7f021e48aa2c24720f49980253b48a2⟩)))))))
  (.fork 2168812591642515 2485809445566485
  (.fork 2168812591642515 2330106240798765
  (.fork 2168812591642515 2252501654433515
  (.fork 2168812591642515 2210319006576665
  (.fork 2168812591642515 2188702659942335
  (.fork 2168812591642515 2178085033467485
  (.leaf ⟨2168812591642515, 2173079425650235, 31, 0x7c3308ff403cf5dcb6021459fa31033355d45c08c4ecc6705223288e81eeae5bab14ca3e9d700085a47e706a9ca0d848181ad5e70ed038f7c03015ddade0a408b0b38518528a091908df7ef826da940fd1330d6f9e8452c7950620d13ee088c13619e700546c9bb780238a71bb010a23e3ac0eff77bbc0befc6a6e4050f914880c87d4167c1be9127430bb451849c2c863ab5d⟩)
  (.leaf ⟨2173650296954585, 2178085033467485, 31, 0x74fe0ef0d04dd5eb85c3d72f7c470383fb357014e0de3420564b0c3680d4fd08aa064354fd780312eab5e15c404fae8282d5f7ec00a0b284445cdb6302b05907d97649bc736cd400a5a974b48b185473614da833740618f229730c2421da6803e5632ed167d9a75e85b76cd2770e589e3d6841ecb3ec7013a75ab743b1dfde9105e0a360c0068856d3600af1f4168b2e8d3b15⟩))
  (.fork 2178131914656485 2188702659942335
  (.leaf ⟨2178131914656485, 2183012064349765, 31, 0xf249da453018b942d04006a537b822d6e2569436a7518aa0b2ec5655c23bd4578e05542529780e31b63fc3d21da3e7c14bf410630331f4267403b9aca0016e0c4901803fc456d51c125dcd3856de0f05203f5580bc418ca72294178769122c9dc9c6f770b2879bd240a887cf840174d4619cad74dc4340a09fa5414062f192e90596ddf19c37c95e460017171df341974e3d8b⟩)
  (.leaf ⟨2183157985343515, 2188702659942335, 31, 0x1f5c56f852b16c6a25c7b671b2a54f7c14d37c4d21924170c06544a18610eb2b5a00d5ffcd64ae0053a03040b653ea415f9305d407a085d4f8bc58cea14163c8f45380447295270e0c2eb84c2982e878403cf310c8889b1f94f002a4f7d54025d71f64202f5c74d0c015e24798058519415c045d414891b0e5cf4c40e784462a04a96eea1496be167ee01f2ae75bc200cf9cc0⟩)))
  (.fork 2188950410750235 2210319006576665
  (.fork 2188950410750235 2199856806954585
  (.leaf ⟨2188950410750235, 2193751111176415, 31, 0x1d4bf441501527a100434a290fb8216f1d6ab00965c09d40ac7f5128020a06de481157ad02080e065adae02719c1a8c10be2dd8d03ee419a642adf6b91f06c90a8b24a1cdd7f83073db14f9c091e533be0a93cc67f8389ffe6fa0773ca31c80c4b9780c24fd2d185c2e480b87301e0941e494c9a8f4980f0cf5fc300e044e8ad3445f7169846de8b9910c32ab568808658cbff⟩)
  (.leaf ⟨2195098011176415, 2199856806954585, 31, 0xc365d1320cd1073b306b02cd7631b7ecb014423065a53d2e2a39c11807e5b5b16026a4da1701ff853ccc04b4250554bbd1fa8710a46b21d94635c5d87b0b5c75a2f82dac618420636ff1c981cbbecbc31d1215564448d32202800d693a4004c42aa56716cab794780983647ad008185eab00971bab0b21bd242168078a9e7840783b7344871f1a12dd03ce82618430b31af07⟩))
  (.fork 2199868304323335 2210319006576665
  (.leaf ⟨2199868304323335, 2205399424233335, 31, 0xd49cf05860dbc5c563849900c0ea10842390802e2d8777c0c1e197b1436653d08613807917381b8466b30066092d7c03c2f700fb02f00c6e04a093af13701e12ca1e808663ca37032750783cb6d819a7207daecb26ca24fe9f7e197458f7cc12b34c7b915da651b4c2cb3d36f80224541fac39472975e0b369a3628f32b974ed14efd77b44085bbb04206707bbb400b4123ced⟩)
  (.leaf ⟨2205571064349765, 2210319006576665, 31, 0x9cc7b8bc116844ba2ac14b0224d807d7ee05c885f5e9da100531d503c2284c20ed04ea51ecb435b76d1250bfd0a1cec8f418282004a13e2e2055cf1d78e0fe0074d70186d3dd5806f294fad438ca5dcf02b4dba962052302bd0703f50c4d6c140e2b87d00bf9132e025e7c78d2143f8564545ac13d6c00d44d242f006ef67f52020eb821001a56932020aa2e6a9ac759417372⟩))))
  (.fork 2210508049364585 2252501654433515
  (.fork 2210508049364585 2233034343735415
  (.fork 2210508049364585 2220931919357485
  (.leaf ⟨2210508049364585, 2214958750798765, 31, 0x4620a8f50b044040c002c98c4df27483c766c0be6c11b1002f494b20b5077f92405e18c920419cbb75ce018fbe09ac179c128050f85611e840109a866f0418e173140ad2dc00308adcbe6b008e83a93a163a40ec443bdb6e72122f08063540c21866dc50fec5ef6c0c108c7a31c40b8ac843078cadac0c0acac838077c747151fefefaf7c25eab0486020d18ffd80f235bc55⟩)
  (.leaf ⟨2215050061957665, 2220931919357485, 31, 0x650bf54104bdfe5604082231f2200c35b064448ba22d7008218a7acc010b6540d09f2e051b00533303d72d6308ffe4410809bc8038a0f72088c3b234b61d6f6e6f401fe0e8a881b79c4f3616f5c969b410bc90cd983b1b378c6208c5252b8b3c28b5d803a9c1b55c3ec94d2ad03240cd86c004c2ab1312ee1021a808c116f6b1819893ec043dbb1596241cf212a4381014b61⟩))
  (.fork 2220963462045415 2233034343735415
  (.leaf ⟨2220963462045415, 2226466380957665, 31, 0x3e63882407e1a408900127cda41055af28938766db20d5180075c3a410b1c7ac6097e4997ec8131287dc03d0a7f33419e740a441622a922b83e32044b90a74b7955c6e40b93df0af3fb5c7c51aa512540b711256a076a5503cf1a3856d3611a6a535cc0505d86c74202ff5c6502abf895841521b87aa132be172843e0f4eee006ec6d7480ce2b095980bc5e33e4c44bd83552⟩)
  (.leaf ⟨2226560786867665, 2233034343735415, 31, 0x57ae930b60c6732ce0484c8e43461fdca6d4902d30ff99e03697ce164051c94cbb0f4da902643f1d932e31c65c183fc0df21ca610f36c2ca8c823ed376b2c6cdd13f02933137251d237d13508a784eb170a694753459767984e502a05152d019e86ad9a0d6857fbd41b423d8f30272eaec6873d9d6d4e08a8f34c34a388afc2e01a6a254700aafdb6b408d702eb845a65a1cee⟩)))
  (.fork 2233125633686415 2252501654433515
  (.fork 2233125633686415 2243888945811235
  (.leaf ⟨2233125633686415, 2238704213323335, 31, 0x3315fdd7211b8f631a446b5d1c0303b000f3e41e62fb4b917731691b53fdacf0670108d5c6b4030a1a5600cd5beb3d80e682c24c172c5387f022615174a0a0beabad405c9149c304a0e886641354be827031092f70812e69046b0275773c986f564bfa509346993c036f9e8ece2cc82351fd016fab54c0fc80479a8314f3d24a015c1da0f0ac06adf922113cde40c27fe2f075⟩)
  (.leaf ⟨2238819296954585, 2243888945811235, 31, 0x622fcc3f5212f3bb960a344546040b5a2d30386035f5a22147e6d977c49cea66a6070ceedbcc24059f1540662a97ebc95e688136039fa88610000a4688b02534a92c82c735d8ee0de19ca8600921355a3103331be684dd649d5029ee2bbbc4045ea7468043ca783d0576e42e9b042e403d3c1c487522206161be2847de6f05c806cd44d4e07d577fa1d0c576a43d8081d5250e⟩))
  (.fork 2243908223686415 2252501654433515
  (.leaf ⟨2243908223686415, 2248186975343515, 31, 0x6fe96e916015f19ccc04690780650ddb31b6500c302792a0affe528d0030d3938123309824185854562b12acf2726e048180a8ec0b24ad08c054a01332c178420726816ffb7f73023611f3b81312c8dfa069dc1b2380c1137cc209e8a0a3ec2bc236a1d0672e5e34c7c11bc6cd1cec9201e007beab78e00dd977df007481111e00514cfd001fd50d8bc058c8d63c85375ef4ae⟩)
  (.leaf ⟨2248228234839765, 2252501654433515, 31, 0x21a397df2126ebcef005f6d93310ae8585f641cc41f1d32594a34280418e07632006ecf0bd44019663fd04991ed1183e58e190b11293e8ebc3b07c3d90274c1524e412b06986207ee4d04983284982590780c428385591e4c75027944ce3c27e4f9bd7188dbe5fb404600f39d1d8b8fc48c092ef7618033cf4dd8431fdc07250e59220e5c1f31e110903229cc4d047433c9e1⟩)))))
  (.fork 2252542098201235 2330106240798765
  (.fork 2252542098201235 2291846455532515
  (.fork 2252542098201235 2272226761711235
  (.fork 2252542098201235 2261278943467485
  (.leaf ⟨2252542098201235, 2256422919357485, 31, 0x39436873725c9a655402508ddd3b006874a6202ef5e1b1f0823f0b1b40172adf8e0b3c0bc7840b13a30ca089d8b26f8232d563c407523789680d3aac99c05c984be70001a72d6d22a0a457703e675855703e29db5f80755cb07d14e6290a8443d345326187fec4ab83af101dd40797829a244616c252f0d0070f5e42412f672b1880b8b5bc4530d86310654d394180d082f820⟩)
  (.leaf ⟨2256473184301235, 2261278943467485, 31, 0xf2de769909ef699bfc068dddb744ba9e8a4301702b2c640429cb03c4391e37edd0723c6019c20fcd83ea074b86448090f7e5e3f144a532df81313134bb0322efeeec326e77d5f2765ea3384893fb932f01a4b246d4835e91ade0586d68f6837902bc5b04681008440c7ef2d870cc599469c1b457f56107e6f36d4460aaa5d88050705e3384ddfe007e0347a7bf6c4826d898c⟩))
  (.fork 2261930319823585 2272226761711235
  (.leaf ⟨2261930319823585, 2266769243735415, 31, 0x2f1fabfe70069748a306a426ab8a228eea12904c9181223031b131a640097f2dbd128df105ac8be0a43bb025b90ce047b3f3007b07780a79f44120cfd120477ee617071fffed05004cb003081ad8b53a90865f96580a280092310cdfbe36101b492823f069b30787c289eb1a6409f4d342d444f9f27ec095222343c170aeec6b20a5e32f540364cb69b1934959280483d81876⟩)
  (.leaf ⟨2266786510750235, 2272226761711235, 31, 0xb40af89005d506c09ca91bf648d02ebd928440bcfe805a04127c90641fcbeb6c51a2930aeec2e7fb3ce20c1fdfbf3c27787ea8429ed40e5906394aa81e1d86fb20b8b68e10a78028d59b10804e5bb3430bce692ec07f35d023e1876f9a67821df338110122360828547ff8cf61689a5046842b2193d00f67426a28d9354db54056f569c700ff4a2e7b00191092303c40f22f2⟩)))
  (.fork 2272581441542515 2291846455532515
  (.fork 2272581441542515 2281081674301235
  (.leaf ⟨2272581441542515, 2276985580176415, 31, 0x20f87a85a0f3a9ce75c0efec7e2704f75906e0026492421010d44982422fe70a1b04cdc89430227a6d4ab026eb583602e30792f802635eb15805e34cbe7059ab6674c562df50ed1345a86ccc7adeba71f057429f6701302ad5d512d0ed4b7044fe3436f114b6e50e441b8fcb8f1c96c75e0c06369068004c4fb93011323028c140c205237000b01bb8503b293bddc1b7150bd3⟩)
  (.leaf ⟨2277425809635415, 2281081674301235, 31, 0x2a79793e10a7365ef8c218711a0000dd3a6c1c36cc5dd8617dcc613507553b317500047206801b46af8050b5a258ed028d90c80307df05c0640f2f001de001c250a582df8d632d1414a3131c19e0bf9ab01edf56fb01fe80ca5502fff482b05604db7b3065b438aa8cdf43437404ce7fccb808e71192d045dbc11d02aba6de361290e8435c3332384f71029c158140cbd2f35e⟩))
  (.fork 2281091893423335 2291846455532515
  (.leaf ⟨2281091893423335, 2286012803188765, 31, 0x176b499d30221b40c6002582d8d740602426c4bfd3f6a43058c2e2b74f72126f8115b70b37b4211e000af053a304cd02632765920fb8c069b818521babe0033d7e2d8039e621461d3add7bb01cf31cb5f0f4f89e71032197f7bf0c993be57c2310d18c507c21f488825850714a037df8c3b02f369ecce028275b0dc2615187a51bd5a3eb2c5327eaa2705fc86a728468e0fcd1⟩)
  (.leaf ⟨2286091921057665, 2291846455532515, 31, 0x2bdb32d0d23af5250f800b9bd6af096026f37c3845d130d14e23271cc0487d79a205f5cc1f85010ce9bc20464e47c6020472c7a306f2524cd80939c9887240a5306a012fdaa9071e667d92b8e39624d4c0a28033c6875ab96b8f000547920024be2e36b245fb61d580966729d300d693a4000fa5be9a115c2858d9c8a79099d01143767ee8702e5d17b1637fa16d01dd55fa00⟩))))
  (.fork 2291969884343515 2330106240798765
  (.fork 2291969884343515 2310798933301235
  (.fork 2291969884343515 2301476995276415
  (.leaf ⟨2291969884343515, 2296553433333515, 31, 0x35a4e9000200eee38c0f603ea7c210d12b8540d61f2b2a08607263303924aa9050fef2907500bd5ba2da0091ae728454eb5184f16d4a0914c443d695ce0ce896f484d59ffe8b8007f24ddc40cc8d9878005521159426ea0a10717ec2ff8c414d2221c00cc96c459855cdc1db000ba9ff0a058719ef0b18e94448f85d2b7f4d3073cbf77388fcc145d503d632f3284c30c3f24⟩)
  (.leaf ⟨2296578666766665, 2301476995276415, 31, 0x744c13afc10761e7d24d922ba76a073c15581834f00180b1230932f3419a90178c0349446cdc170f912194310859a000c841bbc305a08fa5e800ab924311029c6b1280bf2168cc0559fb9d8c03aa75be717a492e1f40185feb5d00f2184d3438c5688581d27aa96849141e252e056d8f53b4035a4e9000cb8c9c8081dea36c1a05789dbbb090aae19d715fafe7484187ffd12d⟩))
  (.fork 2301525809635415 2310798933301235
  (.leaf ⟨2301525809635415, 2306589345566485, 31, 0x21e1c955b23f5219df00169e9af6037017b2705fe0c5a4d01d7fd8614ca24a7311010a0928506ee039e580aa5951a4419d4ce02825178d3d940a575aafd0861c4680016ae23d8a0c1e197b148af5072b016e9036c0405dd3e9fa06ea74c0180477770d00cf0d6d5901c8cc12d91776dde4dc1420f8a37135065dee450b03484f2d5723bf4014da8686e197458f7cc105553d8c⟩)
  (.leaf ⟨2306817558457485, 2310798933301235, 31, 0x5d397ed6c0b0d4ee63c36adc7d440c089cc20c52363ab14053a80fb1c264a73774102a30cff0384e352a10624ace3d81a21e4bcc07a08d4ea41bd09f40708f44dd3f00a429c5ba0259aad5cc025514dbc0d2a4f000409a8c9e8d101d07b3b8dc25f4a5e15fb56c2d01bca53eb520a86036840c2b031210c2c8faf382682857e802b4a91f6c13252a34d0d0e17477c26e0a1890⟩)))
  (.fork 2310962287867665 2330106240798765
  (.fork 2310962287867665 2319446154188765
  (.leaf ⟨2310962287867665, 2315219478823585, 31, 0x70cc53df07507990a86d45565ce0f6fab61446ecfb6ea20579d15af802b86cc61113b8c0160278364c580bfd8e25543790e1cba156c65be981c400a337087e594b70218711a000ff08024400d6b2fe090bed8d448c1ca25beb9043e98e5585e25420c6079b2b132406ad8b426065b5e7348081997d2e011dddc340a1e2c4eda380d220b884dea477bc00b92cb6242b1c0faf6⟩)
  (.leaf ⟨2315320674301235, 2319446154188765, 31, 0x705f96a65014c318504236a0a60304c8f4c30c12eb5289b19ee35b80814cd6726e147202a0b8123cf6734038edb790835437eaca0404a088240211bdb1c048c87e7fc06e6253fe0348bea87034f3b70db297e1d58881dcd10ec92355dcf7801c29cfd1a1aa431e8c42f8f8139b0869e1a4282aab48ed518a608d2985fbe0ef38177abe9030152cf168500c30f24982441405ee⟩))
  (.fork 2319510940542515 2330106240798765
  (.leaf ⟨2319510940542515, 2325241518357485, 31, 0xf429fccd07e2fe14a0238fa34930e788b9244778fe7ebe165a719ae41b1374e061852e2c038299f90e251da9540f3c3e2d2df9105a642d3d43f22d135101191dea7402d02bbbd1b3b352dec74bb53be91288abfaf0593229adc25542391b8e8281ef280d14b31d1811c27f7e61dac3279f82c353b98f03d87c3d40a6f3a8f5d0059672b3c1c19da4731e0b1447080a60734b4⟩)
  (.leaf ⟨2325482174735415, 2330106240798765, 31, 0x7e1a1e634145a2efbc82229d20661cb473d934577e6c09506aa75a34033a50415901c667b9c40ad97285109856657687d02ea95023e1a7d7dc070ccd01a48177a53b40b109c55e0cb95016d01a24a9e5508b4622dc03221d93d900b0ff250425d9830fc0881e5d92c033afbc9c01979643c40e5f742ff06b9f3242809528fc2f04ea593030e83bb586c00509cbf881342ee327⟩))))))
  (.fork 2330129483367485 2485809445566485
  (.fork 2330129483367485 2403021276650235
  (.fork 2330129483367485 2365206240798765
  (.fork 2330129483367485 2346269204323335
  (.fork 2330129483367485 2339037898586415
  (.leaf ⟨2330129483367485, 2335160656766665, 31, 0x2412c117a0172c7ab3455d30637d04bb3fd59c7f41eed3905b1162f600beee72e900d693a4001e2cc310000d693a4004a8194ea007dc9d6b20405240c8f2007c12c24035a4e900078b30c400035a4e90012a0653a807c8edcdc61bd9fe47803ac9ef757030cf1b6403b1afc776388f213d4048028f8202dcd3db3d45d8e9302d05900a11740a0fe3c2421cf393e600a664459b⟩)
  (.leaf ⟨2335220056532515, 2339037898586415, 31, 0x1cbc83ad8094f67b5600d43915ff0c7f701c9403ba8a4ce06d3ccb4c40f1f8140313c1e63bf43e921196f072deeb7846e379e83e19699b4860a12a5c6fc0e127902641abf0aef90812e2602005e58192d022f28f36c5cb14e1fc0898545d28282faaeb502f4b53cf0094dee42f025948f0f0195dda19e11a3e7c5703900473d609693048ec42a9a0f870493b97ce8643972849⟩))
  (.fork 2339038994367485 2346269204323335
  (.leaf ⟨2339038994367485, 2343269061957665, 31, 0x9f50a4e100d693a4000b2eee6680fd4a9a0e04b736698304b4b6c1d0819d7986900d693a4001e2cc310000d693a4004a8194ea0079832061c2a0a54acf008c5fa4746c0e31c0c17a4de3f940e7ea21840d324c7ec903094869a001f6836ec24c96e1e3056e7918583e596fa2900837c7c9c378dfabc610826e113c36ba1aab81e507dd5d46188872bc02b7f6915c13c73285c⟩)
  (.leaf ⟨2343323333333335, 2346269204323335, 31, 0x58fdcd1b7029f3baff00b93290c10407a3317c3ea4d81400997b6b888218711a000a04abb9580defe6283053d6bbad80992bc58903c05919241670906590750ca7d9019fd269fd018607f5d8404bd399c0511f22fcc1df50282900960754b826fa22c0107220c43005b3a4f9a102577604201672c238c17f416d40c0858c543f1d7c999d400a50d3a0b1b4ab9e4e4035a4e900⟩)))
  (.fork 2346299443433515 2365206240798765
  (.fork 2346299443433515 2355322168942335
  (.leaf ⟨2346299443433515, 2351173491642515, 31, 0xa7fb62d2701b21bb9fc49e8560720f99a6dc38eee63958c08092785ec1961291b314d92d275c22c3689df011df007a890b1192390d6e12afcc35a9fdec90aef1508f40ad3b658612d43b4be4007d6901b00b855fda81a6e629481692c52dac2037d59c902c283b5dc591aef9c00c728d06d400de32a4c10c7c531543789bdfe7009f5ddcdc0acea94e412c45e34f0bd829b9a7⟩)
  (.leaf ⟨2351198415556485, 2355322168942335, 31, 0x87745fe208cb558f102a838abf6018607f5d82d864ed411b892a20b83951908fc014571f16c044166eeb11b910882c116ded7c30d48a6cafc15a157207186ccbcec007412454102bd77eb8c2ffb222f118da6788d464852381b0b9b56e6bc9bd71736001bda4121c22624e4ef0fab42437c25a6915cd0487501e603c3f195450aa067cdcc6ec0c4a4f10165b301436d078418⟩))
  (.fork 2355421684443515 2365206240798765
  (.leaf ⟨2355421684443515, 2360395786676665, 31, 0xedf29da1d364bddf8cc3c4a3473103d93f29882aa9b9c0030a13b4878a91ac9dd30c26a992302deac5bb002695982ac2401c171002c67606740f7e4bb3206d94d1b0818ccdd4ca2b64238c0c3a27bc39302db5c7adc46e1f7d96027a3c9e14263fe90df00aa655d081059e9f1614969fff040e55068f2058d10c7906d4c5af9e06dbe380500617839ec0244997be02cf02f1e1⟩)
  (.leaf ⟨2360852619042335, 2365206240798765, 31, 0x2e79d5cd153465bef87f6c389c8082cb287a056fdb37be0668766bb40ef7479e70c79b7741c5aa0990700139260f9c3ddd2bf8205665e106c6342d38210a27ac699018fac814b01f32651d44c05de2e102ad7aff00319d8b9ba169d7d2f202425655311b517240540c37249d52d479b8360009dc69150053a71edc59e4b66a3072b1df5d81dffbd73c063af4197067e5e94fb⟩))))
  (.fork 2365304928042335 2403021276650235
  (.fork 2365304928042335 2385580327145415
  (.fork 2365304928042335 2376706898586415
  (.leaf ⟨2365304928042335, 2370465761711235, 31, 0x301fb610a0c816a096017b98d8f302063fced0695f984db021a9aa5245bf1701d509a491997c3e3fc0e860d07d7fbcc4e0a88da3044a3da6f03bb6fb8255e888e6840028628dfe07b7252b3c3967a5b83119444d70c0cedf679706f6830bd84d6f509b20256e03fc871cf5428300465eac7c492a04fbd0a4a1a6ec867bdd212a06be8a6c085995c0679128df105ac586ef1317⟩)
  (.leaf ⟨2370663419823585, 2376706898586415, 31, 0x18edf45f8128d7835a80b3fb6a15155beda1d43734251230c4945cec980dfe40e806b829c4a805b4a0af50930ca0d00183e299d6004ed27eec9a9aa69811cb7f99d1cb92cfff4c0bf9bdeba82e16d1c080492a19f280c8558c190219d4508834b0915e60cc00b31e003b319b160776c2a9c08d15a191f0e6027bbb8a91bf648d139e8995f461bfc6b8702b188e79cbfb3150ae⟩))
  (.fork 2376733555666485 2385580327145415
  (.leaf ⟨2376733555666485, 2380301499260235, 31, 0x48fcff83501d7fd86140bb97b720053798fa082f51d07fc062c2d0a8c08eff468f0c5873a8842379f7c4b00b964db901738df472002a1d4e581e9123672008982567057f4b7c9003c33c7eb0660a518330ab7f90d3c41d7d1b9e0e3c1c18902369ab27211cb8c73f01b088a78c1f93c9891818fe1559f051ca741f82039f3f620b60035ac81cec2c0c524d0dc8b483cea739d7⟩)
  (.leaf ⟨2380471335811235, 2385580327145415, 31, 0x3f3cc0c5310c4111f8c43494732c04da268398170b994ef0af71256b830ecc322c06d720199077b87fea618aba1341450fed2b73017da0527c20214c06808c2726f6ca824ef4d519635719f4433fc3d7709ffde55f41d301667b108c6c7f7c52b36626412b734be8433c6fbda204fef40c608f346954116b2bafd6803b53e7411ed9beedec08cfed17009b5564dac3c20ba4e4⟩)))
  (.fork 2385616628288765 2403021276650235
  (.fork 2385616628288765 2394420425650235
  (.leaf ⟨2385616628288765, 2390705930542515, 31, 0xd6418bfc1362ca5d6407faae98752cdb482bc2d1076b020f3a6f76e44d8455d211ab8887dec3b3f2f37805ec2253cc1949d5c3915157e369c459c0200301dcfa5dd85c5e444f516f99a72a4035a4e90003e96fa684570a1636704b57c797821461ebdb15973e3e5c191c0093d17607394600df8f2e6204eca610b412a4974a51ae1f8b758136698b1d0dbe6817287c2ae527d⟩)
  (.leaf ⟨2390781270176415, 2394420425650235, 31, 0x20768c2f079ad4296c178379c350280e5f72c04c1d521e0145fdca3497a9793d01be11f22f81cb7dc8c70593344e600b3a406680673a75b4c16a01b155207a9ee66c146acfab81362ec5ca00502d353912d8d1ce9c1e4f0cae506a738e9dc15d2d546302dd934e0c042243b451aa4d26ea00e7d839ef0c87b7001c22e81472d14789da09405319180333a4a8a76c03a4df294⟩))
  (.fork 2394444343735415 2403021276650235
  (.leaf ⟨2394444343735415, 2399041489288765, 31, 0x308f44770259aad5cc0a5b684220d92eca0a0215a0502f07b05fb75495aa20f6021cf0b1b9824591da5e16f99a72a4035a4e90008de39fc584336ecdf20a9384eeb4665ccde2a110022fd88114a8553a00a83a22141f10f4cfc01c9424be0070e7bcef0dd00375a4885f8303f1d86b5575413bba235e2459b390500694c7c1e06108f71c0b11d9418a0d1f3e1aec27060269d⟩)
  (.leaf ⟨2399061245967665, 2403021276650235, 31, 0x1af4bd7920cf5a09d4c0081da58322ee9fb0081cce4c9ba012e31411803cba684d016382751c21b7dabd0039c8f3398b3f7a814d15aecdebe87be00531e089d98725c2f400019e1f4309948c2f761c089073cda93dc13b05d66a1ac835e96c02ebaa5ee093285fb988e5102055025e9a90c419912856b0ddd8bcc1c01b8d500c02892fa08810b1e601d03083a8698335e6fbee⟩)))))
  (.fork 2403243323333335 2485809445566485
  (.fork 2403243323333335 2442625349201235
  (.fork 2403243323333335 2423133332333335
  (.fork 2403243323333335 2413960054188765
  (.leaf ⟨2403243323333335, 2408933342333335, 31, 0x9bb412e006c471ab7480c905a6a021878804ca14ec0bc60eaa2f962c0703dd360061b03a0984b4e2abfc1ffc01f7d42a4fd0db02b7eaee40c1c4cda3580404a302e80fb9aa267005d38cf5c102bd58b70b4d12c868b49653cfc5485b2f3cc52afccbb411d550e49855bf5abc9050ec613ac0230c91c413d23fd9408c81c97b0159262e70c1f637fa06032bda9b8814d7a731e⟩)
  (.leaf ⟨2408980304556485, 2413960054188765, 31, 0x44b43973006f5f96e781a9686c7412ca8f8bd018f87b3720688c660f40eb4a59a7160a6681681194f97150caab5d9841ac05f8090340ffa47c66e6ed47204afdce6bc0c3c980942371f0dcd43ddde3c8e029f4cc114107e9b6453e35782ac80b2f502752582950a74502bda662163f386d3003d68c23b1a53aa75ac42302df721c2fee75c826d47e29f0b0af34b304ffcee92f⟩))
  (.fork 2414126405276415 2423133332333335
  (.leaf ⟨2414126405276415, 2418851780364585, 31, 0x17685eb670485b62ad4539277359038cbb685824a7515082235f8151805438203803050451fc2bc03ff8909745745fc2084dcf3b163b8585603114c49f41cbae59b0c0af7b4cd506968e89d408a9d3086047b01ac5051ca8393c42ec6a95bc9071d2df51d9facd618241bbcbba11762cc6c40767c749129e2161b7026d397e3800ae1b3184037deff3a0454147adc2ba343883⟩)
  (.leaf ⟨2419510940542515, 2423133332333335, 31, 0x5bfa4b56a03c5774534057c09dde09f11784a01c41766da07067691cc096b6f05a1d4446bee40ca5287a604907d4d0047152fd03005b0611b0017ff2c5805e7408e281a2b6aae107fa42890878c5068ca138e0e57101bb2a9024120f6061d807d74dee306d778ed788ccc2985a0297d782ac16565f054071fa9e9004279b2369193aa3f0fc182d85ae21666a4ea4c0a60734b4⟩)))
  (.fork 2423154971957665 2442625349201235
  (.fork 2423154971957665 2432450005632515
  (.leaf ⟨2423154971957665, 2427539978942335, 31, 0x2475706a12ed4becfe83327718c915193adc889a81a125909546da41007cf3da3c060e3e2a3883376cb7d280305bf7d14515869300dea1f66828b131bce00d693a400072d2578105bfe765fc035a4e900043b1a3abc39952bff10135af2cc04e1b06f9c0e7d25662c2367c782a0be566977c035a4e900044b12e034018b38b0d02dd4fb798035a4e90008d234b4dc1f290af28⟩)
  (.leaf ⟨2427639043467485, 2432450005632515, 31, 0x6955c9de00d693a4000bad3ed1f0052d0ebf01134408e500d693a4003934c6166045333b4e858419bcac157d22cd9821f946f7317e34af95c9e0c2cee80286fc4d50ff12ff8203a5fbed07c2cdc3599f0c676f50e0230bc857c065aa6e12400373e2a407067691cc6e944cd440a463a1ef02803b948d19a0367a842508ddd3b09f2e39704537f736590f3a33e4f00f1a2fa70⟩))
  (.fork 2432511149586415 2442625349201235
  (.leaf ⟨2432511149586415, 2435868049586415, 31, 0x3464dc23101e8ec9cbc51236dd0502cb33fc2826a507c0d0c99e6b4c81620cd98924a77954ac227bcf766148e62c060194d2fb6712121ddeb012336f1f70b8a8df0b42eee6680d047fccd70011bc0f1a41317ac943c055ae482c16172ee4180313f959300d693a4001e2cc310000d693a4000b2eee6680fd4a9a0e004d6bcb300138e415c0565b8a3fc02d6ee04985715aadc2⟩)
  (.leaf ⟨2436242914656485, 2442625349201235, 31, 0x376c7c462538ab4624265a6ac6605bdd2c160c38afc2c4230dcd7e181218111be1389b1757865832c257263fa6cabc61658ca4a0b4785a230cfd86e2f8155ed9a8a04fa6345aa0d6e12afcc51eb70b1d1488d1f0a80fdd30a1f05d41e9c700660d78ad1285e1a7b4984b403a111b02d42243752951e405ed4d5ea424d4daa4203c41b04289ca3dac4c1b742285c0041e449a4⟩))))
  (.fork 2442699074735415 2485809445566485
  (.fork 2442699074735415 2465676255967665
  (.fork 2442699074735415 2453347685443515
  (.leaf ⟨2442699074735415, 2446651759942335, 31, 0x1fb3208e104b084416050ca53b0902d0f4e1a845ff84a6d00a16a2964054dc842504b7243f2069266e69a00cea50ac0171f9b8380861c4680036c26c1c60bf871693827405b3b708d62e2d4006181fd761012f4e670015cafb4003f4fab6f4210c30b1f283ba11eb43daf28a09222082bf1402895c6c601bad517f08936cabea13306e0cec1624123c1078114a9fc87af8b828⟩)
  (.leaf ⟨2447194444467485, 2453347685443515, 31, 0xdcc836d5603086f123013d34b2580269d4897c2dd0ad4280a5637a5d80840c8dfa1b8c04812804094e1f80611ba88c84a708048e1ca46ba0882c9dafbdf11aed2d9ac7d37a26720d032b9a6850b0c4ef145da192b14203a5cb5f5c0e46f5c05207aaf01032600d2cc0d9a5a2d812856c46ec1b4d818e80c74271eec57773ac130cc243e1842611e015f15b4c47bc01ef469966⟩))
  (.fork 2453409355566485 2465676255967665
  (.leaf ⟨2453409355566485, 2460173610711235, 31, 0x127823e58501386f30c0c0e04654306105f82e49ad79721c367eb4b0cc259d7bfc30c5a7a0210415210d880173aabc381976f68440a3200aa34be462e88f00848699e4095b5783e285c729c58a8ec869b508f80996f01b6f8e0140185e0e7b00347f201d2d035ce1d123e9f9fa200537fb068024c65b1c033022b61062a3084f2080a2d84c00a87737cd0f4b8300d86d8dab55e⟩)
  (.leaf ⟨2460277664188765, 2465676255967665, 31, 0x1725c84c9052fa34ae45e7041b5309eaca79482c14db5e60a924a96d0bd6afa5911b64227c0c339a6e5b61bdb83619c35081beb00c5dd2d80426949c0dc13470546b40780e9fbb2917d43b8476997d49303c68be9c0d0fe518fc109883781800f79dfe000855796b40cb43d8970a4cb49f64487cc0f73034a4be7850192b286502cb5352081826522c001a33d7b502b8e69889⟩)))
  (.fork 2465893343735415 2485809445566485
  (.fork 2465893343735415 2475608049364585
  (.leaf ⟨2465893343735415, 2469710925264585, 31, 0x1d6d382150644d56bd08d5abdb72085e830a8c4979b93831263349c0828ae6634c17f26aecbc6a517cd6f0016d54364017ff2c5803eb7333d843a8645b613c3a6391c18505c2280504ec8b4c49d08dfdc0a3200aa3419351c7b1057cfaa3a82af889b201a1101d24c074e086f8159a65e8e81be8d71350caa1d2a1405d8eaac61295e129e8066437c4d02974bb1301026756ad⟩)
  (.leaf ⟨2469780993423335, 2475608049364585, 31, 0x2f8b47ee50c5b1aa510a5dfc14751aeb193ad048d08e2df03bfcd64241144512020217025c30df51d4d4c12c7701f3c67c0432a10ff54fb8dc70180f680205ae3c7d43ce9a9f3a084fe3ed246aed4be2804176d77c8551436f042203dc39d8143cf96ff16768143c01c19da47305f4e91b5801ce3541705af3107a40c4f043930c676f50e049c7dd368260bbbae484237c7c49⟩))
  (.fork 2475796686676665 2485809445566485
  (.leaf ⟨2475796686676665, 2479884879288765, 31, 0x1dc35f9a0023bfd1a3c54dbc666c0107bf20340816eafe5039b2029f410ae298bc03e96e0f74c1678f416055e9b03c406383cf33001a9e2108114ea4f2e04f42d6c2019f7b830e15d0beab6c96219858007f168155c34eb50cb0061e8c8a40660257d83054a16fab82ad13789a251708f49c238eebe041deff35858605f7736604957f7c38138130add1305bc29841d5330d07⟩)
  (.leaf ⟨2480279516632515, 2485809445566485, 31, 0x250dd7ebc2ca66732d4066078d710c7589f4307cf5330e6050cff8a5c1c833594505fe70b5d80defe628302e94d2e687b4da4d4908924a53541a3a3f42e10817b14fccf4c64ded030cd176d802b27880a0211a6584811ec06b14326b97295434be8fbcc0aa8ce2a38c5b7a081807e6d92a9c1c1c94ebb09edfd1134337df48f7127f81e778a9a246c2a1f3dd244b4346cc8492⟩))))))))))
  (.fork 2485870446566485 4999794193045415
  (.fork 2485870446566485 3746048138288765
  (.fork 2485870446566485 3120993686650235
  (.fork 2485870446566485 2800136087576665
  (.fork 2485870446566485 2644442140798765
  (.fork 2485870446566485 2566580213349765
  (.fork 2485870446566485 2522845936967665
  (.fork 2485870446566485 2506310006576665
  (.fork 2485870446566485 2494297917145415
  (.leaf ⟨2485870446566485, 2490271470957665, 31, 0x7945e77700cc40c37ac5ff15f0db086463cb0034c73adb71785e7a5b027836780e119b370d98178fdff9900f059d6543fe6248a01d8b594edc24a89db26125715cc201aa9d68d003fa8698d8c5097667f05f2be902c0864ab23102dd0e5f502059a5380081aa1ca8c30c3e1c9102d95fea70a23a05a25013011831c26883e95003f98b7b0845debc35f05dad9a728268ecbc82⟩)
  (.leaf ⟨2490669984343515, 2494297917145415, 31, 0x855a33a602d6254a94063eb68f0093a5780b00613f53961b7a33d0e831bac6d540012bed93c2b4ac9a0c06a608f33c00165f66b03e8d2aff005872b6bd05e7ef33340f387e088019d0ecc4026c2d4cc2259552d14c4ded15e5b021f6d9d4412fd6c49a1da50ac8e41c4cbec101e4433565c5506f073403aaf235d4025725687198597484ca95d2b9c109398155140d6418bfc⟩))
  (.fork 2494511684443515 2506310006576665
  (.leaf ⟨2494511684443515, 2498960884343515, 31, 0x29f55bdee114d730e34af19427a90564153ecc6380785e405407bfb0004136b4a40c692d856470abdea7d0cf8dc78a80c7de65a807804339b016574fe6a06bd2f5e4837382ef1a070a05c0244839103720869a81a58003e821d92afb7cd4805c4a7f53b006767e2f8156dbf59818b595b9881834ec7f80cdc3afde829607788b11762cc6c4883341b25019c177d500defe6283⟩)
  (.leaf ⟨2498980304556485, 2506310006576665, 31, 0x2d0cf587d1f86b0358862ec52e9402bc1a98d4c3b3fcb4437b8a5bea43167e5de02350060df4326be1fe4167efb81983e814b27f98637aac702744348ff0a666fe06c12530ce8d074701216017f498ccc0d11344a883500f87ef1703e2f3703acfee8bd0955a910ec19912856b179ad022943e10b9a520150e82b40523ed921318f1facc5806f7bcd8d071429f9d8b16f5d13d⟩)))
  (.fork 2506382649739765 2522845936967665
  (.fork 2506382649739765 2514450903423335
  (.leaf ⟨2506382649739765, 2511148271711235, 31, 0x31a050b00093dca7881ff295fd207853df61c86ea8b3d203e96e0f74891c4c826069448470012c8a65290a9b499150593ffeaca1c7eaf2dec4c9514d2f09d03223300223e4f110af21d2e146979cc73738867b031028e62af5d0b8e699d6419f4bb99d03b96f97003a9e2bd6a0c242c9cf0118f01ce619be551c642f8095fd6111c7610b025cda248915b6046ffc27d65058b⟩)
  (.leaf ⟨2511241111176415, 2514450903423335, 31, 0xee503f970857f0af841cfa83ca914c988385c0ac1fdfe20d230211502eeb0f25702c30e0c8c2a224feb30124cf220c1160d3d210431fdf4a0070972faf0fac3f2c405209b15911adfcade20155991b86025fc2b0243734424c109bd82f4000a410cdd41464a75da05c4e2e77804194e768c215834a5706bef39a286df67d2d5045be171680d02ed59102efbe61ac23eb5cd82⟩))
  (.fork 2514650733686415 2522845936967665
  (.leaf ⟨2514650733686415, 2519528664188765, 31, 0x3c20ba4e406d0fe081025fe334c204ece8394094915cbf412420e6ca434ddf165f19a25384e4128cff92109074b6b90c46ad06ab030710c27840da4d9ed0e8ff89db428e62af5d1afc061bacb479eb9191f3e7ca62c3ca9e638c08db0ef45c2803d9c1c017d4182540fd4770bf0c76db6a0c30ecc322c0a982651cc18874962a04da26839803edb30ab057ec727d85599cf352⟩)
  (.leaf ⟨2519763912423335, 2522845936967665, 31, 0x2d4067f06025fc2b0244733f774804b60605245ff1e8e6c098cc6974833240aa71005b0611b0017ff2c5805e7408e28005823b0b0674d1bf581b527cf7f0caa6a659c18cc5301308bb23330c0b342db6a00f1372798469d137721f4afa69780f0cf1fac0a3643200c3141b4a2901d162ceec1b505145b0751eeec3012c13b127174d69c2cc2d3cb95d008ab3d9f3837fed0ad5⟩))))
  (.fork 2522855308586415 2566580213349765
  (.fork 2522855308586415 2544016998201235
  (.fork 2522855308586415 2533203313323335
  (.leaf ⟨2522855308586415, 2527689345566485, 31, 0x3a2feefc03c68be9c07203a5346224fb89f9014ecaa03b1c1213faf0195de66b50848e50790120d239de27c46f98e0339a6e5b620bfe6bb5c02e6158d80354e2856073056b19807399d3344321f942d81465f776ec4ec43fcce04750a54082be4557821c41a3847013e3c7cc825bc88551056b4398a900b729ca2c0450964811af40398fc09fe2779c09f92a3a780b981dcba⟩)
  (.leaf ⟨2527944578823585, 2533203313323335, 31, 0x2c02641ee0609bfc5e825d72e9eb08eaa55ca81d190e97d0015c9993c2a7a1124b10c2e5e898b93efc542066fe376011b6dc99a001fc296c30ae9e98d24293ed610c808e6d04ff09251f6e440699ca8ab01428ce6c82d14f7d91177a96616c301fb610a126889608ca353abb280c48abcb8c3573493e005db01ab041cf8970f50432ea8c5c3c107635d1cfe99d890076ace63a⟩))
  (.fork 2533329015656485 2544016998201235
  (.leaf ⟨2533329015656485, 2537919416632515, 31, 0x4094e1f810ad466f8435b82e7de06f52a77a80850bb7470c41ee4bc8299c599430c5bdb653420d6b0d140f6c6ca808b321190d70c8cade030240ad4090139e5f89443cf9d45f904232835580586f9dcc016916b2a401ce3541704a3bddfe463f904a994da9d925f82e02f116907a07b9b64ce9792c1906a22e35f0070dada7f0c75062fc432f7d405e01730bc4341c0469a62⟩)
  (.leaf ⟨2538118305556485, 2544016998201235, 31, 0x4fb1d5b870ee3829d0c3111a52cc0982f2fa74e0eedbc450921921940343211b8c03df92ecc8cc4d709e90575b195480ae78113400cc1c200448fbb7dd6074693d8f84b2465227185be36b680f8a7622a29fc25277480683334005cebbe820142fd60920b5ed382404d97250462707fdfd28400ea605b29949f48e451a75831f0821ec9a1829fbf752c14566f7c5c189fe3cd3⟩)))
  (.fork 2544244020750235 2566580213349765
  (.fork 2544244020750235 2555755979249765
  (.leaf ⟨2544244020750235, 2549860484735415, 31, 0x1d827d31c025bfda2adad0ced0910b68c7892c14631b9a71cbf6335ec46b905c4b13ce0f104c23925cc8c1d8b70b624da8e3f67404cbaf6ef02499720c50e08f89f5435ed318b207625cabac084f8b7f508396aab440285a8a5908c8ee70a452461a46702f9bce7dc55c26ab1d0172c9b36c6aaab6d2c19c314baf41f0168fa70dd7dd03f8830851e58031299052415a26b1ca⟩)
  (.leaf ⟨2550280664276415, 2555755979249765, 31, 0x11f0941c0520d876b80c2427d660b9629ee0c4969d8ede11d1d0a560270d4d84e16a12b565835cc06b240264af16242b4bf3c7f1944e20b30496c349e201f579308c37b924af410680054c42619d0ad30a62307c841dd11736505be548f2406c38783628cc3f7a1832d3b169a05698cda5c1b8466b3032855d1558035e80da22dc795c06c703f4d85d1d95c6da7cfd726863a⟩))
  (.fork 2555808153032335 2566580213349765
  (.leaf ⟨2555808153032335, 2562360956532515, 31, 0xf1a2fa704234c066dc0b021e92d00a60ee6ac417fbea2108fdbfe930924ea194002b7f6915c76e2ffdd0037b39767c8cb4b377a005f97a8c4408b59a1e236bd02cb02298bf2e004b1f93b4c1c728ce0b085d94c84d49704b09d074693d8f84c2c285d7049ac377e40e533988d2c040d3d1c6097b24da0a3200aa35020ed432b2cc26c598c0947d3f3304500009482fe2e0911⟩)
  (.leaf ⟨2562409675766665, 2566580213349765, 31, 0x2485b0dbb10118efa5029fcc5a4601763aab1825d72e9eb0d506f24a0342864e400b374ab6d01f12c833d03346351141d0fa2bb701f2ad5428165b54cb50b18621f6043e992efa0da0ce932005cb1eacd35eae803ec145d2cc1019cddd7a842b5cc63d10525c2f68c317706e630931a128e46650b33e40c2ea2d7d405e58192d1bd23d34f003373cd93110d9c40bc7018e33e5⟩)))))
  (.fork 2566626909357485 2644442140798765
  (.fork 2566626909357485 2603375544333515
  (.fork 2566626909357485 2585695930542515
  (.fork 2566626909357485 2575079656766665
  (.leaf ⟨2566626909357485, 2570850715698765, 31, 0x2365b8582023fe73d1c466c7a18415bee63e1431fdc072513aefc5580050a339b2053b4b7f400b117c3b907bc2ca11490999c21e3424bab154058784c0801784b1e0400c188ff40947d6a8d828ae6634c329d9f65dc017ff2c58032339ce5c090eecd9c0383318ae00147c6d040452992f405995459b6173c6c3ee829890fe3c1112ee4e744a09cf7b406800cbfdc51416b345⟩)
  (.leaf ⟨2571300654433515, 2575079656766665, 31, 0x48d70d6ea09b3f5725052390b1ec040e67e8c001c6c7c2d02d6bbb23805541715216dec7b770178898c61034d20acc48c08ec0ba08e00dd9a8065e590f1034590ccd41424c0d950e7d715ee0327ec72211b4f9aacc5462345f37049203d5d807db633390d75fe8f9c364709f040bcab8b7c80ce59356b0432ea8c5c1ab2633090366d6db500c16df1d905cf3455f80549652ec⟩))
  (.fork 2575223517313585 2585695930542515
  (.leaf ⟨2575223517313585, 2580795572854585, 31, 0x5a0ce324f198c846dc042302df722cc6ec529403a4756fd08880132b42e7897a492c0bb4cf3826b3281390af08406ac5a93fd55f12f32ac9bc7c389f4a901a6ec6e04529677f5b1288abfaf04e8bef27a0182525108291fe479e03ddf90d5433eb649480823f0b1b40734a365a00b8a7faf43b40adb123d82a77ff0a42d29866015b2293c02c2f127770e99d21d981c2bc736e⟩)
  (.leaf ⟨2580807917145415, 2585695930542515, 31, 0x238c76692324b3be48c8dfd9836209d35f3c50093620fbe037bf98a0c2206b7421129b6cda9c1a7e6ee1b0d2f467a946f10086f6078cd8f2144251e79ba026cf38b583fcf7dd7f030cd176d802b27880a025dc9c91cdee40ae8303fbf3860409d1106fa05a0def808d2f4cf3b5039444358045405ddb50b9ed6fc483589a5050054deea898521ff46b60a067860bc4d7818b82⟩)))
  (.fork 2585809445566485 2603375544333515
  (.fork 2585809445566485 2594275544333515
  (.leaf ⟨2585809445566485, 2589835809635415, 31, 0x529b7e870295c987c41cd86d6ea17ccf5164c60e8adeac06ae3320b823f9afc4f06132344d4027a89ad30963fa6ccc031a050b008a57720583cad43b7e066dce46f456bb37afa11c84cffb404266136c115212d728698c8cbe03d5e209dec0d6b2fe09075015cab42329e9bf0050ec613ac2c073898e059a0b5cec2228cba492413e3d80c405a635550116f84708125da11de⟩)
  (.leaf ⟨2589875628288765, 2594275544333515, 31, 0x3c949ef57149f5ee8301e036c66a120730104c34412736c038ce13f9c179fbcccd09267e45a825cda24890bcfa7fa201533385a4122726cbfc493be05ea058c1c2bb0a36f5e6421503cea01c25b82e2f100a94cc73017d2253182213bc5e0086c8384ab0778fcac0490c29612401bf9d19443fb9f39bb02c13c486417680397b0261603cd41cc4f283f1078d9b9ac1a309831a⟩))
  (.fork 2594375544333515 2603375544333515
  (.leaf ⟨2594375544333515, 2598809733686415, 31, 0x3444d12a205245d4cc803632399a0bdbc45b942999bf81b102cd585200e7d839ef01c4b457101082eaa7314bf636dc40f9890ec8039f9b98683888505563295e02cf87d7dd81212870e74dd003f9e9ee708d6415cbc326be1fe41e1c7596302bc9558760170a160d4bbbe8b34c11762cc6c40c892b7b50981c4b3e011e7b3cab10eed3e73412672e61b007e456ef032b755278⟩)
  (.leaf ⟨2598960884343515, 2603375544333515, 31, 0x4cc16a6ae167443e8640eb32cafd050d8690541648d8fff01ef9c1d8c2c25016c714338347ac0b525b22f0bedaa2578618b39bd01d27aa968433a60ce230239ef36086dbf8d00102dac85c8c1f520400d09ebade450308632b680ea6d8f0100c4432c621465d24ee0332cf871c03dfd2dc4074238c9b60859b7ccc4194516e2303b5c53a8818c58a73e14b3b259fcc550528a8⟩))))
  (.fork 2603518355160235 2644442140798765
  (.fork 2603518355160235 2624017980642515
  (.fork 2603518355160235 2613827995276415
  (.leaf ⟨2603518355160235, 2608460066698765, 31, 0x16f9893a70bf4a83b9c13fbd031815f90a6218bcf84ca5d151a451b643a3fe276d25f5d874542b915bbad00ba9ff0a02ea993e830ad2b268300260b3eea09c94479e4087ffc6400472dd52903d0e73b9d08a8930a504156dc462087f3ba9502d3bc6399279e3c4c70a10328317000acf959066d163d59032b46c7c0078cc4711342de6f008498fc9f6c013f1af50c04515ee0c⟩)
  (.leaf ⟨2608479460635415, 2613827995276415, 31, 0x26915a5e10a07dcc6146e0e4152e0313cdaa6c106c7c71914e65ca9c04c3865df70a6870329001a9786970dcd109304313718ad41464a75da0d96daea7d0a28033c6820e715701049ee2a8900bbef986b035b41239c03c16759506be400134f45b16669044c87bf541a1e72b561772eeb3eca09934b160883a42a0843c7d68840714834d984cbfbb2790f6b05a60cd1ea98140⟩))
  (.fork 2613909161957665 2624017980642515
  (.leaf ⟨2613909161957665, 2618918325698765, 31, 0x8585cfd570bfc35dff41fefe9c5f048b2501cc298b658ef13112543dc0e51270d80712be8fb40a1b670e42485139ef41401c26f40244af55a08b6cf6d38191087054d2398b5dc305e221713c1bf714c741d54ab40404c00c390c02c2751eb81262ae46207fc5222f053c255bcf1b23ed17a02ad6d58710fa79a0b807020a4ac002b07f7f880a891bbf8028ca9b35809ed5211f⟩)
  (.leaf ⟨2618935482686415, 2624017980642515, 31, 0x37e09e7d3000aadac983af349e750dbd7e66500e581a28204cdc8943022fe70a1b0489a31c0002dca728b1c08292b0025d72e9eb14783c62ac4b076ba3603c128f96c8838113760edefbe790459c020031e65adc69c4043f883a009990be806ba18d2432847d9d9800e6c80a7d041db9eb480f99634f723f7b1365c9f46472261a9b4de41812b6ab4f50a71a014b4491854351⟩)))
  (.fork 2624050061957665 2644442140798765
  (.fork 2624050061957665 2632949508201235
  (.leaf ⟨2624050061957665, 2628766255967665, 31, 0x1f12c833d4b1a5f3b582671468bf01ce984eb4180640ef70d811f65046f582974437fba1b2f00d88e78de0aca1d0dc40125cec7f0dea52bf80bba3d7c0321796c1ebc06833fd110dea81c7141c25566e40976e848400d05380ea065bb3003428bcbb9d80dea5a576007364ae8d008c5d5c5c12aedb8bc0014f474640a193120e108bc55ca844671bb830468e04ab84da23d2be⟩)
  (.leaf ⟨2628767664188765, 2632949508201235, 31, 0x18b8aee60b64b78f142a4c930fa051e626f60050f052d505b9bc5050826e837af1587cb9334118914a2703027fd9e05e3cfe82c26f2ab66701c5bea0fc18d8a134cc0da296854008d84fc7811a161b3117751e66c82583eca300a4ed3c3ec1f90a763e072adad9d82d7b4e09013853c974853fc31ee6280fe604cc5ad588aae03ce1aba40075a26d7502c36bca98258eb39df⟩))
  (.fork 2633060709635415 2644442140798765
  (.leaf ⟨2633060709635415, 2638604213323335, 31, 0xc1f29b8201990df1340861c88310a8b8305fc5750acb1b19b02e22e050e2a92d308e39b18402b58a3ed70b742b50a040792a54117199df2006c7d203d12286f45a5052959259901860b10081abc3dfa7149648024c0b3e0c08a0fe5f74b0439a088cca3726cf56748cd13e91107a07b9b6429902b60411831848f4066437c4d1a6fc02470970ab9e280ac25d3a8038ea330db⟩)
  (.leaf ⟨2638628729823585, 2644442140798765, 31, 0x4ccfb11c7420b20c5a40df0c7cc71646bbe70015bdabcac1313f995204397713f6118729d1f019120ed2a15abc4da38b91156a4f21c2aa0f6c5a53e6fe8226daac0dc162c86ec2077cb640c4abde9ea1b051a1cc3a418b84cad10530c056fc61e726d6f0429cb03c40e225203c02381830a022ae08c6107acd206500b2d4d4823e7e2713a40ac6239e702e97228e03192dd746⟩))))))
  (.fork 2644608049364585 2800136087576665
  (.fork 2644608049364585 2723559228249765
  (.fork 2644608049364585 2686754912423335
  (.fork 2644608049364585 2666169204323335
  (.fork 2644608049364585 2655808153032335
  (.leaf ⟨2644608049364585, 2649832214556485, 31, 0x90d2e83310ae981b380e1514e2209b3488dfc0db415641357951d34c39ad26b670a2ee37cbc02cb7b7670c24bd3db49650658d36c6d29ef3c299aa69b10a6e7f63241f51ce5fc0ae1428574186bfb0c814dda90e7416327dee309032e172c06a37133203a25dab18647480ee60716bcee94224a4e6382be8126c20247c0832a04eb83a7b01f0168fa709bf86eb182dba00228⟩)
  (.leaf ⟨2650330574349765, 2655808153032335, 31, 0x2119f9d5f01d20444783b2cddc0700d5daa16007dafdaa70a52a40ef049f484a3d094aaddfc414223479b15bdc9d81c27405b3b7141e671e70a4fe01e160d1daf0d1c50a1f5a890ac3a00ff822cabec3c2cbf14ecac29a247af115d40f2550b500d183e061e164c806eaf60bda1545f3eba00c5c0ad8d0a9b4aba78afcd332d105c79201c409bc578d02a5fc5f7e02080e549a⟩))
  (.fork 2655830494723585 2666169204323335
  (.leaf ⟨2655830494723585, 2660460429042335, 31, 0x3868c58a70c7f701c942d90b135610f2cdcfd006fad46a901d27c37280f55901e30f1c7fb4783233e74e3142c313bc43f2b1c4141a3411a44c83a5c658f2fb83ba550258adbbbe04ad67ed080f0543265219f5c493c2bb23adb20dcc24bd446ada1cab718bded422c437cba1661147ed29040773c5cb008a1cac5d4072e7b3fe0e7162fcb017fe80b04006c78a9f80ddfd1c6a⟩)
  (.leaf ⟨2660598290364585, 2666169204323335, 31, 0xa5056e690ef4a2bffc2e2a37c2d048cc9dd680ebb31aad0c91ba9bb4c785f87b00e7a6cb670ea1a7634d22e8e85098111222a9c081c39dc9825d8609c006d80745d4a1fa398ab0c5c0bdb800c5230314198330f428113aad1a604fb8497c084c7e683800740e6e149fa0564b50040daba2c5f025b1f602c087a4b42661ecf72014affbc903c810df820d3331c020d0d9e1465⟩)))
  (.fork 2666180664276415 2686754912423335
  (.fork 2666180664276415 2675693303132335
  (.leaf ⟨2666180664276415, 2671300654433515, 31, 0x18f610c7f03e6571c689a56b0b0a0a69475344122bc7cdf1472f0a6f820e82320426c5a79c0c1dd732ca43be57026980d6f4cf530481134c98637021cba0b74c35a801f5ef58341143b6077c6a6255f060362df0f4c1a61e2afb157ee7b01838aea0ac338d63807e009e03e0140332fbfb1431c79145814505acd144c41c96b300f711e52c0dddeb1550de0294ec010c09dfc8⟩)
  (.leaf ⟨2671345084367485, 2675693303132335, 31, 0x2c4022328181d09d5306db14526c06755763d032112debd00ef7687440a36cfab30566a982b828a68ce78097e0fe48c4aef9eaef084ea183344f7918ae2045a3f314007cf3da3c12052d1b783d506e220037a9f3ff86c5335fe004cf462ed0015854def0cc9dc63242d38b21bc1e175cc20415bcd61bd268a62d9181b772f1fb065f21fb800c52d4a7f035bd4dca4daeeabe72⟩))
  (.fork 2676018664188765 2686754912423335
  (.leaf ⟨2676018664188765, 2681041254276415, 31, 0x181069aaf2d8688d8905e8f0b642074916c0e4141730f4a17d47734ac33fb34333071fa9e9001ac01957704ae0a6558161ebcf23011141278864fb48241002aa67d181b5de3b5e059a4335d828730699b0873963ad8275aa2268338ac256601bb1b5d203c237550dc27b7f444d010cecef402ee687491216f41a2cc3765020db073fdcceec74050b28a0b5ce1985c3f92fd55a⟩)
  (.leaf ⟨2681050066698765, 2686754912423335, 31, 0x23b6914e0a35efc790152f28b47079f4788280f1d11ca70bd45113f46d2ac26b32009f69160224969f8a060d6f0bed0cc785c26057cdb0794166c499f1285bf33ab01088be6074a212ab32c811607531222e4b571c449d60aca00992ddb084300c29c000dfb22ca095ae522ad04e9df2c24285d614bd1385b41bb80da475abf10961cf530109170eee0e16addd44249097ee1⟩))))
  (.fork 2686768666766665 2723559228249765
  (.fork 2686768666766665 2703348510711235
  (.fork 2686768666766665 2695301554433515
  (.leaf ⟨2686768666766665, 2691876657666665, 31, 0x285d614bd1385b41bb871246006919eb879fb0048813f5e082e2a92886db414b0508ac0a8dc4021e6cfe112281defcc20ed848b00d17f484d01273701290318b17aa4cbe90386006f08eb3745bd275cf008f93901c800c3da8bd0d689588f05dc40880513ca7b94602810717d4292da3854407bcead2b037e2818504765868c921aa97dd000c0770fe8117ebe5e245dcc3f6bd⟩)
  (.leaf ⟨2691901950635415, 2695301554433515, 31, 0x3f4de632011dd07b8859089c9c103cdbbfd004c90a768c0206895c805ef04fd5b0d2c1ab8d0053e2447121ba0327c422a729aa50f30d9c2bc00e597c5f0716dfb5480397f18d70e720bc7e8088233d1427de5f44bc05089306b0fa11ad294251bfd20b08e6d4e9f4011324c4805d6858a6c4fdfa9fe50c51eb5a7c3721f92bc00ec2a180019ae53cd303dcca6f0421819cd88⟩))
  (.fork 2695500575766665 2703348510711235
  (.leaf ⟨2695500575766665, 2699967901798765, 31, 0x7603820db0a2b31eb3c13240ed231125d72d38a67d38b7016d83744b050661a8e016cdacebc47a2bdaa7010e97afa200360d2ce80fa1ec57043e75c9e3b0043fad51c548f72419093b63f96059a6478e902b503d54c22ebfa024156c6edbac12691b3f201a1d3e7240f0c507d10be88b07cc11e76397f069a1a67b85eabe62170c7ea0799c041de6f9b09fbc0038005d7bd7fe⟩)
  (.leaf ⟨2699976657666665, 2703348510711235, 31, 0x114a8553a0b24c46f384436794a605a003b21803ec3a5df0633ec9790019e588a809a0a15fa05e0e3e89a07b9340060428bb41de2367b3273459d57bcdf0a686294a029df6796319d2d9cd14067e5eb910d2a5f23701e7e1d58903233082d82c828542402892fa08803ab90b6a0adfa3d90c1b983bbf800780fbc48220bc3616052c089360051151e9903dfd2dc4074238c9b6⟩)))
  (.fork 2703349521176415 2723559228249765
  (.fork 2703349521176415 2713028904723585
  (.leaf ⟨2703349521176415, 2708216377867665, 31, 0x161bcd4e3049431add013d401e6d1470236aa01965cee593cf974c6e0302b22d6d012b570e707ffd06b9e000829e7a0025101d6c1affd4a80c86196bb0b0e3d22f65025aeb815b09edd79be00b41d85c1086558a4ec1ff01e6b71c334443c40dbbc1b740426bdd248fbafeec9802187fda6804c7cd4cd199efc4058265143a18192b90b32c0cfee0f1b0f93a26960287688f83⟩)
  (.leaf ⟨2708397917145415, 2713028904723585, 31, 0x3ac9e1b4d01322ed660768f82ef502a7b8fc1cf2bd74b161e7373e6ac089d87fe3087c658b1c0dd7229cf189b71222c219f7ae4f037114c1940ea31390f00e3ca58080041332181350c8ac24508fdda562cd5890dc42f75d0ed115f17f6e9c2a0f3612b01feaba61c11bdf1dd2138beed178377ec0b4707603090ac639d696a5062ec098c41d23ac1cd1392445d180c14a74b1⟩))
  (.fork 2713052330057665 2723559228249765
  (.leaf ⟨2713052330057665, 2719154028042335, 31, 0x851c7c5744cfcbb74c23bd4578e210d179c841c4afa3ed24422708ec886f5396f03b7cffeb41ec9e688d0df90d790ccb2eb90b001212cc778c10c6f85d1d47c62d403046dd02b0aa80abb142710ba98207658ac3e0c57386052060b62fcd00e85366aa0033cca2501586fed6e002f84dfa89a63183a5009f16bd2863cdeed760b714900883882ba72e039a63bd8464362457f⟩)
  (.leaf ⟨2719239362045415, 2723559228249765, 31, 0x4b3ddb94f05f97e684c59e95a8700a246871e03769ba8e406167d1a30236ca3a060353f422a8c165ceaac0dace06bd837025af0d0828853a742369ab27204120bca847397ce87508720a27ec1fcdf998d220f064b302501e8816044c8afd882766554b40557f393bc26191c1da00d7b6a47c24403ebb1079a6f5a38273211c570114a0720c45f4ff45009ab54fa24ab0ae0c7b⟩)))))
  (.fork 2723784608201235 2800136087576665
  (.fork 2723784608201235 2762340333233335
  (.fork 2723784608201235 2742119733686415
  (.fork 2723784608201235 2733573823349765
  (.leaf ⟨2723784608201235, 2727654915632515, 31, 0x3f040c4c0861c4680003b9aca000985b6c33049414e6780cfc9f78ac0860f9b4f0414a79f302c60ff6bd0a1a57b81c3e7e126b2089223141c178e9e3c70cfafaf6f0284d4bbb90c41880d54b57ac70580f3efd0e041c3f1bcaa209d302d28016b263bc0fe732a7ac20c95a5c5035a6edb781919e36a918ebdb87a403f71ed980c24c957684d65cd842030bfcb8dc56f0215e0⟩)
  (.leaf ⟨2727804845811235, 2733573823349765, 31, 0x63832aa1200361d490404993e49b03e67645145349df4812ce85ddb1808e6ef33c16110e99485306422b70d935c19f85cd2abc5518bf33a1f832163e2a4005bbddd8806610b09206d0e21e082289ea0dc010319fecc4a6ec94f81a31c3495411d8dfd0d007e93394843d0f117869ed481de02875fea591614b1eadc0a354bbab1ce896328cf3b9a0a02045ad061e4093fb0fcf⟩))
  (.fork 2733734465666485 2742119733686415
  (.leaf ⟨2733734465666485, 2738604213323335, 31, 0x244c82602057bb4d868121d6b91e0181c967e006f505d81343e96067829b7ff9d4196a65df5015221069e17c7fdcb001a6b0259e09502f90006c7d203d103ef7f45fc128a8f3881219285be02b4998f7a05de0acfbc25f45d32303d9903690d409af0e2217a5d14907433e9fe6001d35d2441616ac10300577fd7180af25d6e3350191d08029647b4fe1162e438e42540be400⟩)
  (.leaf ⟨2738644086145415, 2742119733686415, 31, 0x7dedef34212bd8ab0a41439e89d71a37f59e9c15539fcb404694458a015a99ecff08c391163c2b69227bf0438447dc80ebb2e11905936bf08802bf6e0cc01396ecd0c060d23284018f75fe080c27c539f04d0fb63f0124ab8c7c05dc8a9e5409e2c6a7f05adf567c4108fb2ef9036154c96c17bb6b1a51208a1f6c8ab5fa76a921da28c764a1d75275005b472878820ae5dc65⟩)))
  (.fork 2742128161957665 2762340333233335
  (.fork 2742128161957665 2752295786676665
  (.leaf ⟨2742128161957665, 2746793739586415, 31, 0x176538d280484cca79405cb44bad0661a2693c8edd62fe510b25f2a2cb464e9f7700f8703d1006f1014140b62fdca9c309c7da6f091ff5c92474865380417bc2b7e9401430c70827da3074683b640026605b5ada498319bb99540c462c160c32d270fa609a2df10f85f0e97f1701b744722c132e1893117de218c2c5982bbccc0c0c5a49582da7277bb09423774ec3658c5d8c⟩)
  (.leaf ⟨2747149589249765, 2752295786676665, 31, 0x9f4aaf5c0e01c321e87d87f06bd000d332dec04e079ad31f362096b434423fbb41825865048153d93583125968069c2497b443904152c9f3443100220a109af08c2018586f8a107121d488871ca7ee1912f1e3bc040e1514e2209b3488dfc035ea6b90082c9dda6c2328e81890500e598688873ca4640e65472124c9c5f236404aa3ca6648a0091c502a0dc2f2c03ac44a156⟩))
  (.fork 2752657085343515 2762340333233335
  (.leaf ⟨2752657085343515, 2757422919357485, 31, 0x143535db0dfd20745447807b8280516ef33142fc80e1190a0e22fcfc49092f18722271bae9c0a2c509de02893fcfd83ae38e73d0e03e80a3828f300d2e1ba5edff440c7331e640b1dbd39ac200472b612a8d868c086e6ffab5804cc9c7da413bbd49b21132ac7f7c0c6149d8212a0d1f1e0154d7162d1c69a7097420c16e2ba0ddc23f7f00bdbc87cd10d656171caf5277d62⟩)
  (.leaf ⟨2757649795676665, 2762340333233335, 31, 0x879c2c2a0193937c1001d039b855323a3a41409847720b25fe9c3c883fdc02c1f2d8e2908fc0598a1276003d5c1cf448cc0d6ed14ffe2773c0e44c54730a833db8680898a20f804c0ce6f70061ebc41307dd7c51e814eea4f6c01ef136d3473ade37b50732759c5047bef5c4a05a21edad40d0b707400753729838069b142f40f8014c89801609ec083def13f0c44e4a80451⟩))))
  (.fork 2762458840260235 2800136087576665
  (.fork 2762458840260235 2781876657666665
  (.fork 2762458840260235 2772745774301235
  (.leaf ⟨2762458840260235, 2766838935650235, 31, 0x244839d5418a93ed00c7ce1b04a406db27d1000643fac1203b8a762084b9cb2ab203aecc6ab4da7d16fe8047b04569413b4159ec0afb95dc34043d5d76e1fda2be07079cf21a2f09693048ec1057714660affdd34c016f341f140605c8ac9009998d5d108fcba14c458864767e1f64386618395dc24a70629ac3760032dbb5e902a7dfa7d82bf6e42580f4bd4677849da1fda8⟩)
  (.leaf ⟨2767431213349765, 2772745774301235, 31, 0xd79763bf602241131d129a48b0f517e3c7cd4c947ffbabd03dda6d4800bbe780180099ded070034cedec0088cc1fb1c6763699f21d19d7d0380a184a32204aa53b41c053dfb4cf017bfa2b383d3de9af803e23a87ec2f482d3080283f8f09088ea7600017a2d4a8dc6ea49947924b8d9b70c15bc1444a0c6b1b62f871cf5428304113a26e424e0f1f9501e65a101c120e28229⟩))
  (.fork 2772827995276415 2781876657666665
  (.leaf ⟨2772827995276415, 2777069656766665, 31, 0x4acf5abd30954527bb4241941e03077661a6d4025b2d3a600ea7e09381be73893424bf29ce88c512d895f292ac8549439e22e491080e562a581c3176a0d1a5cf7bc6406265506d0521584c241441d8af40b73848f906581c6e2903ed48fddc508bea1dd0c115fefa007a780b1e0223d84c2c0f16b6fc21143a7ad40186ab8b26030d3e0a4814b5c52c813bc2d687c3c42bae01⟩)
  (.leaf ⟨2777091921057665, 2781876657666665, 31, 0x9b57312207a9fb8e6c169b9072f0ddecffefc667a1f2671c9617d7b815385746b05faa348dc5b48dc8c015ac9d35481690c5e7807c4b20cf43122af2e30399ca304c0284c77a013998d105538cc15bb6104dff30ec0761881bf07a1003830091b186c40dabfd990c07a4b7e5223bbc3f1201affb4f1a055a4e63a847da208902e4a5c05d02ee68749101a39d243824ccd5dcc⟩)))
  (.fork 2781929416632515 2800136087576665
  (.fork 2781929416632515 2790550296954585
  (.leaf ⟨2781929416632515, 2785885639364585, 31, 0x2b936051011c5e0bb501cc7a380c0d479bd8c806d347caf003e56cd20036844b9515690d7d4c24d8471470b47d087c0169119f12013703e12c11175c99a2df705a27400063838f1134fd1c78190797a610144055c2c2996919f704543983382190ed8d71d0c3a95e07daddd00b02369a8b2cfc5c65ce40b1debb3241941c7b1e040510940c4278c40b004133425c406f96faf9⟩)
  (.leaf ⟨2785947669942335, 2790550296954585, 31, 0xb6dc4b706049cdc04a40c62c5ea9309f78cee00d5462564049aa6f1dc703bc6e7c053a7bfa401f1943ab601536e6a0c4fb1e8f25080454ba810366addb7062290021807bcead2b006f2d0a70259068361107bdde51024f74633b1677074e242bc2933b70490d3e55c07f516a7b17730fdaf45429abc1903ed5eab1c070d64d520203eb3d54916a919b9074277e5601067b25e9⟩))
  (.fork 2790616259739765 2800136087576665
  (.leaf ⟨2790616259739765, 2795240644839765, 31, 0xe50f220d005ab7a425eb266fb049444eae446ff66652074728d5981b1b38ea9018571347c4c58b262012c19b9d705d0f2f0d7035f390d7015cfe0e7a117dc4cbccf3a8e3a4805b8a1572413252a34d13ef2a7a6c011324c4804153123902e3ed54964362861b6051b9c913b23a48513400d951aa550d2a4f00040c8a2788d042c10d434100866f951025181be4206d1ad39⟩)
  (.leaf ⟨2795301554433515, 2800136087576665, 31, 0x1558a46630fe5547ef408bcead3e1afe5a11bc6393d61b1328414ad0861a31f4bc12d7b0fd9c1bda826cc2640851b4402091bfa212b80f20a8276adf552033441eb2807fc2a33f067822837424953fd5e0076851e9078b2d90140806f69844398a6d2d8152cd02f6432e9b58d3038f7a6ea0129fc294915ca122e3866697443a0132d7a1302d2f2361b0c792921e44a2427443⟩)))))))
  (.fork 2800185997576665 3120993686650235
  (.fork 2800185997576665 2960951925264585
  (.fork 2800185997576665 2880909974343515
  (.fork 2800185997576665 2838755308586415
  (.fork 2800185997576665 2819390933735415
  (.fork 2800185997576665 2810031020711235
  (.leaf ⟨2800185997576665, 2805019453433515, 31, 0xa2dc2310df874f5d8609813c680551e4499c58b7a75fc0ef6cd45f84acb030bb074f58f100adc578f2103e26404a00409dccaf0fffa7482402fe44cb8004c3f5308159152924052215ecac3b0523b2803f0af5298e601482781c03b64fd81d8ff35d701733ec94cc9b7e0b8611473e4358067e5eb910ae229f46032df3edf400531d503c8349de8fd0daef96bb83ab7f4507⟩)
  (.leaf ⟨2805156350260235, 2810031020711235, 31, 0x92afe88452de4397ddc04c5831e520478aeb400a72c3c6d03920fa710a6af63e080aa3af63f88ad11bb4903aaa0c564259a91c7c004915ece8c271747b900a13ee22434d87f1090c2af5bf580365e1d4708e78cdfa896be167ee154ca7b8fc1ea52415d04ec0d2b6805cf7c36a06550b03701862579e307ad4a0f907317eba9103c8bffae009cffaa7a015353775c46445de8f⟩))
  (.fork 2810035506632515 2819390933735415
  (.leaf ⟨2810035506632515, 2814050695676665, 31, 0x17a7b944f0110a24fc064d2564a01642343c0003e4f9b3b151bc7fb200c16ce0570a6dcce0d06c3703a630220b8f3ec11f726e77110bc83a906541a6ebf08805af3c424502eb7d000ff28a9411e03530b0297ed2bfc1a5e7986c06baba675479cdcf9ab26b50154102f63cdeb4049cdc04a47fe80430e0a60c4ce0c3fae30f8f001de6d6a0399e90d4c078913f32c0fd5602f1⟩)
  (.leaf ⟨2814194997576665, 2819390933735415, 31, 0x58411665c1bc30b882c8010460e5001d498eb851fc5a578417fc84ce83c5f2b3ea004ebacef8493ad7e50093878fdd414e0dc3600204901ffc7959378e803e715217008b5c72621049392f0c2b75561d512951e5b283b09b1d6e0e2d8d5690a956d183c017db5e5406acafb0d807658ac3e01620f533a0e1b278a34195537c8d1d6f91b4c80e85366aa05c51137b02fe7af8f9⟩)))
  (.fork 2819553845811235 2838755308586415
  (.fork 2819553845811235 2827656030542515
  (.leaf ⟨2819553845811235, 2824201484735415, 31, 0x1b55e8740d9dbfbe7c0aef01a14028436edfc45a6445702e6b1c63b41228885e20c886b687c95fbca0514092ffe9dc3f2f7b9bc0648bcd5247b367ae1e23ad2c63703f7ac3783018cec95543b4cefa97027c40743424c22775e018c3feb2449d7cdb560baac5c7dc1b26fb7890062a489c40c277ee0904b3449b70065a9b1bc0be658130421afa026114859cad30245036efe⟩)
  (.leaf ⟨2824218901798765, 2827656030542515, 31, 0x6a537b800fc103130218711a00124768748804e9235e403b293bddc2e2bd9743110f25003875f3767910c06fc46a00febe37c601e8508a3855cbf876d019badedec24b8458da0c1a1f25901d38880ae061f040b4412da1be5f02526b10dc6f48019cc11be3cf9c41b1374e0604b9583b547805baf5e0b8cc5728c1f5af4316015d997c8461ce0e4860e409e14e0006e1fbdf⟩))
  (.fork 2827934892686415 2838755308586415
  (.leaf ⟨2827934892686415, 2833260204556485, 31, 0x32dec7f9c0ac88b74340d53b94fc0c5e349244179703ef62ca8e843c4238881386044aa2891c5968b37330c915bedc05908d0f0003173d39b8620a8568d0f2893ff6c2e0a600300a07f869949532960a6183892ecc811086be63180ca28278056bca784017e1fdc8c84185b7b5235b0f6cd070263676f0add7ceb5000bccd9fd1996ff53ac048d9cc2805e30f612c9b2794e40⟩)
  (.leaf ⟨2833361676145415, 2838755308586415, 31, 0x1234defce0073aa661076a5ef9040a94160e884299808cd140533dd641af0b5b570eaf2652c40f2507498115ffda17c3d506e220145726f3709dfb825b30582ba1c956977f4e7a06bed74530560e6ea210197abeb8c1ae0de4c00d4184b91c57f071855033a9498700f916f06601e72542b4a95bf3d6f003cbfee949d5b27a3f1177938c8404ac242240ffc075b0825a6292a4⟩))))
  (.fork 2839109886867665 2880909974343515
  (.fork 2839109886867665 2860943576698765
  (.fork 2839109886867665 2850213591642515
  (.leaf ⟨2839109886867665, 2843340333233335, 31, 0x2ae7e07d0347a7bf6c452e8c5dc07335acdc02fe647f611216850b9c5095ccc8c01730bc4346bcab8fcd05694593e001b66d64520446de2dc218f88c8d109e6777c46406c33290554e7f2d011a511628056a67b3fc0640d921f17dd6e5b8c64515402512271e6bf810d2fa7f2180cee9ab40257a150526fec0777003d911aad016420f0b84ab3d475a0f2d33a9fc2bd142676⟩)
  (.leaf ⟨2843818695443515, 2850213591642515, 31, 0x142edc27f0206663e8c09b081c4001756b7e5c066347e944087a2946835a9df90427016543352419d61170f2ee1ec6055e9f540d0d2a24cb80112b3e2a30e05abf0786976b047a0022533eec157dde5730e836908ad050b82dd703a0e1aff045096a4691c4b1f76bc0a640640c1a5c612ea539958794d05b6caa3880aee4a9b308fa77e0a41959caa090ed900099848727027a⟩))
  (.fork 2850278943467485 2860943576698765
  (.leaf ⟨2850278943467485, 2854935809635415, 31, 0x2e9d466ec00243278cc006748cdd04a4e4c020096957347109cd3d0e08e4c4ccd301834aa06021617055f03c53d70c04ea124eae02034260d065c98405836971ae5f0937881a7006b3b5d40c2ef30416a0426129acc3a6a59d39109fc6438c282e4f70d069af965a803b2ee2480494f0d80ce230e0e500da2bf0ae00066c1e8817bcbe9ed046e08f3b909f93e6f5c32efac4e4⟩)
  (.leaf ⟨2855026050635415, 2860943576698765, 31, 0xf81c54ff1e01b6606c6a7554f4e12bd13c68860653d65b031692b67018a67dc850e3447eda40be01a22305188cb5e40ba0c932b2e404304985db1c301403da50a254adbc9aff72660be0dbc137f3a1fd122c23efe02ef41ee102324d0263014e35781225db20bf886ab67c40b074d41c70c08d5e049a1112a93a306b71c036e17ca5611281962f78870986742b4c64e032709⟩)))
  (.fork 2861085975343515 2880909974343515
  (.fork 2861085975343515 2871001715698765
  (.leaf ⟨2861085975343515, 2866741541542515, 31, 0x3a4efc67c150b470564819dca9a605afc24d7036bfb3a860c5a280f60237ff92d703cdc7d260218711a0007728ff4a402d1e0ed020737f67dd26fd96f0f001b5686b45f97216f7066541df50ba8509163020a8e90643c505a9220df58fcebc53ee2e7d50160ba768857212580a0beedd04b826c38206b02f97f71b8dafe8919b080bc6cee83f08578361b53cd51cc2349f008e⟩)
  (.leaf ⟨2866767011176415, 2871001715698765, 31, 0x7424eabd803dda6d4800e25f34340444c114dc00e29bd5312b93364f88d989232806c6a0d10439562cf500861c468005dfac2c0e01bd00ca0857f4b7c9003cf36aa7c1b0d4103c12b349f4100469662230481ed47900a060ec231447f70354aa16747aa09224cbe580d233a928176dcf2ebc1418176d411f4afc9f054f12165d02e888f1cc2d181fa7809af90b0804a0045991⟩))
  (.fork 2871088569942335 2880909974343515
  (.leaf ⟨2871088569942335, 2875964572854585, 31, 0x7dccdd8e8089e7e400c218711a000fe65831503e32044b9016126b0e43b828cb4605e0df44bc12e75e264043612e76c1f6bb2c9b07e06e87c019fd3c97b16776acae456929b6590473485d9402c1f5aff033ccb91e0508bea1dd13e4c6274cae56c737b3331c1915c73d9d6d4e066f90ce3c0b4fa607e1682c4050c61188a2b1068d7d319822e56133710006425c0454dfdae2⟩)
  (.leaf ⟨2876010453433515, 2880909974343515, 31, 0x554d527f2025462663410f57a0c8055501205c7701fe6f00c48abcb8cc558e96db011867fb7447a03e96c075b4e08545e13c8c0318757b08941b6cc4e50005f0701f07a94e73331a9ab3937c1bfb615691051fe304419de51969021ea250800515ecb1810006425c02af75bf6e129b1cd3443ee26433b1c08292b0063df266e00bc05659e0718649fe8018cc761280fdaf45b9⟩)))))
  (.fork 2880919695443515 2960951925264585
  (.fork 2880919695443515 2920144303323335
  (.fork 2880919695443515 2898415480957665
  (.fork 2880919695443515 2890489113132335
  (.leaf ⟨2880919695443515, 2885178786650235, 31, 0x333c97e0403ecc22ae40647291c912673be9d42861562e618555287b87cbf5251f0641e5e98400e6bae5705e3e0022c11b1714740573f839e82436ee57c08700935dc93b8d37f6013115ea78119284048071bcadfec7d85f1ae50cbb5f3e6821a4bd33a0ab2d3df440df8b399a00551a046c4728986a618d8dc82ac4fc3aef700c2f1d0ac08f0b315b6149b9ae9601b2d76bf9⟩)
  (.leaf ⟨2885389153032335, 2890489113132335, 31, 0x19f3102a90ee2f6e5dc1b6c6e5cf04a5f2770050584ffc609197f86e83185b06330f43ae36000ca2f837a2779d91fe826973ebcb0edae48a9027000547f639770c510682479ee8165aebdd0c9859c71bd00e9caffb41636626ff080ef8efa8015ee1e6a126d24c8003c15ffaa902c03bdbdc1f719bd8717fcbe9484102daa59f0cade9c4bc31277f5b1070e140f680d49c95bf⟩))
  (.fork 2890526176650235 2898415480957665
  (.leaf ⟨2890526176650235, 2894913168942335, 31, 0x7184af8b110b7d994249c44f10e806d7ef5604234cc51d604c534fc8c10ad8f0cb203cbce1643dfa781b70765214dd40ee5be5c0052215ecac0dc0f56430b510b93940d6618fc9059c1996540329e1dc611f211fa54644d79c192029a0ff686b8e2b06904a13e2e2040362d12400089ef86070010393217de305fc0039f138b0067653e3300c4dd44af0739a3c86c4bec19e5a⟩)
  (.leaf ⟨2895280703045415, 2898415480957665, 31, 0x23508005706f6a09b301fbde089e1b6c528fdc4beab102a025f9fc6881c4a6c5a7038ce13f9c18ae095cb07743689e01e9e2cba50ab64325f40c640b77f1c8865fbb82e307c6900aba9cccc00a8fccdb903c1510d500a68fe29e0d3d5857c415e23bd49046717e6c03a026e59125a1fcdf6400e64d57b05f13c9f6407f4153b70ed72d0c98217ccb17503c384d37c0e3063cd1⟩)))
  (.fork 2898785097576665 2920144303323335
  (.fork 2898785097576665 2906980933735415
  (.leaf ⟨2898785097576665, 2903147030542515, 31, 0x48b4c00b817015167c039819548d18d71761ec291ac87650ce6be8bd488370057c0930a46bac0a9af955f020200b2447e8c715010d5564bc4005d4c45cc009d66aecc3ef14175706f4c1dab06a890892500f5695f9800ebf0a281abb21ec880ff22880507a1c544fc62c8a430f10f43873106abd25e2705380925381c7adc24700a07703944574bf1e409b31a2b6029f24e20c⟩)
  (.leaf ⟨2903174406632515, 2906980933735415, 31, 0x76b055bf08bbe5468803cf9d4cc019a706818a341f119b05925dcf2c2295dc816155e2a7cfc197fb0e4425b4691cdc2fbe2fb230305b0d64809cffaa7a1eff3378fc5f09c4d5f0a1657ef840aee4a9b30257ec88cc4120c1aff16392dd81c22c55ed690576366b240c80a5cb9047b80a9d81e1a5c76e0b84d47eb891f1d4fa20a9dab294c02ce92a54017978e7ac13db9bcde⟩))
  (.fork 2907365628288765 2920144303323335
  (.leaf ⟨2907365628288765, 2913828460635415, 31, 0x2528c2304196de9446451d99e7db00a5605bb422735c64e13e0d55a7c4a885e17317c0ab9f78ad3f67ea2143847ea704181111a83430bd5bf03869cd9d2032d32ca7023bfb52f303af1880983ad874def09b3b98b5838ec289090d6c59da982211793710c5b6d14950e366b6730d24c64b78093b586350150e82b4015532ccca01a5130ed0b575407ec2f83c7ad1ce04ec6bcc⟩)
  (.leaf ⟨2914043014656485, 2920144303323335, 31, 0x1446c083e0f722a27fc76d1b31fa25b3ba04ec51a2ac18316f318352848893a71502b45453b8087d1153202372633ec05e81baab38627429ac287fc987549896cdf9846551335d16f2b7825809e49dd560796466fb47c41565531181ffa3c4015e247981f9481b6b4328dee477017db5e54047dcf52f71fdba62cb4185e1ca270fedc8119c7a3f1a4e115e94c5c0802dc84e82⟩))))
  (.fork 2920164190364585 2960951925264585
  (.fork 2920164190364585 2938645343333515
  (.fork 2920164190364585 2928267476698765
  (.leaf ⟨2920164190364585, 2923956806954585, 31, 0x1a3785b571eb8976ccc3641d8ff20e095c85184b8988d1d09d0d1ab605550a827b014b13a99053e3b078207057594580b7a25f5c08fcba14c4253d28199002425a57c70263676f075ada32f0018e709720f002d4aec06739318a03f9f92b748d5035e341513be995403ecc905a0ccf66b9cc139f1728b020f39656439e6b949f05830e9724175d8631d19f2ac7984099fd86e6⟩)
  (.leaf ⟨2924021345967665, 2928267476698765, 31, 0x102f15d2920606b579c5217497b9070f9f6bac423abc67a01b2cde3a421459fa311aef2edd3078c7d13980c4d60f92c167392db100e073a98c524a29d0a1e3200799c20bbd70260dd2483ea0464d39fd0072afd6b1c097b8db350999c62028a16b9d95b0859b3d6782a805c29713995840b01f18e4ddd00d00113f4027d232df03a0c63c24143bd709c04219836dc4a0684265⟩))
  (.fork 2928413174735415 2938645343333515
  (.leaf ⟨2928413174735415, 2933358979288765, 31, 0x14bcb85bf0403cb0834343cec73407f9fb87dc172fd487a077ccb74f0a44e6cafd08dabbae244ab9f96830f095664347078b3c7734720a83f8115a86ff70650fd601c3a95f59d43e194e1248037912cf31b7078c8388f7ca565c03d1919fd804e1f044f07925e1818f0ee83b50019940a7641d8de5b5805c1eec4f8071ee64090203fa77380aa3e541a072050fa3000874a927⟩)
  (.leaf ⟨2933363017145415, 2938645343333515, 31, 0x8c668aeb31bc48afe500a558712411114173bcbc407cff9140cfd115894dff5482173f97daf03702c628204b01be3bcbec43c73b0a6cc5a0a01343ebc0c0d8597146c20bddf14601f79f86a419efdc7180d7dc52fbc0169a9672047cf4370007a3e55f1250517cf4c24c2d4d990b3c0bc7846fdf447c9073ec1c9cc10dbcda6e0988041be842f5c9b9d08e92c1c18481a521ab⟩)))
  (.fork 2938701584443515 2960951925264585
  (.fork 2938701584443515 2948045565666485
  (.leaf ⟨2938701584443515, 2944638917145415, 31, 0x1be35e61006f4720d82a363327e0388a8ea608daca6e772c346a562cab630699115531803e0000dce19319b258cbbc0a47b7de62447f3e0101abdff2350648d91538115e3539401f217b9f4109b1aedb0b175fcf8442b45bd87168031a4fd3385b82e0036a69f1b49014b93b22eedd44c2c21fd4a1fe0fe24aea7410bb2c8eb012fa4993452b7abfb3291fc8283804ab72f56⟩)
  (.leaf ⟨2944693600739765, 2948045565666485, 31, 0x272b01ac08c878a0343cfbde5900351bf7620075a94a0a07798a67d8536e0ebd90129fd721cb657bf534085a745a4c012bc1a17231dc97f800f825edd30f2c3da3000d3c439bf01e8c1dcec12e79409902c334941c5e26ef8ee09aff25a101266ee00901f8d473401ba66ec690148113c5004c1c264c0a38921bcc57c6abab315e72cabbc26bc1362a08a5ebd2d428c7c01dc⟩))
  (.fork 2948062096811235 2960951925264585
  (.leaf ⟨2948062096811235, 2955672096811235, 31, 0x73dc9a2d13a4bebb60842dbc8436160f4c51b007e351cd00551e89ee0b765300030e895f1c68010a9c709066c5cf68830c885a110e1d169efc192c5614f79d0e1f8c4340cae69a0b3173bb4c5fa34d189205826256c6a4be4d8d13305923216e6d4496a08fa03730c260e7a87b138240bd1411b0ffd40052ed065a803f01810f212eb9c96c5c48fe8891858a407c01b9b2a64b⟩)
  (.leaf ⟨2955764912423335, 2960951925264585, 31, 0x51bc45f16065708f8f447fcaf94709ae3cd0201800840020f35b8f6718cf4487b01a694997f0abe4e502f11cf1fbab82253c59390dba8fb8fc16e50dae708a00cad1811a8322fa0dc21763f82f45a917404e96e6fb85c04c28c50725ce85d43e9e369040b987be480303c31e2403c4e09eb01f19bd52801d9fc8bec6169d3dab02357812681b7b186cf145de97c5c33109fcd9⟩))))))
  (.fork 2961084477867665 3120993686650235
  (.fork 2961084477867665 3038553330057665
  (.fork 2961084477867665 3001957010739765
  (.fork 2961084477867665 2981011659942335
  (.fork 2961084477867665 2970784255160235
  (.leaf ⟨2961084477867665, 2966178569942335, 31, 0x1157e7c620a64c645ec05be25b7a238648a8a8213ce79d10861c4680007f20e04101c57b0a684d2231061083db273d038a1c502c0285a39e182ccaa94031317cba280ab52f3b513306d2ec00029ae8451129e7e5ecc3765020db1a04bf4ec43649ed1d50b13ae77482bf990d29199a9ee70c0743826113baf5d425c26751ca84121bcf07a81644b65ee129e1b6b6c008ecf781⟩)
  (.leaf ⟨2966234086145415, 2970784255160235, 31, 0x2677ce7fa018a95bb580b2738d9006821e0c984bc76969120f48b39e4460e29285051bcfeeec03b9aca000861c46800581e39e0b017722380c3a92cf41b0a682ec684245e9ade4194caf54703dfd4dcca3a1d1ee6a8282d8239f10ab3d44e013770a08c22c0f5bf744b1b5a62f02054ddd981aee484ca028e912de459e58c6800682ebc2fc47c47d72b11a00c056c07d28be7f⟩))
  (.fork 2970883119635415 2981011659942335
  (.leaf ⟨2970883119635415, 2975635633686415, 31, 0x25bcc125a0861c4680014152c2421db867ef14110fa160d143e1d18485d0704a6517e8cc061c3f962a1020bb01e89881c60fc66c05fd44ace8075777d2c1e44be24243b5e11593235add01002236a60dd3a75e065f0184b7da7112e4fac2e8614a7a5340017682e002d1ba8963023363eab81168651b8059103a8542fe0ffe9102ec5056240e973242c1339dc902847693fb48⟩)
  (.leaf ⟨2975681270176415, 2981011659942335, 31, 0x25e17e90a213a16a978220a09abb17c9f06f3c339957cc037cf39bf58942ce55c209b2e1169c47d5eeaab06156d02b4031710da31390dd58bc0f458280d062f15077c415e7c3ec0803e95a1c2ac3c536918e834e6682b8244a9514e484abe883de83a310fabc4f1c868448917d09e2608fd89c752525d018cc761280fdaf45b9033d5b78b40c4fc32e11348152090143bd709c⟩)))
  (.fork 2981018889260235 3001957010739765
  (.fork 2981018889260235 2992066633686415
  (.leaf ⟨2981018889260235, 2987630938042335, 31, 0x24d9d4f5c272d951b3c5c580d92109f73bec683a0f001f1201c8302541f64e7b9301a0ab11242d6b6907d082df930a0b87b8951a05952a5c0448dcce40505fd9b56d8159528f2624773d1e186bc8da4b509f30394fc9b911b98b0380474b6c0e4f443833b4bdff941d9097c2161bc18022240ca9674a2017a06eaac23c94176b103abd1b1413245a7a111291c1bdc040395eb2⟩)
  (.leaf ⟨2988254225698765, 2992066633686415, 31, 0xccf0f1da071711e450154c6b411026f15e34034f37bf0701990df13433e740d74005664afc010ac5f665043f19a4540785afe1a1cb4e031e013485571e10a8bce37c0429c1142006685143c248d0f86c2425180f303b8bdb97706db1b973c7046bb0c7050919fd4471159d9cf14ca7b4628090614b5e01293e2a248d818ffa7008bbcb4801c7170eb7268fbc809c32ed7e8d1⟩))
  (.fork 2992447010739765 3001957010739765
  (.leaf ⟨2992447010739765, 2997048138288765, 31, 0x1bb7261e503c53d70c022d0fdac5016b59a3e8536d890c611dae024ac3dbc9392d0d53198f381aadfe3d8028c1983904d004e5e3092a5034e818ab3fd5401fd054edc5a2c0bd0400ab5cde5c30d063da4145e9d0ec89f3caf85108244143842bfc69a76092b7f4078640f5343a0300f2b5240867af464021bfcd43c83e550b5c1e9ba8a4d02ea8ddbe0229734bb8871d914331⟩)
  (.leaf ⟨2997218859201235, 3001957010739765, 31, 0x2bdab098e0bd8913545157b6d41100ab03cc483743fade116754b446c236ae7e8e003afc28a0fc2e69775084318cd806ca97a6cf0d6e13a8280de223045008e4b91240d5583cbd08700351a82e245288f0a4b1b62788a56ce096038ee3f4e8a1c5670e0000103fea41539835da0024643d8c0ac92f66204810ef43853f078bba09723add24630ce60ef026384898c12ddfc71e⟩))))
  (.fork 3002042564188765 3038553330057665
  (.fork 3002042564188765 3019605071957665
  (.fork 3002042564188765 3011102303132335
  (.leaf ⟨3002042564188765, 3006809138288765, 31, 0xdba547be007715f9c4192954a191bc58e2cb48d1e88e7056d13ac67c2b8ec871717af95b23c603007e89028f159fc00df965b0b20e2628cb80c80a5cb90c0217c7900b371ee4413c435a8983f5e5f88f03c1510d50449eccfaa08fd123fc4222ad546b05f240267428b83674b05bc4f63e004524347111493d82c43742236f306f474b88c39fd4a5ba03944435803cfb49dd2⟩)
  (.leaf ⟨3006961021057665, 3011102303132335, 31, 0x177ba8d53075670ad2047ac1272703af1880984de2cce8102715e685040f0d297000cecb24501e927395a04bccf336412168bd0d11b193a3bc826a57c0f0ab239bf4827b2b2a28135b72abf007405971a07ff83e4a41a96cd79a01e58658e4355592f101b8c5155e00368e5ad10948d2bdf05ffc156ba0d78e1a8980e77c5e5e47180b06c40e4f44383034bd5e944414280288⟩))
  (.fork 3011128323854585 3019605071957665
  (.leaf ⟨3011128323854585, 3015132014160235, 31, 0x10d4ff1710a0e758c602fca331ab11d9edc9b4ae67448ea004351ac9810548180d05dd0a5f840e312028815a349211c1e8914f3806dae0294c396e7d2f30c7836e584b1af6a31a021460836043ed98045036d202ed410e17f40d0595de992c0ce8e406c03645b228407240b6910ac30775744beab102a1aebaa3f881361a74c60d630267a817fdd352603243cdaec9d613667c⟩)
  (.leaf ⟨3015215349201235, 3019605071957665, 31, 0xfa5b83dd099ba85b709914cff6403e0814fc8356f4c50a238e4972541dd12ae6f19064467dc1c67118291106012fec1f4b6d4b0205040e4b021a4bd33a10e71792a4568c897c10cae6c9840027d13ba504f671fd04590053b96098fd46a6c2004f68fa0195a3f7b455e5cfe6c074fef4b7816a6456c703e9912a340ee5be5c00ce029cfa8537dbda49036f85b570567581008⟩)))
  (.fork 3019811584443515 3038553330057665
  (.fork 3019811584443515 3028500921057665
  (.leaf ⟨3019811584443515, 3023818749739765, 31, 0x1088bbbda0eba018ce80e52d1b1601fa09935824ff019ba037d56907c2b63c3152190d01ace01ea7f4eca11bde6ea842b07c799f161dc694dc3f76f3e112ae86c67bc6422dac1a0ee6af297010c218290072a25a3ec0bd38ac0016fe03b99c262997eba073a65fc0c08939424e021f9ffb48043921ab5075b4e085447a03e96c0b3cb427dc094a3062e22768e399029e322631⟩)
  (.leaf ⟨3023886431542515, 3028500921057665, 31, 0x6ac0880f1170f9ee0b41c7ae3afb031dc338a0245521298213c8ba81c454f51cb81ecd6b9f103051f2b642187c06524b1546186f13d6094d740d1695a9a0d7da1a7cc2c9c92be6031371313812c5036ef01280aa9d0143bf976402cbee54dc045168c2e14867dff1c7a2fdb3590a4928b0b02540be40007c588420c05bfeb5361e033c8ec8037e36b38088abc170011d82ce6a⟩))
  (.fork 3028541314556485 3038553330057665
  (.leaf ⟨3028541314556485, 3033695071957665, 31, 0x331990d52001fd5003033fff5e9d002fb7882c29994ae830d0a193900554c600f803f89106d82a546d7651425250484b77b7b869033ffbc56c0f34423cc0b30891cd832cf0e1210439e0508015ed7bdd103224541548801f0ca802061f4bec199140259183a147ae47e3caa4cd0d2ee448f474055b8051e4de010a872200e2a101387c113c02610711f292d1db090aa3c07e8b⟩)
  (.leaf ⟨3033831990642515, 3038553330057665, 31, 0xa3aa0d570e93a573e02596426830eeaa4185c33679b97d0d2defadc8426d36b7802fafd78081ad78c2690beedd04b802d59ce1e3fca3b92dc04e89905406d8f8ece0026dcfbf116a423eb2cabf4ae3c6298dc531c81877924c50c6bd6a11011b29b9dd135cc1a25413a12cc610ce69b96d8853cc5bb604fb5a85001902c50a10a95fa3b400ed920d0e11e3fd4f8443152abe5⟩)))))
  (.fork 3038645343333515 3120993686650235
  (.fork 3038645343333515 3078222523301235
  (.fork 3038645343333515 3057477935650235
  (.fork 3038645343333515 3048494033467485
  (.leaf ⟨3038645343333515, 3044478315556485, 31, 0x376d6341714c1b37b3c18d9ccd98055f86442467de359331990977c9c9be0a14c60cc8b3343482d28e7ec0f5968737c71cf5428316948580c44460a4905105df2ff544cb83783211a360c884a03ffd88d036a69f1b41f12b715005188cb5e42199a69021684110f546e2d6708b2401911cb44e276ea490be0ae20ec1a1a4628f0adac850d4010fa562b0a53b2f4b438c190b47⟩)
  (.leaf ⟨3044629570957665, 3048494033467485, 31, 0x9f865755f007133f0f405c611d281373d32498065831b38039a3cabac0bf1d292000554ad1a069ac9c75a0db07fb2a830887c6d005c86b7b9828cbb345108b2824e24fb400e71d034f10e6fc01203992e01a0b37834502b608d503c53d70c0083e6f1670648c04fe01d54f9c3b0946a08074bf09c33b9034eb4b77c04cf9053203b6d9ed3017f2ab7771254f0ab7c40a21b37e⟩))
  (.fork 3048645343333515 3057477935650235
  (.leaf ⟨3048645343333515, 3053930425650235, 31, 0x1c88310c0047f1673f00a06e797211a1d62cc44a79f97b30dd940836c5e6f8924f00ee4f10d4eb44cced608cee6bda06da4b1866189e571a98296dca4d314f96f1ad803da3ee031ae7e38f381172b767b04ed79135c8171eb6dc08a70e50400ec3b2d7303e17b36e88a2309e8107972fc51c05e0d550f13932e934c65f40e5c2054077c4e0110817e4c2084b52d509013d1834⟩)
  (.leaf ⟨3054115744839765, 3057477935650235, 31, 0x267e12cc407d4ca78483d0151d1603149226d02bf72ad75082f2215701960f7cd4063629f71808510a9cc09f9347140138df649806a967c1100767f22fb10bb210d7c6de6402a003c51feb107057a925008725d4a547b1bd3f8b04a4e4c020006748cdd0a649d989037d7a03a004509238b81b88605d509dde414042619d0ad30f836d0d4826bc4d2170609d80b7437c95e460⟩)))
  (.fork 3057657889260235 3078222523301235
  (.fork 3057657889260235 3067047959457485
  (.leaf ⟨3057657889260235, 3062692659942335, 31, 0xf491447fd000f573cb42f0717c9c19f2fb76ac21bb5af4609261a093c23d6d3f9b04d9fb40701234defce0eebc9e1800399c4c310afea50d4c538920826065708f8f447fcaf94708254fb2e479cf7d79d0920c96d101a3a68540540b2dd5f40f202556a352f61a8a07a7245d7f003e58e20c0f5011e2f0bc051bdf00323a614600944a4978335a0cba102778647cc0e74028cb⟩)
  (.leaf ⟨3063330333233335, 3067047959457485, 31, 0x25288d04306c19e621c5deb462120809706ca8229e378a7075479786c14ee3491505100568ac1c80fbf53013c2ce4a0190d606fd00c5f6aae82a8056290177ad188482400e9074004ff54e3051cbf36ac01434c7d9c071c69ee20b675d1a34135b20b8b083db273d042b8537b20b32aa500c91b347ba900972d6f083c71645001dced8de487eab90f45074d7032344344b9d6e⟩))
  (.fork 3067160709635415 3078222523301235
  (.leaf ⟨3067160709635415, 3073360956532515, 31, 0xc9fcde86b1077d2f27803f9aa2c1133f2e1635022e929212649fb4fe03464f0f240945cd184402027f30111339302300cd2357ff071cdeb6802acbdc38b39ff760dd46748d808b0d391902a83c5cabdd411fdaccba02be6f1baa08885c44e069c03da8200bcb094086602a6041007f0f72705c310c38105a6f16cacb0fde4a96149f497dd027e5ffa7d0423afd8a03f48bffce⟩)
  (.leaf ⟨3073857050635415, 3078222523301235, 31, 0x1ec2ffac931378b83f41e1a81f78114000e7a811438e41217c3f5125417bd664de02e0c8e2441beaa540f01246b02400c14a0ddc0ce8fa46544b07ba06609dc802b704b70c1f14105a0e501c4d2c3ada629cc8464742eec6337c0e3270b904110fa160d166f7756e01789232550f2e1e21a83e96b45b702c44e81443069e5bfa094690f20835b49837f055e8825501aee5c010⟩))))
  (.fork 3078288933301235 3120993686650235
  (.fork 3078288933301235 3099192441542515
  (.fork 3078288933301235 3089506774301235
  (.leaf ⟨3078288933301235, 3084768612132335, 31, 0x1b1374e0632566f0e90044df995b1ceff9cc4801c60439a2b08482f1411bd5676504294c7c501030c711f248ac330380e80350080252547f3c493ad7e5015c6bff668e602db4d204fc09185422da3e7b834e16c66f01bfccd72e2d2a7d9ea0020410e2709140dbbf8521672b4c0e6907ab3013395942b22e21543e0b1877d51401c588eef00d899cc022b5d3710d061380cdf2⟩)
  (.leaf ⟨3085051925264585, 3089506774301235, 31, 0x4f3430cea015d3287b89262db61a11209efa000c617815a4eaf45259c008b2095508805af3c437a77700e20f01def3023f2e8531021460836048757d15507e8a9d9500c9b1640c03be75cbdc2d453f4a7033270352818db863461642343c0064d2564a009cfb7711407a7b9841084b8e0b4c04f88d2aa27cb59c4601d3241fb3079ecf3a1c06585cfe80b2f8e07bc0738273e6⟩))
  (.fork 3089526980642515 3099192441542515
  (.leaf ⟨3089526980642515, 3095009453433515, 31, 0x10b97a18f310382d837044ea844ed03239f2e40c976f5e9005548719802a619ecda01990df134043980245003158837046496f2ef0809b8827c2fcd0aefc00e07e276063236b1960affc1753c012457b3a02ddfc6b88d4bafd08404353c83a0458c73c1303165639f46f4f227d6044d9272f41067bb3f144aa450c7c92afe88450a92e87a140559dda370e858b0bd03aec9ad81⟩)
  (.leaf ⟨3095132261750235, 3099192441542515, 31, 0x211a9bf9515fd8c58083f6ff4bcb0f3ae7ab64073c815e31af90ba61c3cfca373709a267bbb010e6f5b23035eb184d8131eb4632393bfdf8d801e453a79081c55a388156fc1dc50ac45d4c8c2b2ca18d10064fcf2d833af463e410a3614cd003b466e0b1c3fe0c5d0363f7f96e04640cae8c019efa4251cddc2c9c4297aea4ec0bcf2f4440134fc90800bd946c534332ac0d02⟩)))
  (.fork 3099399153032335 3120993686650235
  (.fork 3099399153032335 3110319006576665
  (.leaf ⟨3099399153032335, 3105090546566485, 31, 0x3842e74ff0758b8fa1c928b7852a0e6b6d6248dbc7bbec9147513438434a67dec608f039a1b84a0a5f56003c53d70c00cf63bf350344f07bd0199464bc10754e427fc5fb14fc410321acf8e803a6b091a0a168e08c80ad5cc87f19d531d82001b41a28b0a856df56caa34c5c131684c173b00d9df78730dd07b6d7c52bea40f107337721504ddd8498653a00439ec6b02cd763⟩)
  (.leaf ⟨3105407888823585, 3110319006576665, 31, 0x21d79e34c0c5f5c896801f84224c2862e531e8b719f8827010e103f4c6736aba3b012bb2cc102ff42873b021abaa31c47d35121c17537454ac11a7a65af036c5b719834a32a9d30748fb734899bafe09310a55a5f404b7f3b67803dea7080c5d5c743d305038ae1f4965386a8c1d68343c3c03373cd9309037be20407bdc352c08b375d4fc3a214f28a0af8edcac84c58b2620⟩))
  (.fork 3110428325698765 3120993686650235
  (.leaf ⟨3110428325698765, 3114660335723585, 31, 0x6d347caf1730ead6cc376e8bf1309536297e041a4aba1e2b7c3554400141720b20b29029ba4114986f8b033d2a3d88051e822f1062d250a28432a3763a0744076884659e4813a07a57fff086301f434617c9b23208d19b053a1003cb4d39003113766a190c5347681be8100a304d7ff2d0463814314a102187a1dc0f96d2753049aa6f1dc0d5462564026b35f01421f2d2494⟩)
  (.leaf ⟨3114901988823585, 3120993686650235, 31, 0x386d8129f12f1e3bc0424844493016f9d74c6c7c2adf55b0de49efce88302ea6820a16fa02681470af03517120e3a540e04f5cbb0c7cdd63183becd9cd137decfe67c17420e7670660c22e60237f2ac5c09aa64a8f80c2c23ef03639b64d8065dd495461abab99c202a012e0a4098b98e9c080acec9390b57d9f514520caa4372fc240aa78363b57e94099989b99c10c333d99⟩))))))))
  (.fork 3121195015632515 3746048138288765
  (.fork 3121195015632515 3427029786650235
  (.fork 3121195015632515 3275357985839765
  (.fork 3121195015632515 3201164812423335
  (.fork 3121195015632515 3161562950413585
  (.fork 3121195015632515 3141471335811235
  (.fork 3121195015632515 3131599094367485
  (.leaf ⟨3121195015632515, 3125528325698765, 31, 0x8712a502f65ce5d241a72a3aac152c58617818ccabdd808fccb260431c1759f209c3a575c041d0d194a170cdc4a94005620b3a12e15babfc56d69283003f6ed82ec025b2d3a609c88e844010b5b17f9176600137c24878245f1330ddc0201542b3d030d91297e0c34475778202abf89584846aa08db1079c4a9ec8515a382308472020181eae8e50106c7e3571c00fdbe08b⟩)
  (.leaf ⟨3125588315556485, 3131599094367485, 31, 0x31ab97cd93a1285cd4c4bc78ef011aba6db60c652d66abe01ff902c68189fe362c01d5ab25281d408ffa1026a96c84803580d90208af3c9cec023a3b6df050daef830506515c95088cc1fb1cc273301cc24081b83d0a5653f4de1e70c32b20cbaa14d8b1c7e22878c52905c6bd07ca5819603d8b567c502432c7c6ca828f43a011368b2ab407a00291b0b73848f90013cd93c2⟩))
  (.fork 3131712798586415 3141471335811235
  (.leaf ⟨3131712798586415, 3136132250260235, 31, 0x12275effe03e25443dc16f341f140affdd34c0a632bcdeb026625cb944710a94a70f2558eb8c10cde7b3206c81bef6c13b4159ec173971283c752c349f3161fe4ed48457eef7751108ef84706798dabfb17d585176cac1ac351b00863c6da40a4cae3ae0908e760bc120e2822912e6e5c59c0fe93bd6b0a7b7f05844b2d2250106980e85f0103a8e10003697ce16423f28cf3c⟩)
  (.leaf ⟨3136245455532515, 3141471335811235, 31, 0x2d2a464010f568beca42feccac8f127b7f14f479549033a072abcaae43897e746902262883e028ad7c823011ef8e7e87db526a2101d0f2d13c03825859806b4ec0344022f70fd92a5385395856b3583590adac850d4010fa562b1308853ab81e7468cf002611dc82ca776cc3dc0798bed2e45bb25fdc32616dfe56c566e596ed236bd72b301ff3d1352245bd98a6c1c93f5fb6⟩)))
  (.fork 3141860061957665 3161562950413585
  (.fork 3141860061957665 3152432919357485
  (.leaf ⟨3141860061957665, 3146759666766665, 31, 0x1964f5c332475e9b61411f5088660c79ecd3d4043b4eb911231a222183e2cd1ffc08a30220a09006b8bfd03675ea6f49399d3bfa046615e630200472b610e3a89b33c50664a4b70039efd0a432af9cbfb0bdb4cbc68646a49b7b26f93042f4229d29ae908d0e7786c18bd59e40129e499de05e62f52ee0ecad0b924390e7da1b19aa4f17580b2617cad08d8b8aed024059f154⟩)
  (.leaf ⟨3146819665766665, 3152432919357485, 31, 0x208204cac1328876b54443e2ecf9189e571a987f7c12d17063c983d043b2eb28d9064c0b60a42540be40006b72965186652b7698000a9af94020880b84b236ae9f1841fb9341263480b14ccc09eef7f9c16e1589740070383b2d15e7ebeff427bd86b3e0e3624a3504f78920730966685e383c088e96001381e6b4c42135020f0eea5b40a44a1a3f25f2e6186584487e0664b9⟩))
  (.fork 3152539933301235 3161562950413585
  (.leaf ⟨3152539933301235, 3156878066264585, 31, 0x2271224c172a3ce0581a49bca71178f93c3141dffb998c21c1e99cf80c3a92b8d060237c7c466ca66f93009b5e02981cf4cfc1b0050c31c200b4dfb6eb0b8bca6514668393091037857d8602594ea0d001cd6fcccc95e165517071e7f4098260f0741c0c14ed33c86d1bf785401e667eb9c274387822208ae4ee542e388193721241dfafc074ea3a1d114c3618c42729f3d36⟩)
  (.leaf ⟨3157309443433515, 3161562950413585, 31, 0x40aa42a0102059ecac00a43c1020a27a855d0397785a1d03a482204c2bfa9435305961d687c0f4d77b19010f674bd8000857fc80f4bd1ad94a77888e6a102cbf88ec059c6c5d8140a772a380a45c325900129a6228901a9761407daecb26c13f0246150900001a0c11e9ef62a39340dab7c062fdc11a08262f8bec6e9cdf9ac1c5dee44301ee6b476722d02526300fe8c6afa⟩))))
  (.fork 3161650786867665 3201164812423335
  (.fork 3161650786867665 3180767738249765
  (.fork 3161650786867665 3169948978942335
  (.leaf ⟨3161650786867665, 3166098059457485, 31, 0x2c68a90c617c6b37a582400e90740f087504603e2d378fc0ea0dca530f32f621e40068d96d841343ebc0c01f3a2f7f021e48aa2c011793f0a4039acc68f2273c83eb87ab13ed88084c04b928124ee5f3a000fd8cc8017896bb82064b413e4801c4da2003af21a5d30144c8c8d00ab4c8f2f06c38d8a4b1052ca297c00c0216ba01a051dfd419bfb866d0dca98fb343f518b7ac⟩)
  (.leaf ⟨3166309443433515, 3169948978942335, 31, 0x346f779d81a8f1e88fc1753ce099010a23e3ac0d71f60b9088c5e94dc0f1b21f850143e452200db768dfc0e9f7dccbc05d302bb71170d61d301594285380fa68e8efc2341ac5df1ff7a6658c32d435d9a0c320548081719685e60839917154124f5826404927438085798949a40d9bcad9083d5ffa1c9035eaccd4c3b4edd6ce167b1e69801f6d566b51261e1e8e42b7c8c0c8⟩))
  (.fork 3169984128249765 3180767738249765
  (.leaf ⟨3169984128249765, 3176693303132335, 31, 0x3fb6f94681d3a366dc8227c52dc82f01839cf803f71ed981288d9ded413749c4260c2421da685ddbcd06711d18389c49469c290416f957d144afb57144100ccd89b50ac4128d3c0a1a57b81c45416f8b608c67e0b706e75c652307481f8ef801ca677ed14ca3e9d701b2cccb482f30a44f5c3015ddade01736120b42334a7aa103bd52d918535306ae21c4ebd7c0533a6d225f⟩)
  (.leaf ⟨3176949304323335, 3180767738249765, 31, 0xdadc3a91d3b6e10105e94c34250ee5d7e1341b46af80503f5580bc44d701fc260a5dfdabe43cc6239a323696294740a887cf840174d4619c45a90cfc823fcee25c41c8a90f50083e7e3b642f919116405fbdbf7bc17c382c37174ea30b5813757ae170add7befc011fd0805705d698406421292d15f0353f422a807c9c5b4c0450e390480312eab5e15c404fae8282d5f7ec⟩)))
  (.fork 3180855443333515 3201164812423335
  (.fork 3180855443333515 3190765443333515
  (.leaf ⟨3180855443333515, 3184634506632515, 31, 0x8ca0c5a8a0975c7d9080944d3d9000a49256cc10f9e8a491dc3d57d800e784462a10af3752340b0415ebe0106448c5c43735ff9405059b31f407cab9d6f069219056c3c20b1f94033ab7c6d0c87c7a51b0738a036100698a42f91ea40a7e4406c1889dd102c4a13842cbb1595708ef515e38155094a5e0cbec9177c1008dd4670d177834402a9a7909910a1e5c8201e352c9a4⟩)
  (.leaf ⟨3184642759201235, 3190765443333515, 31, 0x112d2a1212b1e6f027c5b0cba1fc0e932f2910d117dc5a61dea4e3ccc3699287620b85efffcc1f5c56f8549f08d6cf013f4f5a09118fc3712cd10dd48df04ab9ed6b07d3ae369d0f4b66b99c27391704c0e9ea41b482b6870911029de6cc9863cc7cc7707a085d4f80ec2453910d7d5b7d906fc63a12d01f6b857c858f23d14e1026a63b6c256033be303cf310c8804920c40e⟩))
  (.fork 3190855443333515 3201164812423335
  (.leaf ⟨3190855443333515, 3195575477867665, 31, 0x71f1a12dd56383b39480d29ccb67153ad9dbc0333c10a580a5427c9e03b78aca840122ace2d42d6e532cd0ec65c2b240271a97540174d6bbe84a51731cc003158837033c032d98074527fff0038bcde4c1157ad020817cccb45112d5a7f514bcf20224c073db14f9c336d84dbc0e27ff9be82a1ac047e173100fc6008cfd69900a422507a0055845b870d72970014224b47451⟩)
  (.leaf ⟨3195579574349765, 3201164812423335, 31, 0x891507eb49d8ce50f0666c4522c07cf4248f826ce132c305c3e4486433441cecc10f2f1dc382737060551a3545e7ec05261465608c19694f4665727c91168ddd3b2c09a93685c07fe14f330775992080160283c5dcb927ea06d0a8a346658391b7919521dde0d254117cf96951cf0fce3d83ab71173708801f000007f6b55940662c50ce025eb266fb16a031ad881c88310c0⟩)))))
  (.fork 3201284809635415 3275357985839765
  (.fork 3201284809635415 3241350096576665
  (.fork 3201284809635415 3221106930542515
  (.fork 3201284809635415 3211294928042335
  (.leaf ⟨3201284809635415, 3206112303132335, 31, 0x2980db994227f4390449df9b8d63434e0e43883679c2d030063c75c3c218711a0005ab88f628307865ec5122619db48575320ab203d9a570800a1bb59d00b4ad058f41ac46063f01b0ac4f040477770d027378e548008663ca37032750783c380741359023f11d1182102bf6230d8652baf0163d0e1cf09f9cae300a24fe9f7e059e6878104f57c1fef04acd31ee45769946d3⟩)
  (.leaf ⟨3206498394323335, 3211294928042335, 31, 0x60a3f5fba09db5f3ff45fceb62f7097aac1218a140ac18704743b26f83a5e7c71b0a2e56261433c11e68e02aca8553014b0224d8226140ac301bd09f40700531d503c2cc75e6a70259aad5cc27ba151df0f7c601a04086aea8c722308f3fe85c2d149570d15583d0082680863713f7ea7f9461ff2923206bff52ec81c45c15df01990df13433c0d1e7200bf9132e076e5dd1e7⟩))
  (.fork 3211516909357485 3221106930542515
  (.leaf ⟨3211516909357485, 3215641541542515, 31, 0x767210bb00209b52c187fc31a791011882a3d42c110103000b263137d66bb0d5ff03e5df26e819cbb75ce018fbe09ac179c128050a09bec6e415ee895e80710028cdc21f9652dc002f729b4008e83a93a00738d505c023e3921104f5278f387ce36583c22f0806354251a378ef0861c468000477770d031b9679ce83e1e3f7be02b5541994013b3c13e0757916c0800f2d34e4⟩)
  (.leaf ⟨3215674519042335, 3221106930542515, 31, 0x2b84938da06ffa272381b1a2b4a300c35b064428ead1ee407f3d43a301c41254d101541a77bc151357b1604ae0a6558babf543d036dadab4005253af5cd08da82980c1c987da0d00d21ac1ec062e3ced60df1e14b882ff151b2039e37657f8dd0fe532a0a3314b2e07fe793b0402bf849114bd1a636080ed907d4e40c903361b00130aac4c49ebcf7911a80368d7424b182d84⟩)))
  (.fork 3221274396954585 3241350096576665
  (.fork 3221274396954585 3230969429042335
  (.leaf ⟨3221274396954585, 3226368186145415, 31, 0x3ccc6e6522032d52f86001d70e9042c71eb1825f9265fb12bbadf85c0b2649b250e97b1adb4440397f1c069ca8eab0522dadde303e92cde28886ee41ac1640411a44917fbde530dd8c578180ec4402a4168746c8d07eadf8c741893960388396e028760505d86c74202ff5c6502abf8958411c82014d00d6661974653e400bc0960252b141bb1b5d2002afdc0c2cc36b9928d⟩)
  (.leaf ⟨3226371287867665, 3230969429042335, 31, 0x2491f667a0134eddb8805fe7092d01165bb75802eaf4f281120cac80ce6eedc4d80e01ff3eb0063db96cf0d920f79648a784eb170be9b4a95477c688adb00c968f3841968cedca09afcce0504ff86bb1622b231bff01ffa3190305dfec417475d6b1582095c5ce0f8c45efe2a60e0423dc9002d08ee2e05d506c09c4b030e1f40ca374de48028f6fe7b0055b226a41f8690224⟩))
  (.fork 3231350096576665 3241350096576665
  (.leaf ⟨3231350096576665, 3236083519042335, 31, 0x29d331dcb2853aa566074ecd16d302525621f03241ef3300edc16f25cb2a08545a0581cf996c0cac0186600d693a400140c5c4c2028819b0f8035a4e9000fb87b553805707683c018bcc4458a5d77ce7c0e830f8f90035a4e900078b30c400035a4e90012a0653a800083ca4670d7ffff1d46d5b2fcbd02932b8eb8222046e4418aa2754081cb12d1e537fae68a2868bd49a77⟩)
  (.leaf ⟨3236160656766665, 3241350096576665, 31, 0x94d2a4b20b1cd763b8378672a1802484d568c40ccc6f9a13759275409d271a4d902a46528600eca73930221ed290201ad3b00d10b06cb70281697a1ea20ecd082c70065260f68248e8c7fb4645a3657910df51a8ac99ea1c9941b8de7a0f8d4a94c75608b70cc5a84f82c0eb40cd5beb3d80e682c24c172c5387f022615174a04a6289c0c1597087b206132dad701f970a5e9⟩))))
  (.fork 3241350204323335 3275357985839765
  (.fork 3241350204323335 3256473184301235
  (.fork 3241350204323335 3248453193045415
  (.leaf ⟨3241350204323335, 3243888945811235, 31, 0x2872b92b081e6c3f303f2eefafe1b4ab9e4e4035a4e9000161a2f7740eb12ce42027d429384035a4e90012a0653a8004771be170f4d1b20a409c7de3430b5a2d3038096bf23111766eb66f8035a4e900078b30c400035a4e900023bacacb41d57f950503c150c9941535a5c090964ef60e003e41a7100613e83f8c24059f1540662a97ebc58c6a6d2a0f47f850300e7ea2184⟩)
  (.leaf ⟨3243908223686415, 3248453193045415, 31, 0xc8a7313411d0cf27840f5ecfeb91314d4f95023961aac209fa4d93402423a8ec50ddb31b650382fbc35e00c34e4e048cc2609060fc610c7ac8378b8c50103ffdb8b823dcbc511090ed38f6c66d0192b00698ab8ab05e1081c9a0374c672900414ffd3a0399fc9a8c60c57dc2521ba205100640cc76b705c352c7a4334f3ed55049f46a0a0211a417fc0bdb4cbc683a3af1e86⟩))
  (.fork 3248536931057665 3256473184301235
  (.leaf ⟨3248536931057665, 3253093892686415, 31, 0x1e126a8882248542c602d647e6940202010558199b1671327acc33e481cc41f1d30884f40628b711ba2a70fb73faaf41295a7afb00606060843e58e190b1e120539780764a92e105f7e9ea2477074c5fd03925822cc12b06986207ee4d049806b4f5da906fa7c9784837aa555206a44dc56077ae41956007063729420304534e026f15e34059d0a8eba033cf4dd846b6248abc⟩)
  (.leaf ⟨3253330333233335, 3256473184301235, 31, 0x12b9a37a70ac3a00ff80e34e83391604e20d3c1ed0417480810b3eae418e31882303097154605127771140b98b745bc0b13a30ca089d8b26f840763461e034eab267003a4f30c50bfe5ee7c8ac8c00d8503e29db5f81df23fbb90664a113cc2369ab272029051cd440ea1d14d2038c3e812c1cbf32ab8187fec4ab8066203ae10d23bf8bcc1e5e0a68904f965c8c432312b2fe⟩)))
  (.fork 3256838935650235 3275357985839765
  (.fork 3256838935650235 3265465493367485
  (.leaf ⟨3256838935650235, 3260790249201235, 31, 0x2913ad20c074ced751c6fcc26d0405c0acb19010a72c0f1045a957d704442f9fe8083f360fa8129dec63d02a40b2b8c284fab14513979732705ccff2c9b03a8cdfd0413eb60d4b02ecdc8cac326e77d5f4b5a8ac71415ae880f40a4a59c9a424bc04a7f0d797e037037902bc5b095da92b9c0ee7e4ebc02afeaddd012176302806d15fd5841f9bcdb5113b4b2df0040d8853c7⟩)
  (.leaf ⟨3260852619042335, 3265465493367485, 31, 0x6f4266ec7025b90ce04c4f3aae8e09cb0e176016592cd9f11df84a7d051cc1a33d08351a8ea4032fbb1fc0c3dd3bac081038db600d6d7a8178956bf1305095222343c170aeec6b0ccae0aa3c2b09f66f604ed52294c1411966981934959280202430c7809cbc2f6580125d08df2b00160034058cb0a6a00b545f71c1ba574db80322d6bb5c535306ae2024a9ffb68582d8baad⟩))
  (.fork 3265542314556485 3275357985839765
  (.leaf ⟨3265542314556485, 3269293984367485, 31, 0x6c4b30380b56ab3aec060ab82cb0f8cc8047c2563cf91c05650a14e03e9a3a3bf114837f7c00488d820a151ffe33d84a08f27a704076865cc4d3b70b9902dff8676833d6797480a57d1eed00df6e2d7502f07f75901bf5f66e9035b3e24a860778d653096c7f565c00644248c10abea0a702f1fabfe71afa0f38584224a19211730b06cf037e5c626a031b131a644acfb6f28⟩)
  (.leaf ⟨3269321387867665, 3275357985839765, 31, 0x13702a90604c0ab57542e46cd0d6187ec715d425dba12100709559b90032cc1b4526bad8a3640340326af057a214e28194a7eb402bcadd23c463f78dfd017674ba610d84d1827e21dac8154480e1498fb15c38518901049f241902a8907784613e954d20fcd64a0200bd9f84a703ce1aba40562892bca2016c9a398788d996171ec4f6aab06cb02297407b1e468842b165c6e3⟩))))))
  (.fork 3275694193045415 3427029786650235
  (.fork 3275694193045415 3347045360635415
  (.fork 3275694193045415 3312365066532515
  (.fork 3275694193045415 3294333323333335
  (.fork 3275694193045415 3284793578823585
  (.leaf ⟨3275694193045415, 3280037712132335, 31, 0x1b46af8051d6f6e6f40293b4f0fb0faef125a83fd4a2bae01edf56fb01fe80ca5502fff482b05604db7b3065b438aa8b40b344f0067a3ffa1001ce354170af272f2e074fe0ef0d08e6c00d700f973819b13590d258c96b6756d003524606705de2ee23108b70aff7c0699a4a2a08bf9c286c35b18f9b7026eb5836037bdf3f4e0178d32f9c166ad99d3158b7d43b44d16a1b33⟩)
  (.leaf ⟨3280049196576665, 3284793578823585, 31, 0x1d6c82c10077572ea4ca37da4e89060fc4ff4c138c31ffc1dc3d57d805c39379750fb8c069b819217b374096c60004039cb910201ccf82d4941dc6cd673020ff9a0ac0c12cb92102c0aa2dd0276246deb2782d3c03806c1889dd158cb696fc7295823ac0d1aa0627420a91c5720be316c2b803b53e741160568d158218711a000de4d0653c28644f3f30e6f33c07c711e3d404⟩))
  (.fork 3284879323854585 3294333323333335
  (.leaf ⟨3284879323854585, 3289490465532515, 31, 0x166572d051b07a13d386889175b71d9193fd0812422edb30a28033c68300f94b8c116700800c24d34c7eb127680c784640b551e9132c390334575ded18e0f5d13ab703cea739d70208d9978c65e0175cf1566c7493c0d9310f11077557e8000a549adfc0aa3fcd5840adefdbef01d407b92800c08df0e03c7e17fbc3aba948a01c6e7a9e2806ac9a0ad0dcbd12e4c82762b577⟩)
  (.leaf ⟨3290011940542515, 3294333323333335, 31, 0x178379c350280e5f72c06165978302f3104cd80ff30ded506b37c63fc333c10a5807345e275814d2221c00cc96c459855cdc1db000ba9ff0a0005e666470861c468000f5bd05bc1b9edad1a01c59fc6de1487c0f4900b0c7b7af073cbf773850661a8e013afb166fc4c30c3f2420165b9fd0683a244a309d3de7e70696c6bb72097679ff8c17d22e9a0026d38c18118b3a03bc⟩)))
  (.fork 3294689993423335 3312365066532515
  (.fork 3294689993423335 3303243323333335
  (.leaf ⟨3294689993423335, 3299008106576665, 31, 0x4c99315160559fb9d8c01f2ff4d7006ddd9c4063e0ab727091ab4152488f9428b0041ab7b0e046fce21010e76885fd40a710ef1502d14b9760035a4e900029e6ec29c18ff2ce6f0b551d7c1815e276eec00e46e84484b1d91f03107ee567083c3db4f3806eb9137a4ce3af609e08607263303924aa90512e49792b80246b9ca1192d7a18704eea3e8a61d1f5c833c393dcee9b⟩)
  (.leaf ⟨3299009905632515, 3303243323333335, 31, 0x12fa142340723304b645b2399baf05b6359efc3098b395a16e8e960ac11b572e8303f467adf42b118b16407311383342c9964bf5117d8e3a6cf95b064410828dc22c4ba7547754180678efa834f00180b1230932f3415244bb57046a71ddb0170f912190cf0479a382a40e2ef71b1a383bc8123e027470be64c6b080c841bbc300d8831c3c06d0c762900e5146c0008bb19142⟩))
  (.fork 3303298404160235 3312365066532515
  (.leaf ⟨3303298404160235, 3307089756264585, 31, 0xa4dcf9f703ad6c0740183afcf49072eb5d708176d7a3940edecf70b4050341d60117ca0cab83c6f06e1d160f9541489f19eec5e27be5d55ec1ef18c0a42af12b127464beceb6f029d3ec4bc08c83d3ee0063c75c3c178379c350256d5e0f800a84058d05ab88f6283a23644fd086f509ee41d30268e1109727ef785ba40db010861c4680003b9aca00002f729b400c445c72e⟩)
  (.leaf ⟨3307113489249765, 3312365066532515, 31, 0x81997d2e011dddc340a1e2c4eda4c40e0a09c10f7baec706c2632338fc11ff12307361b5ba8094d3895900427b62605b291a2bc053a80fb1c13cf54abe049ec7b2d869255cba00a1913cfcc38a419f7506f427d01c28e47ec9d014bd538642540be40002f8008d4818ed05a6b101d07b3b81bcddc42e338deb549c447bc9fda0bf01313b8743d8494b0f375073bc315529fc3⟩))))
  (.fork 3312377223686415 3347045360635415
  (.fork 3312377223686415 3331589586811235
  (.fork 3312377223686415 3322211054188765
  (.leaf ⟨3312377223686415, 3317410413188765, 31, 0x1dcd10ec91ff9e4ec100d6fe02dc0cefe1876852fb115710be3e04e6c84ddcc0da1bf865a74023b2d54280644fa61c03b0dda8870ed90d8ca426c8f8de505146111e07d427d95f1570176e104a23677b508a47929e002b86cc614a6a9189943e396f61307d0c9fbf80243e9b020aab8b84d01513d27dc1aaf891cec5e25420c6079b2b1324011ef96b50163a475c414e614494⟩)
  (.leaf ⟨3317617865160235, 3322211054188765, 31, 0xf08ea533c2ab0b2a054133050e220d14b31d1817fade1db1c1e1ad224197727c3204af84f574b65599ead0059672b3c1c19da473112bcd7e743ddd8e6d91c8bd94ef81b837995708da82980c1323d30c304bad4a26c2a23664e50f655c247414cd6726e092488a74810f78267e078445bfc453e93182d00705c52a40e5110d6006ca80a4640d22faa1c17696b961c2ffe54b1b⟩))
  (.fork 3322517865160235 3331589586811235
  (.leaf ⟨3322517865160235, 3326455564276415, 31, 0x27995d1bb0a51d0302406f9f0e74058080e71c288171b0010311f1f80fc649030307e2fe14a05d71d1924169a5bec201d26783b613b89498e0035a4e9000240dad524152957bb700d693a4004a8194ea023fced5b7827d4aa80b03b1100a9019571b0d300d693a4001e2cc310000d693a40046ec4f16000e551750000cf31d5d13d0747b60207b2e860177247fdac16f233c7e⟩)
  (.leaf ⟨3326567982854585, 3331589586811235, 31, 0x5937918e104be96b804a43a9bef41f77a7c2b88e03d04c1004d9c94847ca05816e0322d0a1fc386e1dcf8063ea787e89290b2273009abbd10003c20a56903599cd0b8138760b5720475a174011f3116c20341e6b8bc190dfe7ab0115f17d3403c5778171d396b47b035f1928eb09cf7b566c139e8fd4122f7197584ba46e01d60f7d772c481a24a9e5508b4622dc034e5d5d1a⟩)))
  (.fork 3331711066698765 3347045360635415
  (.fork 3331711066698765 3338825187576665
  (.leaf ⟨3331711066698765, 3334242333333335, 31, 0x35a4e90012a0653a8016d07677a0da7cfd50c1e92132cb0e23234eec3b5564f1d00d693a4001e2cc310000d693a3b80000000120017d78400035a4e900014d4184b418f7bcfd300d693a4002540d6aa009502f900032d9c6acf0fa8447cd4553b3f1a2064b68dae8035a4e900078b30c40000153a69d00d145098c08eeb2b2d0b0379ad341584fb8260144378dd0983d8560d⟩)
  (.leaf ⟨3334269516632515, 3338825187576665, 31, 0x28644bdaf38850617145d11e6a3204496df83065a66d21804179d1d0c1ec7dade91c8103474073547879a01796064b487cf436210a0beabad40bd2d4f3c02537b90bc096523c3c0ed3097ae024a1534421eea9537cc2b97562820316f911740b2ccff0a164328a4fc1620cd9890298fcdb0c196affab00010f3801cac9974667104ce7aa0c22b33fec100d693a400140c5c4c2⟩))
  (.fork 3338860792686415 3347045360635415
  (.leaf ⟨3338860792686415, 3343033332333335, 31, 0x5e46419f70a52f1c7885851b268700d693a4001e2cc310000d693a40008eeb2b2d000165bd18418d4b42d079832061c2a0a54acf008c5fa474340b3b89d0e00bd8dbc653f5e1560f26fbbf147d0e4ec2918dafe771c1aed222e70862863b6c0b5ed3a861148c606fc488c2896d1e30f4bc1c55fa98cc208d1d7a2cc13a61fc9d16309069d813c73285c054b0b09d02d3676d37⟩)
  (.leaf ⟨3343203313323335, 3347045360635415, 31, 0x5131d0eb501858c793018f3eed28296910e3540b43d386a163f7346dc161017cbd28e66d53d01b224af2308b96544e42f04b122b0dd014258457948e00f00c5cb8bd81df50282900960754b83138c16650492649970403b192820576363d2c05265d7d406d1991fa4048a35cab08a7b85f1030766618f0544f63fbced6e21a9400d693a4001e2cc310000d693a4000b2eee668⟩)))))
  (.fork 3347376952045415 3427029786650235
  (.fork 3347376952045415 3387259204323335
  (.fork 3347376952045415 3368944578823585
  (.fork 3347376952045415 3357600644433515
  (.leaf ⟨3347376952045415, 3352501654433515, 31, 0x2d705f22e29e878d9282a819f3731bb031293c1073e214d38fb6955080e921e74907d01a9368063a25a770f7a3800787dc8ebe4001f9e72f0cb2225208d1071e9902c1457880c21921b1e0e401c18dca5005b92a65c5a2704fac1ab50513a45207aaf01068c975e2c4b50ed2f9001f5a406c02e157f6a125c7efba84b7f50f920121583f300684addab1646bbe70031ca341b5⟩)
  (.leaf ⟨3352520345967665, 3357600644433515, 31, 0x287a34da101a8592c302ae3801f40633375328e7b84a69600848699e41dc3104ce0f18cc622c263fe90df00aa655d080516166ac2089e74c046d4c5af9e0861c46800005d723f50d6948b3902d89cfa880aed6b43b81bd9c1ae2030e6485802d864ed413765d60938065dd41291ddc215cb82e24a72980f90d9066c549d786d7036852d35107d657c5e0c3dd1ea042721f37c6⟩))
  (.fork 3357725349201235 3368944578823585
  (.leaf ⟨3357725349201235, 3363830387867665, 31, 0x84f8b7f50f774afe0878dc4bc3c10665e6ebc004baf4ba01e03a7eec2a8f3cd6602d577209c20d6b0d140c6762e6e819ca68c40102ae2fe2003bf845bd158783dd487ef4331261ea3302b4c014e9c7b701bba32f903c76049f1144b16960080d1b9b5754e0c010b85d9e61e3f1fc36059188cd1510070aaa6e70004f1c3920b0409b85b341341103c32984795fec8cbfb2c5e⟩)
  (.leaf ⟨3364238617313585, 3368944578823585, 31, 0x1128f69bc000a67198511a9ea4a50ad29d9c987b4160e070ac7cf64c069e4aedeb02645853e828c802a8d135bd426c87c444fd94124a813ef42042d3ef402396572f8080abed830ca58d8c982d1cdd0810be9792aec2c4c8b6ad18b54f85f85474e500300fe830c502052a89d3011c38fac802e79d5cd27beeccfa8366a9dcb0053b5f9bf8246a4b8b4023bf05e304de24a641⟩)))
  (.fork 3368970884343515 3387259204323335
  (.fork 3368970884343515 3379570709635415
  (.leaf ⟨3368970884343515, 3374867985839765, 31, 0x209547c1f0f405474586a4f5eda50c61a46e5c4bc6af9fb043d682c8494cf1b8de1a9a1c8e0c2e16d1c0801e03a7eec08b68e8d70084c37ce00c8558c190219d4508834b0915e60dacd19e381ddb0aa7001df2673c84d0ba969502d549e3a1058982f3c613f9bb22079c1db92d04d24e4e503675fc7b702063fced01936d43a807903700689643c2c37193481d394785d382dd⟩)
  (.leaf ⟨3375130553433515, 3379570709635415, 31, 0x6858cdc405b08bb5201b505145b01d162ceec6927b31d80e3418c4ac3d2ad93231731b2cb4838f070624016115a0c465138673d06c2229e306557a5a61032d35e61015a98626503e5ce066c622c9e692154186f1e03af5989451747975ec46d120cd490a0b8374fc38815f54b0975cba7ac115cf67380c4945cec86d922e1350bc9c230d8690bc8dee01d4a77be011f7e0c48⟩))
  (.fork 3379648434467485 3387259204323335
  (.leaf ⟨3379648434467485, 3383809765766665, 31, 0x5f68149f03c228bb381118a919a10f662a81499a69a79e051ddaf4848204485e00771b359cc0a38abf0a05472bb6d84a45198a4013521bc80a77d18a540af2cfedf40d3625dce0c0d01586835fd6d9e5044842b00072acd789c203cddb5b006f8b06c009b5564dacc46299fd501d7fd8614007bd03bf10be8d85ac0c73a987408682a24c821fb93a0e017a1da648097dc4681⟩)
  (.leaf ⟨3384027186145415, 3387259204323335, 31, 0xf4437d4c01037c65ec13d8e4a0500bc51bb841f56abe35052ca4cb541a703f14703945f1b003adf181930082d6e11047ac4e2e00418286bd40351f693804a925d294076e4b9a9190665d0b4136698b1d124a2f400c7781bae632ea0e97acc1e7b409951891caad580e287351c008f94a5d80126b52e106d7201990318eddb9308af5997f0236c3bd17134507404c159a67cf2⟩))))
  (.fork 3387481523301235 3427029786650235
  (.fork 3387481523301235 3407786686676665
  (.fork 3387481523301235 3397644433333515
  (.leaf ⟨3387481523301235, 3392588154276415, 31, 0x4b63473a703beeb75e83fc317c4502dd934e0c7d33110dc21b68e8d70200f2cbfd014c64600c0febb3f42040663da9440ad2c9cf111ee149202964ad7dd0b467a9c385585d80e02fe74cff68a244a1ed20feb7189e842d6319d9224c6c2c1c0befcc51701a0468fbc28ce48a7205ec2253cc6d9fce9e00d5f79e980101e1a5a301dcfa5dd8188e24d2d12e41499086ef016e8b⟩)
  (.leaf ⟨3392708974343515, 3397644433333515, 31, 0x218711a000017d78400035a4e90008de39fc584336ecdf2242ab8675c57ebf9d2107c43d33f00725092f84f323881b02e03713f51c5ba2dedc05b073bc601a531f078c95fd1dfa0d1f3e1aec27060269d023a4068182072b968a05e0de70d4095b5783e002a1016342a7fd438f09daa71944dbd52e0200861c46800306eb8828085eee06e0606ec37e3051ab3eae0258c381ab⟩))
  (.fork 3397800125656485 3407786686676665
  (.leaf ⟨3397800125656485, 3403299271711235, 31, 0x14d7a731e05d7d65ca43a8b172b706f0949d2034585ccd622ee9fb0080f55aa8bd035e2883f404b8c50460ac462c59026d8e587c3c930dc2c51ba81794503dfd2dc401f7b2a621131a61960013b05d66a1ac835e96c27b5c24d4177df8006830592203b08c2e4a6705405a8b520fdfd676500a6519129113cdf70d04535cc38d0970eccb6cdd09d704108217848401debffb78⟩)
  (.leaf ⟨3403333323333335, 3407786686676665, 31, 0xee5be5c00ea78af5a8220f94111070cf6271841ac9b31e0a93f436c05dd607c3b0a573df4b005012906c0871a4bcc007c7460590926080ee4112e8d63e040af562dc3c6f06e1d2956e603e4dc67a4b14055908f62025c6b963b234d05a740553570c7b0f875dcaf009c1b65b802b7f032b4095b5783e008c3247102256a97330b3c957c743ea5705bd1ea221409c4900df595⟩)))
  (.fork 3407791491798765 3427029786650235
  (.fork 3407791491798765 3416951005632515
  (.leaf ⟨3407791491798765, 3412085580176415, 31, 0x818c0266032ef38828383ad9379083d635914107e9b6450a6199717c46a2c25f61cfa5cac0014c345d5d02cbd409d41d7bdd02800d58693e009ff5146d2cbfa02c181670fb63b09e9ce7a5c27219dd21145f166e6c00c27f6782d2103f6283bcbd1b3c0a169f08583f8233f5b053418327c117eaaa6b026ed04b801b11c6add113048c5b03c07e28fe2a6c28af645a18aa111⟩)
  (.leaf ⟨3412157154276415, 3416951005632515, 31, 0x86ba9774b2d1b5351d42246d814d04d7631e00219ff882d241c74b7d40d71a601e1a434355a069f46fd6b08bfffac688bf0210530b427d274c3cf39573a0f7e1e767444b4397300d9b9b20482f3661c5013c3dc494c66de3fa0104653e5c540a4092a6400a5256a7c40960e96715c87415201b9d672ee004aed156c12bf739af01e0c1dafc04b9909d507ce55ed702e3ab71ae⟩))
  (.fork 3417344892686415 3427029786650235
  (.leaf ⟨3417344892686415, 3422624966698765, 31, 0x91c6e4b1c03294a1e98480bc8a610af51a68c01872e7af1006e20bfc098ae10b0c11a744ddc821d6d58d92e408ca07810a87a0110e9aa1e4a816565f05417be1676a47d1815721016f6fe9540d2e6c13404cc5333943ddd8e6d9229f111aa420edd3f850ea039dd083922a152d14e49dcd6405a4570c2048b9550142585494cd3850d6823c3a9e2bd6a00d9baa0a057a9ed61f⟩)
  (.leaf ⟨3422724465666485, 3427029786650235, 31, 0x6087d5d46085667f1d570d638b47023d38ebe41faaac71e062d707919a29ea4feb058d632280035a4e900078b30c400035a4e9000a2087cdbc0b0464d5705bec4376804d6bcb3019cac31160388c8d3bb02eff2a4f82f959a5df00d693a400112c4b80d03401de3cc035a4e90003fbedaef813591c1790556d72b4011dd6569916fe92d5a80f15dd14d015f02777827c45e128⟩)))))))
  (.fork 3427442110739765 3746048138288765
  (.fork 3427442110739765 3584582004723585
  (.fork 3427442110739765 3507589345566485
  (.fork 3427442110739765 3468773238288765
  (.fork 3427442110739765 3448460786867665
  (.fork 3427442110739765 3436253969457485
  (.leaf ⟨3427442110739765, 3432629978942335, 31, 0x2c447352805b1c913f806955c9de00d693a4000bad3ed1f0052d0ebf01134408e500d693a4004a8194ea017418e1d100c4233b9d113b6eb4c4173d5f0921a9244f4e09e0c2cee80f9265c5bc2af02cb033516647718d683b94b01e61ccf11c00373e2a407067691cc7b71f2cb9070ed0a11c09b7a242806b00655dc6a0cd798f09423774ec4e4e7043f2779c60ea82475706a1⟩)
  (.leaf ⟨3432775405276415, 3436253969457485, 31, 0x8fc42fda30933b70e303f66099910a3dc5a5200b2ccff0a164328a4fc1212f52b90cdd925ba04b079a4a710bd726e7449ed6ac4d06534bed9c5a7be69a30fea8a62302f6da816e01cc65cf540a8a77dcf082f1fa4702ba233bf3176de804c802b49b4810017d78448035a4e900014d4184b418f7bcfd300d693a4000b2eee6680fd4a9a0e004d6bcb300975cba7ac3567ebf81⟩))
  (.fork 3436548750798765 3448460786867665
  (.leaf ⟨3436548750798765, 3442113435723585, 31, 0x48852c7ec1f9722658045b1193ce01fb77b2306450e02ba1389b1757865832c2570146d95d18c45a4735d0c3b9ec958c480e5ca80e1d67bb700482ba48d0352898468232c4007508209190308512f7e4e0f7cca4da01443ceb0418801e192467c8d89b62612d00e8423c47284605f120742c0b37c0b3813c1f2a634217ab29a00200989a70346b09dbd027d584b8c68aba16bc⟩)
  (.leaf ⟨3442625349201235, 3448460786867665, 31, 0xc98034b30366968b60656332aa30268a569d4282e06d4622a01291d06911a6df704f4d2c96049ac747931d8ea7270806d308221075f9b32bc2499720c504b084416050ca53b090044a4faf81cb70220d0cde7088300285a8a5901537210947c02ff66200cea50ac006b590504262553a520a22da1f1608430c2c7ca0ee847ad27911105f42b760872f54036e4048632556029⟩)))
  (.fork 3448680984343515 3468773238288765
  (.fork 3448680984343515 3459380360413585
  (.leaf ⟨3448680984343515, 3453999905632515, 31, 0xf8aae2a605cc594e100a87737cd08a45819341ab6ad1ee036daf54680db38c31102abe1caa024f78ad9701244dc6281dd117365076f366ffcd604af52003086f12307ce4f204f22a01291d04a708048e1ca46ba088293e0ff0400d7e7f36cc3f2edcdd0d032b9a683545b437a4cb4dd58f01485cab4002ed24807c0ac758dbb017d1db6440da9a7c6d5319819c0c056d9deb4⟩)
  (.leaf ⟨3454201499260235, 3459380360413585, 31, 0x4e1bcc30303811950c5cb57f94404d0440f0c4322855ce168c878be87fc8b493909675eff0c6f45311c607bb72e44003ce9da8806d4a7cd0c0d756374a2693d8e6702608e556c09265c8314638c64b611450d60b5c0285a8a591df2b43ecc202679bbc00ee6b2800218711a0000d1fc8074896e8bc7f01578a5fd42540be4001cf98c45c4443514169106c56e6844b6e7c105⟩))
  (.fork 3460007350260235 3468773238288765
  (.leaf ⟨3460007350260235, 3464120553433515, 31, 0x23685e8a40f3efe86dcbf5132616000d39189c4d1c151ad01e03a7eec11bbc71a916d43d2d503752951e4164786d3500b55278e804898e9b5c0f1a2fa700a126995a85e886371608242578e8299bb1e42028101eacc3955a433303b266f9102932d27d90db28d3cb41edbbba2718cab9f680000708b9c1bb835dfb42f7fea73c155bbfba7c26c3501a90d52555ef408a67f8ef⟩)
  (.leaf ⟨3464293101413585, 3468773238288765, 31, 0xe3282ec580ac1f2fc80017ff2c580566f504cc0e0cc62b802c8926af4248b4d4040de6408384177596d660b190393ecb8cced2e4185b4490c4221231a9a047c29fc744478efb1d06fa35c4d432a874a8501763aab181bafbe5f30289dc0fe03541bc92804099d5ab450df1a54705c972132414be8d2b9057c491200071e7e7371a42f237b8ce4edf26d115e883af83d7b2495e⟩))))
  (.fork 3468800294323335 3507589345566485
  (.fork 3468800294323335 3489319529042335
  (.fork 3468800294323335 3478801410750235
  (.leaf ⟨3468800294323335, 3473709478823585, 31, 0x180d39c830cc421ad3090468ccb005d3bd50a0f1839e8750f3a6a7ce8213f8fb4919769a35000512e30e804176d77c8551436f040d9d6033600f897b58710841d305c4f83d96fc0eab3fd59819a1d9aed036f49ca88154ea12da0744144030148d6c42c0b370d667c4ae64b0c22b1b04c3881a1a3868303727474740fa3664f8299b84d998217a0c2a3125e6e4e0c246d77ccc⟩)
  (.leaf ⟨3473753403323335, 3478801410750235, 31, 0x6a788420453a93cb813d0b5b082537a7731c0e28c62a3279781ad4426df5aee41c91402f901c19da47308f7ee4b54945c23d2708e3baf8109b2794e40011d9417c45e588df3618eb29bc847b8e9d9340909e995c81590e479d0bd4cf837c076748a7e0936461cfc27cd55888068cab16189d3b42a4709903981541144512021034a5e4e03c7aa9c5a0472ff94b84837a71e1⟩))
  (.fork 3478818106576665 3489319529042335
  (.leaf ⟨3478818106576665, 3483253303323335, 31, 0xee5be5c00211a65848003707852046d3fcb0807491809200582ebfd002895c151051ddaf484dec2517290aa8ce2a3873f08817300b7f359640e77c5e5e0afb1fa4fc1483068af13f3da83042cd77b67f0691bf3d9849fe079de2a6891b0a8b164115bf299bd1a15457dacc5cc0519e433b82e1d1e50d022e8bc7b8792a0dba011cac339e00112749fe00650d33a013e637409⟩)
  (.leaf ⟨3484023432333335, 3489319529042335, 31, 0x22027e5e1276e618d14279d250e80b136394bc745a2452b0d218ac3a4058e49c3a04a89fc67526573f6f005f2be902c13d8e4a051490784c281f462cfaa0a44d2db440e51b6a0a0bf422c6e44669f822d013011831c26883e9501b4c142fac268ecbc8205ae608e80f9a024f6b058f7c1a0c8eeadea07008f94a5d81c833594505fe70b5d819951ae1d059860a21c93dca2469⟩)))
  (.fork 3489415674349765 3507589345566485
  (.fork 3489415674349765 3497786686676665
  (.leaf ⟨3489415674349765, 3493961323686415, 31, 0x6729ca89f0ae571416c1a9823ccf000597d9ac0fa34abfc0cb4e85c886d7f4b27a0d28337b7416f13d8f803ac2b4b7005516e54d0a9b0355c02f00d937310e1504cf01dc7848cc05b2bc68c0139dd1eee00d2ac14e40703dd360001062f58075ac148c1198277acc020d05b82c115180679c7ade9bef20b9fa3eb3c324a1e1413d4fad44d8187c651930cc40c37ac92790789b⟩)
  (.leaf ⟨3493971523301235, 3497786686676665, 31, 0x271508294016382751c085b440500861c468007f731b4fa096e34b5c416574fe6a06bd2f5e482647a34cc0b4628a95c01903b18911aa3547a44e52cc4ca04d022f7402bd83f96d1cf6252f7016b9823a00487f99d1c019d9f8be2de92cce200c453b7e401767fb7d0695f2bc4803224aded47baa16370051811075c0026e3e4018ca712b74063eb68f0093a5780b03ac10abfb⟩))
  (.fork 3497800125656485 3507589345566485
  (.leaf ⟨3497800125656485, 3501752619042335, 31, 0x4f7b333e11f048bfc81b6fddfb50d442754904ef153ea407cb80f0205735fdcc108508932d0076e3ed3d020443274c0a0e7e4f90fb9f3269817652e1631b8fa603246e5aaddae18f1facc5800376565f0729af7104066a41963232e53173c2bf21f01f0a7d56f7b84535cc38d195fa913845f2af327b0b1601239c3251cf4e90135a920501501efec0003b3f946403266cf8b⟩)
  (.leaf ⟨3502039115656485, 3507589345566485, 31, 0x29929b7d0062346314866f9547190be0257f584471d842c078c5ea78c0666add0b160362e66800793c7e309d744f6a01b0fcab9609c94479e40e30f4ca4030ec63d04699696b81064809163849cc2e90602bc1a98d41fbfe6bb1227d77797419fe3813614d9cf914c83599a4c01c930bc960188e9a2f33215b0cbc83e814b27f12283b4d6c7d191281f109e012d98e9a9c0d17⟩)))))
  (.fork 3507695572854585 3584582004723585
  (.fork 3507695572854585 3547061323686415
  (.fork 3507695572854585 3525667009357485
  (.fork 3507695572854585 3516134966698765
  (.leaf ⟨3507695572854585, 3512550786867665, 31, 0x26f60bd00029043375051929d76817138b9de07146d66ac125a38eab41e72731eb0df9995cd01d73d277f0093dca7881ff295fd22d294ed4d868cb381e208144519105786edb3d124491bf646b71c8db105adaae2ec36dc655930484f4142003a4df29412c676ad6c0a13478071ec33566503c4a46193085c0b46b01a9a540fb11ebcc3ee8819777ac603b96f9700130b8c300⟩)
  (.leaf ⟨3512781776313585, 3516134966698765, 31, 0x21618007f0f741e123003e490efd0f00054efc4b7015933017d4182540fd4770bf18b20c32bc42e7e2a9d04da2683981433c00b6016d43e7ac5599cf352000a69997c37a3bcc7710ba2c04980b774b8ae192a5648480660748f10118625bc440577628b08c7e850800b0c383230bad631cd81160d3d21136d389b4c08cd85114045119e4181b855cf64094ffb349c6b7f2b788⟩))
  (.fork 3516491988823585 3525667009357485
  (.leaf ⟨3516491988823585, 3521609066264585, 31, 0x18cc530130b882ea0b403c4dc9e60cb7b1d93813be4c1240fa5163d703e67a800f03cf36aa7c28d90c8030971c7fba80c16675bf1480c027246b0727dfb07dace222022acf67ce0dffb42b5457a3051a115d92c9ba039b1d43122dba58bd7c52d87e68e0c0649cb9c0215ee3130f43f7cb38128cff92109074b6b9091b24c4201589ed218c793081c8a1fdb4117784a06dd6e7⟩)
  (.leaf ⟨3521685406632515, 3525667009357485, 31, 0xe43392fbe0c87e50b605197dddbb13b10ff3381810d202522e70203281ef5fa979169553671405a6da1eb05e45379881f64abb321664382cd004509648101c9ad50b43691f1efe0b85d9cc5025d72e9eb0302e8713c171586c5309502f90000646c8bda00ce1080bc4733f774800f4dd0bb80f04a3e5b218940d0f84e053b9ca0606b0ff9801b882ff006d49f3dfc16394712e⟩)))
  (.fork 3525835971957665 3547061323686415
  (.fork 3525835971957665 3537112270176415
  (.leaf ⟨3525835971957665, 3532276825264585, 31, 0x856336f600345e3b8a47144fab371eeac8a1a00159eb27e0b48f04e0c07f0a5b0c0d0f8d829d28428b5ae0acb9210f00fee053342006dff1a803ce56f050b1457c81449a22582328d4eaeca03122af2e324f6da479c77597501e07de6428a4076ace63a15b008ba843928fb12214fb299ff4893ee27e41ed1cbf03809edca2e90657799ad40477f79e20bae300780d2ac2cbee⟩)
  (.leaf ⟨3532450005632515, 3537112270176415, 31, 0x5f4c62b4608c26120d8e59120d0d139e5f894400d71c1d80f08ae108416139ab2201dca40300128ef77f90411e2119c931c42013081e775b646a2b428ed1b25dfbf5c2e02f116907a07b9b64ce9792c1906a22e35f02002bbccf0637c2a6842f8f4fc3e024d2cd4b41b32d3072003465a7c05ad64cbd10f7f8b6d94411aca6f60a9e84492c0a6460d470773ca31c81ad80e06d⟩))
  (.fork 3537287201413585 3547061323686415
  (.leaf ⟨3537287201413585, 3541937903188765, 31, 0x721163820385fc64d4b13a6c63b32d5b9b2cc050038e1118ce9e9cb065c13183105e94931fc13c5a0e1b0b5ed382400ed414e641572649e348cb27cb1e0e1d67bb7038779d08a1b76b806bc63fdf2cc7038c45f37814f4ad2060541d28c9801ec630cc039c8459dc52f07eb7914308d4c6c04094e1f802c9dfcea83052f3c620f3cb54ecc4b255f3760281efd2b419e10900b⟩)
  (.leaf ⟨3541977389288765, 3547061323686415, 31, 0x690dfbeeb05dbffebf4132ebdbbc09265c83143823e27d50d7b4c62c81344e6ba5029122fd182935362c600a16a29640c66514cc078fe41bf815a1572070d48a6cafc0be6f39f715709aac742ee79cd152a26a4eebc1f0168fa709bf86eb1810615863802101e7468c01b135140318bb0310e95570a7b1646bbe700a5a5035ea162e1687700ad4d8c55012a5cbb74cc4d709e9⟩))))
  (.fork 3547093686650235 3584582004723585
  (.fork 3547093686650235 3566374622132335
  (.fork 3547093686650235 3556007914160235
  (.leaf ⟨3547093686650235, 3553409355566485, 31, 0x1dbcd9bff1646d94110300f678e4190b33e07419d7ad5a22d89c20ad43eb50e00306e581ada03eaa7d8f228f3fb38d401e51262913d44b2d206c88939d02beb791b90a4c950a11025c8bb4d440aab9e460372eddbdcfd03bef341742fbd0f02207126760b68c7892c14631b9a704e912ce105f59419f70268a569d4436e99b45123804aa908b5aebed60b1f131b7c2feacba2e⟩)
  (.leaf ⟨3553489394323335, 3556007914160235, 31, 0x947d3f33045000094817fe80b0405f917f834136fadfd10047c25070202679bbc0bb66deb6c0b32682ff0f8ddc2f7c2500fd348052cab8e6c055e297f50bd0aecb38300bf779a07c05a3e9c0b774ce550bd07a12f4068a1e6670264af16242b4bf3c7f0aa6cfebac7b9bd518702122a00f007d5e4c2302b36467cc00c5976ce0b097ee8cc41a0015310986742b4c2988c1f21⟩))
  (.fork 3556043638249765 3566374622132335
  (.leaf ⟨3556043638249765, 3562320416632515, 31, 0x1124c74b1112465b1f4854bfb2810e34b1bcd42b8debe9606228394d801d0bcc621410065f9421249b0bd0b60f33b54015caffdc02c88ee63813ed51aa01db8bff7409aa1995190755767434d4fbde54e1665b45e804d7a89623015abee0983387d225435cdcdb63d18d7fa7171f963dc3d07f5f5df121642343c001bb2f44bb0847f1da0093aff57b800a16a29640b827aeb7⟩)
  (.leaf ⟨3562360956532515, 3566374622132335, 31, 0xa50d3a0b0df84a7cec2bb0194b106e3e0d66889d9d3e1f073092a39415f12448001c79f9cdc4a879299710fa64bbe836833a4c810a4ce417caf40b2779050ff92f7c2b9bb39bd00fcdfc18423685e8a408064ba73876182f04219942ccf9030ba8b5f501796064b4204b898080ce874b3081b5b9887200cdcf364c1beafeb560a12dc936402090fe6c1b83f4d5e412263a6d7⟩)))
  (.fork 3566482174735415 3584582004723585
  (.fork 3566482174735415 3575223517313585
  (.leaf ⟨3566482174735415, 3571029664276415, 31, 0x55a642035041a5505c8325ef22e6074349379456fb98f8526ac44d81ca4badfdd805783ac110d092eac550161e1302005e12c7810030623fd0273057f2b07d7bd60d03979a6e1117dff3b18838bb7b527005ffcb1600c8ce73970243bb36700e0cc62b80051f1b410114a64bd0152d1b5b388b5b990de057144f2709290a7eac14505acd14035e8598d0381b069dc2485b0dbb⟩)
  (.leaf ⟨3571039240057665, 3575223517313585, 31, 0xbf5eba4f0a686c2f542fa10b83d248fb8b4b410399fa3003486da2ec0554171521cc0ede8f47cb7ff43b035af597883299d0838008ab6953804337eba316cc326208327ec72211d3d6450a031a25e12708e571547c7a95b74b422306dcfd435d7fa3e70d91c27c101d79979aa0bd8a233281ab2633090366d6db502353b07570152594bb035753dcde06aa75a3401143568e3⟩))
  (.fork 3575285966698765 3584582004723585
  (.leaf ⟨3575285966698765, 3580279516632515, 31, 0x386185d6a0273aa0820612477b3101b60797384ec390aa3073bc297909558ec179283d2c592c94de9dcc708167591946d60d3b4b164c8a6b709eb7e85780273ddcfd001c1cb6cd088c4739900851820d803133333cc2a227ed4b0823f0b1b400040ffa901cc24dac402e29febd0dd940836c604d31a97266645fe7050910d1a106cacc75ec3ddd74e3a0b0bc49ddc3f4f6c7be⟩)
  (.leaf ⟨3580487831057665, 3584582004723585, 31, 0x30c3c9260e4b2f99884a6db36a7082d09190005e0d550f0a29a3c5c4217c0e3bc1364fe8ce81e3363c85109479e6e809b3ce2d61b2dde64c4030aa011527296ee81019f993a2f01ba9e48443cf79537104d9741d0468882457a04ebed1ed4307781df603fc3d5f6808e3036420e90149c44106e18dc21901403d8826ece40b7101ab2c0947ff66384b15106e09401897a851d⟩))))))
  (.fork 3584679325698765 3746048138288765
  (.fork 3584679325698765 3666180664276415
  (.fork 3584679325698765 3622794097576665
  (.fork 3584679325698765 3601522765160235
  (.fork 3584679325698765 3593655028042335
  (.leaf ⟨3584679325698765, 3588851728288765, 31, 0x1f0304d31101006d98c061ea2e4c041df0f5780ea121c301045a2de400a245cd4d12d1e54d6432e95ba1f0497bbeeac914eb41e91c49a96e205c8fb55ea01c8ca3d10064806ec50220fea0dc0cdc149bb05ae608e801450af90b050ec613ac04db2f3b909cb0257545846893811c267fd018405a635550116f84708125da11de0a9268b8f49aaf2e10e0dd31dc3b8a8bb5911b⟩)
  (.leaf ⟨3589032765160235, 3593655028042335, 31, 0x424a62f0e29fc686c8c5557aeeaf102fce97ac1ead16aeb1f589a5cdc260cf4f0b07b18551c80a5b684220abb6f3dcc25b82e2f100a94cc73017d2253180e476f95284f31332361d7899c92010e5d126337032b8d581952428db089b3d2e5005ea5855300e6ca27881cc4f283f1704ffc6140ed567177015fbdcb48e6f6d68cf01309c8e28035ec0f8504a5e6547c23f9afc4f⟩))
  (.fork 3593743203132335 3601522765160235
  (.leaf ⟨3593743203132335, 3597552989260235, 31, 0x4295697d0108f8b2cd016706659504232d4ac00cfcb6ca71b467976547f66191a209712fe2dc03f9e9ee703c3141f44144cb4f5e032386d7bc13237dc6804ae9236344dface1e705ae608e8013bd860050af25561d90759c3d32012ae90d1007dd874710989b155f411c80142612383ec49c0f3a98a7d0cadd549e006ba97aac0e25c9a9244cd47296d0a0b29fc04373de8c53⟩)
  (.leaf ⟨3597702659942335, 3601522765160235, 31, 0x1b98cad581f38f9e76427aeb79140c218cada046df968661465d24ee0196b843ab06705d0dc40f7f4b710083b6122c02cddf17ed099605a4642166df3310a070af31418c58a73e35db1b3ff82413d08270727b79c08574fd5f8b0a75527edc03632399a0c319f6aa41c3c7949d0301767ee84f30d9b3701c4b457100c7b3fe9b15c14e1d2415eeee3d9020a0444241f4d69f19⟩)))
  (.fork 3601546669942335 3622794097576665
  (.fork 3601546669942335 3612858253032335
  (.leaf ⟨3601546669942335, 3606488315556485, 31, 0x400c2aa540a6171758c1a4b71ae417ec2ff8c43f13f6933145ee6a4701d80b7b15203e0e601d007aec4c200c058ef4c04837a53f032b46c7c0078cc4711120a8f4f34d719944e4011457b8301821c168307446fc2b406b8c56cf0f84fbea14143cb79710cc7310e743d55901770592363ffc441027255102855f70061e2c25670ae0ba7a8c0f2e913531d27aa968433a60ce23⟩)
  (.leaf ⟨3606803101413585, 3612858253032335, 31, 0x14884d745d00a28a68102871eb72d16b51c0c98006c4a6981261c8986c2f68f010b06be40013453f02ec4304782b8db49fbc5868e084a128aa024774854c0c92a6c1746ae1c79f100e4acb9203224ba2dd04c795300852b812704563a7685dc1fbe9cf2b01ce6332040b1263c9602f9c95c4443ce711ff079ec4fad835d270ae80ac6cfb6c820ba8f36f185bb2346d0cea70306⟩))
  (.fork 3613052330057665 3622794097576665
  (.leaf ⟨3613052330057665, 3617866066532515, 31, 0xa1b670e4096141c5286c8f4767307451ff1719efc6ae791d12d77754178885c4f2833ef2b203c7ac8ac802a4f7d5400075f525e03347db374392af436a1006586298931c42013011291f9184a15b3b8e026f34d374475382d6c0796c03eac0a891bbf800a131de80119b316550169becbbc1895ad3ee060399490c0e82f539e258b6d1acc0c4f36a9b041b1f1c64477a713cb⟩)
  (.leaf ⟨3617942014656485, 3622794097576665, 31, 0x236fa88f312c1dae8d8048130aab1198426cac4c5a7abfb20350729f4167d1c09828c633e8040d28ff629391b40217421eaba64202a6e5b2a820104afc9092e3ce0386b25d15890199e63abceec0fca800522ba47f412b6ab4f50a71a014b43cfc9630a0306ef811c066437c4d11f7e712c019b562fce0cf2c008bc2016a7ea70781112ef81418391141d73fea7980e51270d8⟩))))
  (.fork 3622824465666485 3666180664276415
  (.fork 3622824465666485 3645483740260235
  (.fork 3622824465666485 3634667085343515
  (.leaf ⟨3622824465666485, 3626944313188765, 31, 0x50b6986d1e0f3634981e3678e050385f287ac84edd5bf2205f6abe8c13e44a08b195992120c79aafeab9099d0103dc1e8a302781076fd34e007364ae8d008c5d5c5c1302ad5d502864c48388696312ad0468e04ab84b89cfa5100861b61b40bf3833bb0df8279f4c002ab6b260976e848400f70cea7a0169b687ac0620d26ec045c1eddd82dbcc5db4384c2675742321288a2⟩)
  (.leaf ⟨3627303343735415, 3634667085343515, 31, 0x5d2bd7cd412048673744c7098e8a248cd4ce945ce4eb0a0046c5f0bfc08507c4e20542e320840dad6c19d06f076d35ca00052be349a4117f705e3cfe82c1f0803c5d81faa9e82600567ac9f81b01fee7e54403b6bc460ae892e50082367f7c89807a8fa280fe604cc10125d2180997fa4344031c2e6860c1fdfbf3c1267d601b5648b1b9ac186e7e3e5099c51a2fcaf0ca2fe7⟩))
  (.fork 3634730795676665 3645483740260235
  (.leaf ⟨3634730795676665, 3640572096811235, 31, 0x8e6393374062e132b4414c3015bf03b505399045cf44b5803a1e38f9072f38e2e82dc35259542b98d3b6705d4eb3f800ac6239e702e97228e01447f0aed099b400908799f16d9d13607db39c3c038dace1d1c45638c7f53295a402f8d9ae9c78ae66bf017a8472d588a1bd16941cda7f25085d972c11d16ed9140780835a21f110b6f210d887586f9a709ece114f017e982b5a⟩)
  (.leaf ⟨3640640387867665, 3645483740260235, 31, 0x2db1859151b28d0c57409a47c0c106b5e309a413ae0e9ec07c05a3e9c26fe1bac60b6e8008a08a9df734d08193b8bc489f7c8c5b1af024fb90591aef9c0056f6af2b025d0ba93c0a74558ba8404546d1815b53a9abc0859cbaf700bda2698882f8ff752063131c8f83af6573c10d8570a4a82f5c0ce4415eba6d65c023510f5423fc4d1e9c51e44c9240bce692ec01d587b8e8⟩)))
  (.fork 3645540903423335 3666180664276415
  (.fork 3645540903423335 3655719296954585
  (.leaf ⟨3645540903423335, 3651078786650235, 31, 0x2a1b48ab5043918bab8167b8aba60ae7b3e78879202aa5a20c9f215c03b0f5d675093f8e4ca050cf754f009b3488dfce3995cb140e6b49ad9c5c19fe603259419634c614ce912128f5fe456806cbf0ec2123b6c3ac0311061ba50af17080f4299aa69b11242f2fb1410e583b210cc2e05c1085c1e70ec01fcfcdd7c3c5423907038db895e40dd492ef2150e4e19340badd9afc⟩)
  (.leaf ⟨3651392159739765, 3655719296954585, 31, 0x7481111e1197d17c18185eeba110dace363f40bbfc1b3b0f65e45e84309a902b6015840bdf00e3298d0307c05a3e9c4cb8f5fbe0f46963638285252a4e0c72ce4c0c69e40a6d60ca5398524011ed44742adc944e0c601277dba2452e09a9c5b8c652ab089c0ae2940d1de42c404a6fd2e68247406525078831e0b06906f26ce185cf6a1d41abcde75703ec131d1c0f2f23dac⟩))
  (.fork 3655867738249765 3666180664276415
  (.leaf ⟨3655867738249765, 3661158920750235, 31, 0x86657d9ce129d18ea5c20b89440212c2eb0e984f5a1f0a014ffe2773c06fad46a901d27c37284bc78ef010c8cf9d38c5996d17a0156917996030c8f8a450629ffcf6c30f44f0421faaf8ca7c1f555acc01ce449fd08258adbbbe1ced264e18305dd70d430e6320c6c0e4a0603b1801d69fac40234eae90192717c7441b52073200daa50c3c31296c22314710328c001b1e2a7e⟩)
  (.leaf ⟨3661377749739765, 3666180664276415, 31, 0xe953ee951f0bfa8e180a146e0030129b0eaa8f9cce2e9d0d9f03fd5c036da2e4534a75f9ac0177cf7c9d01296b515886fdf3fd0044488aa702070e77260976182700e8fcb6e64033ed026a40277459e200ab5e48941f9a79af1009d34f5e455382364604fb8497c03adcaa2760ec8caea500ec810b2e00740e6e14726a739310b4d78ae106b07e49ae0ae37afa581fc8ac581⟩)))))
  (.fork 3666225633686415 3746048138288765
  (.fork 3666225633686415 3705609792686415
  (.fork 3666225633686415 3686332988823585
  (.fork 3666225633686415 3677286482686415
  (.leaf ⟨3666225633686415, 3671709138288765, 31, 0x25fcfe1ec0a9c82563047bd06e7d063d8431fc5177417d5161e32e93c65eb012d3316349e6ec3bfa7348b219f8880e0d4bb0899a1144d7d69c1f5ef58340fb7efbbd8062f192e914970b3c880c9b981c102daa4388c10fdefcaa05bbdbc8904b485161002acd357d86a059b58e0e0fd8bae079c2828750f617533f00491ac09015e76a63a8501e10ffe03777ac5543780a53b0⟩)
  (.leaf ⟨3672070335723585, 3677286482686415, 31, 0x838bcd32315ad722f301733a84c039b5d673d8ebbaf7d520bc736623858c2967ab001e1b060c195cf17710d73c202381fd175b6139754d47b0246cd4c4d07d5a4f8c82570eb78819f016a73839f4653530c398915e414b5c52c80950b5c3dc114a64bd0040500b6481b1739e1b03bad725e0464cc6cce009aa8b17420baacdde1ac6522bb00a77609010e956e10581b772f1fb⟩))
  (.fork 3677334203132335 3686332988823585
  (.leaf ⟨3677334203132335, 3681892134839765, 31, 0x5c404abe0960a8e55802dabdb6716eed186b452e9e4c3a1e110905700adc9f0922328b139241e9abf7490fe536142010d1f54b8038a0f7208090d0f0b20505d2fe1c73690dc75016ff112b02e3b6fe87180569e0c00c4df677d1a087d156410d8df9f1182a9b171c0761881bf07fe4682a445faad8bc220c16f37006beb3f6c053cc076d06f57f82230e61441898739c74c0b⟩)
  (.leaf ⟨3681929416632515, 3686332988823585, 31, 0x2bceed1d20200942b0cb9815ee7608925a7e28004595d20025bf61a6c0e804df4023c8c417187da475660057cdb0794472ffcaaf1c2b0677b81088be607046297e30c40debbd4f07939ee9a8b25ad3eaa015c8ff69458b4010cb0a1881919806d38040103ca231d8072bd20a660183993d7c33008c7b102e39bcee845657a08200dfb22ca07e6811e430527ee1ac802a687db8⟩)))
  (.fork 3686345455532515 3705609792686415
  (.fork 3686345455532515 3695039947954585
  (.leaf ⟨3686345455532515, 3690483371711235, 31, 0x5e94ade4702be5399701f8b604550ceaa9f2c439f747d07247c6eed647794b09cd08f93901c80a30da6260b0d55934c244bdc1d70e5e0b18b82d2673f160880de9808079e0ff261502202a3078dd59c9e037e281850da1756ff118bfc497100e019787903370526ec16b9823a003cc3e0ab8075b207ab099b33f690026aef440044a1f665c0406ab1b0079f47882839c96b177⟩)
  (.leaf ⟨3690876657666665, 3695039947954585, 31, 0xf36eff40049444eae40b5b3d2520dbf9f02846b525c9af0a1397878006ba97aac0beaa0b1c828cf7a87d0b3c66fb1c22a729aa5009c1b46983a52f9f09075045a6c40397f18d70026bc7f700723b85a10ea2ee264447db31d9e1a879035e0562905d3417f26bfe2c94882f31504e28c805c09d4ca2bc0145f05e7c0a5b6842228587bac7802d913174339d6240142cc4a0adc⟩))
  (.fork 3695290933735415 3705609792686415
  (.leaf ⟨3695290933735415, 3700399153032335, 31, 0x14b0224d80144547a640f7f4b710048fd45fec0eae330b5092d660d2c31c3762a10591a11288c23024d04077d4309d4400646e312600a13ad07a3b6489716cdacebc45de81edf93811fd6f8c559f5d9601c26f2aa0c0df80ccbe0b700255dc26f3376620bafa1022427fcbb58c0cff9386d40d8b419bd069a1a67b85eabe62170c7ea0799c31e4a4879128909d10c03f4de632⟩)
  (.leaf ⟨3700490544433515, 3705609792686415, 31, 0x4cc7595b30629ed51280d64d558d253662f18455a435f531b9e5cae707f75b77e5099450e8602a853fa4307eef62b9c1b2c5f2ed030feb0f3c603d7455a01b9fef5dc6c26836d1057b633b74251796c4b0389192ff8019e588a816bf41fe1c8b04402f107d5c38e2450b7cb06d2dafbbc09c14277211a289cd09ec804c60aa4114b1d680880dd04f38c016dd46410433fb8849⟩))))
  (.fork 3705716405276415 3746048138288765
  (.fork 3705716405276415 3725862101413585
  (.fork 3705716405276415 3715098874343515
  (.leaf ⟨3705716405276415, 3710490544433515, 31, 0x1fcbff92d07004e01688ff5b0ddc001d6df7fc0cc0f9e73123570749c0df02bf5c0aafcbd1581a08b73521762f522482822a771308525986f412034ef2e0a106154f8258ff14a7062ec098c46b6cbd913030529d2c47fe1853231cd5b58b040ab95d9050b3819e4dc38c40316b034fe4a9f4286390325116d1b9abc34d87f109166991e3a494c7bb40c358b2e0aac0e8ff774f⟩)
  (.leaf ⟨3710516909357485, 3715098874343515, 31, 0xf751e1d90371615ae8005b878652439c4e02c4cb9fe77b03d51a3cf81645125580bf9ebe3e43b71d27b52554f7fedc0357ff3593563e4a35c08ba039200fe4a74394053d62e9f04aa3d190017fb346620e3f4ab9e00db0cc53c02a7b8fc1cf25285792001abbce10826b5798e0e9de83d6c57bedc5c60867deb93c1ff68ff7609fc8686b02ddb4ce15075b4e08542ad9945a1⟩))
  (.fork 3715258785443515 3725862101413585
  (.leaf ⟨3715258785443515, 3720194163032335, 31, 0x13efe47f90323cfbd7420cc455e401997319cc045281c83019930ec0c3f903b94d09ab54fa244d9868b9a1f4f236f544edbec2140120770bc0ebf073cb4176846e360013344b840957ff8b141c4afa3ed00dc208578644eff12c0a5246bec446c3d277629ce3761d849268181118d20d37002344b5cbd1fc3be5f9041fd76079046dcbd92c03045ea7e1818e2aa1c466572f02⟩)
  (.leaf ⟨3720294928042335, 3725862101413585, 31, 0x19a11d89d3e84b48290089f11cfe01e216fc3810fd55a1f22153a83cc67a68cf810c24c957684d65cd842005876138c0ace1a95400e6f866781c6281b020dbc6f8500bd4e486d41f119c54043769ba8e406167d1a30209f557fe040747aac87042e5fc32fb63153b01a9ea142623c47022e41e3b5bf4608720a27ec1a803ff0a01536e6a0c883c192cc09407a205874116badf⟩)))
  (.fork 3726109920750235 3746048138288765
  (.fork 3726109920750235 3736184809635415
  (.leaf ⟨3726109920750235, 3731265628288765, 31, 0x1de2a9a330af1ccd74828d2d57fa0879e0c1c075a564a7101aa517f452c1d3c4c21ca95e56d04cc35be7a051956773c1410a4c8a0cce11dd5c251a80360028d52eeac9d7a1c5791acd4f6084463e215260118a710ac140be1fba045ad061e4093fb0fcf0df69d304003f040c4c0861c4680029d087acc07a53d46a077526f61600b44c4a640cb0644ab3c627c6af059536bf0e⟩)
  (.leaf ⟨3731325128249765, 3736184809635415, 31, 0x23e65896097d174c8cd43e879fc0253cc806c05e23646f00cf5134dc42b9c90a60dbdd9099808fb024e11320196aa827b38453c05a2e0d650015dff5c605eef9038cbb1099d51030b09b33c29647b4fe1162e438e462ad2500c187bb3dbf800d87524101264f926c0f99d91451118aa40307d27956d601990df134ae813f3922a3e4fca14327c3201717d521a6001bebe2660⟩))
  (.fork 3736552314556485 3746048138288765
  (.leaf ⟨3736552314556485, 3741526176650235, 31, 0x68dfd67a70ba878eb880e006c4f90bb6a7b6a8584625d1d02bcb7971c12659d32104d0fb63f0124ab8c7c05dc8a9e54312a4f369036154c96cbcca140be139ce1950823590b69f1903e5ece82bd1426760d576c07b440a85feed1aa9cef5a435086a6b10caecb59c87f0bebbe5050d5c23644642df6e30861c4680007b6973570ab7b74f708ead09efc246f779f4422488c507⟩)
  (.leaf ⟨3741543396954585, 3746048138288765, 31, 0x4af04c9412a2c17a002c10039eb02ebee02e4280c033140283894cfc39d2963a3098e3ff31c08efa100426418aa9344445c8e3806aab945b4d90a9852200c14d859816d6b692600463434182aa2f18f52616f48f881fb851dd10c7c8b8cdc1f6a04ca90d65b999a829e19fca11b4e245c981c7b937fc224232ca083bf2a33b212a953d7341b59f161b03c486fd5428d389665⟩)))))))))
  (.fork 3746193564188765 4999794193045415
  (.fork 3746193564188765 4374447685443515
  (.fork 3746193564188765 4060056757666665
  (.fork 3746193564188765 3906019453433515
  (.fork 3746193564188765 3826228749739765
  (.fork 3746193564188765 3786069656766665
  (.fork 3746193564188765 3764706495839765
  (.fork 3746193564188765 3755860637954585
  (.leaf ⟨3746193564188765, 3750976349201235, 31, 0x56f0d3a67024db820300dd5a036d04152c9f346d00de2b60c34d56bf406eb0eecc0557598d5809b081c4001756b7e5d3e2bb1cb21832afedd4613e271381bbc2354305ad564e5804aa3ca66442a79d7b720c9e3599c2310255b60b528d82680b5cb8a67042c57a8ac653e6cf8e0776cb25bc3c3b287180bd0ec0ae8198689a4f164823f29817d20574604e6621bc4123ed82cf⟩)
  (.leaf ⟨3751033366313585, 3755860637954585, 31, 0x214b943d3029e99099cce674a0432361d3933c12fadbce51b42fba89414967e09c04eef526c8153c96c2306a8f435ac01ead197504bfde33700c6149d8212a0d1f1e033b3ba5bd2adc944e0c601277dba0dcea665a42be12b51b11fde9626869618c32801fc4029d408a749c3e027d2abd7061fe84dfe00b23f8b7004098dd6e132f7b03bc05154664e1f362096b494d858fc6⟩))
  (.fork 3755978850413585 3764706495839765
  (.leaf ⟨3755978850413585, 3759628795443515, 31, 0x1f75f147a074284dd04066136aa60f9989e81c0ed870b0707ebbcede41cc9d671411efbd712816887b6b50894b575c4080664fdd01a6c50bd03f60f1e2e0fd2bc51c41f555acc019cb6a12f02fb638f55008e089bbca2cf1ce7f0050d4d76c37f481d1516f70e13b42fc80e1190a0e22fcfc02a35d42610dd5dd3048822351380365b933b40b68794e60f3da0e30c08af92a4c⟩)
  (.leaf ⟨3759832214556485, 3764706495839765, 31, 0x240654d4727dcf8b1a810577146603106bd3bc38df8259c46ee004be8373207990006dc90ca016ef8cab000cb6ed7a40a9f7e9f603bad725e019ab6e83f1023daa9fc47885740c0b9ddfa3f80ec810b2e09d352646c363a2784c2c097d3ea040b16237b285fba04b43fdc02c1f0126251bb41e582901f120f0e9e344012b6ff31694c5114c02f509bce1442a008040e44c5473⟩)))
  (.fork 3764950061957665 3786069656766665
  (.fork 3764950061957665 3776915415264585
  (.leaf ⟨3764950061957665, 3769842600739765, 31, 0xb2de3f9d1331b4f3cc395810f2c19f0582fe81eb292cba184075460c1207b51e4028183b08c4d84ae2300cc02f898c17d0d23330a9b0355c0174d5f8dc14b4c4acac33b28a34b0f87327ce01044e89b90ce10a295cc7068ee63176348cfe04a01dd6cb0af5c74f483dff66ce604c2cb0fb01b6c9f4400549a612507ee75d1ba036ee068ec671ec932d25b7cbd0c400a614407⟩)
  (.leaf ⟨3769998284301235, 3776915415264585, 31, 0x36ab07000090650780c3fc5e48dd0c9656274516f2745bd30dfd4e8ac29d1aecfe080e562a58b492e47900b73848f900a93df5501aa8c2e14080d169dc507d36637ac69ae4f90808dcb37b78261fe83e915959fe0841ea13406e0ff3c0fcec6602ec5190435a032d0791f5b84d40757f9ecc37bd87baa06dad78fd879149d6c70be48baf78138a55afd1b8e0b24c45055111c5⟩))
  (.fork 3777069656766665 3786069656766665
  (.leaf ⟨3777069656766665, 3781991893423335, 31, 0x104cd097101be5bebe43cf3ff2a5112686c79829d7c38d6392acce12817d7307e10a4aaa1a281a4703a5503c4e8bde4479ed1dd905a43179e01f12c833d09cdc4d0b409eb9beb6043afc0eccddc816df9056e0a28a080293752607fda3fdd83c2bc810807a1003830476fc6b590fe0fd9a0c08a7e20cf11b0cdd3d81affb4f1a055a4e63a847da2089011633ed5a4d62990422⟩)
  (.leaf ⟨3782059756766665, 3786069656766665, 31, 0x7020a4ac0079f40e300289a7f6140731e8e0304053571be00bb14306452b7e533a04375bdb6013fad7a6f10ec17040804dc0f84b0445d726681ea1a6c3d25f3cd24600171736d70883396cec22c70ebe30641e5e98405101570b085eecddb8039be34dd0dd8339d44246625a1c13f2b12d7048b2667380f75782e78497164e963731b812ec16ebd463705418141182930d0233⟩))))
  (.fork 3786481644839765 3826228749739765
  (.fork 3786481644839765 3805337508357485
  (.fork 3786481644839765 3796236580176415
  (.leaf ⟨3786481644839765, 3791558685443515, 31, 0x51f7d9a3225ca5acb423213f8a40f15e07d303b40e779d02daf7c2a459bac0f081740d52a3003b4e4a5918e16e6698265c7394f25b2c3209445b2e13de1291f8f1e409e7f2f8f02c07f3c041f1943ab6153fe8a6a00ad1db92638bcb107f035b3611350880f7c13425906836119b9af71fc21c8018e20e0506ea9c1a1e1749d08f9f2e1c4a4b88fe1b054c9c7cd816c2df819⟩)
  (.leaf ⟨3791629043467485, 3796236580176415, 31, 0x37c930583040743a7c80b76ca65807fc8673ac6cfb11f5e1144852c4436f6b71ab05ac32a83c000e50f221b0f693e740db2931b000c2b479f02f12e632c01cbc6cbe81d1ca3566241b9805e88530ed8a1035f390d7015cfe0e7a0b0f47ce8c19b9f3f5017af90d55019378620b141554971815703ae46057b633b74251796c4b027548879c007a2c178181c1dc3396ea1c05f1⟩))
  (.fork 3796255812423335 3805337508357485
  (.leaf ⟨3796255812423335, 3800490544433515, 31, 0x3dbc64e570ceddd467827f06e42301a233d4842c4b88c2903303e79cc08bcead3e22465723e05d0e43d67028d476480496c0d8d017f531644c6dc24d23f0fcfe587905e2f4b44407ee7c6df01e4297b5c06ae77888c553c4975a0a77f683b0184fb04430b8890f4dc01da147a4024034a6743a686964f23bbf9244454b340bd90cba6d634c17eb487dc023c98f4540817e87a5⟩)
  (.leaf ⟨3800983014160235, 3805337508357485, 31, 0xd64d558d0e9275e7d40eed8ef2f0752ded3949bb1215260551e4499c58b7a75fc06653bedb80a4a6912d0209b9f0201affaf7d717376af7fc2ef84ef53017c08546478dd08ab504e4db375c2f21461e305432646802a19aa44f0ec148eca00fc2bd4a6013c670748c91390e7505ff06c8c4700ed93f608d73ba0a865fa7e42224bfcaeaac3385d4b5602f2d0700408911fee1⟩)))
  (.fork 3805359204323335 3826228749739765
  (.fork 3805359204323335 3815115871750235
  (.leaf ⟨3805359204323335, 3809765998201235, 31, 0x2ff56464d1cb70902bc07aa0d4620f42ad299826f433bce05329bf0e40f9103f9b0120770bc002510cb953830c06ac42a842e5dc0f4b25d3b86ab24ec8f0103f2b974259a91c7c201996533404b46242e0c40b3bd800d7841a980dd75ea64830abd6fd60a3e9c244c94c7bb40c12f782fe801fa640f360214dd831813b034ada0173df0da8506babea31cc5faea4418f2fa932⟩)
  (.leaf ⟨3809844225698765, 3815115871750235, 31, 0x654ffc0007658ac3e01620f533a1470757c682904485b71c94de70442fe7af8f9062b5e82041d143992f05e9ee513c022ef2d2030f4edd6ac546f1fec80305b3815c185d7672104566f444c6c3703a6317aa4ae8586541a6ebf119466a1b836de2d91b06baba6754db9186dea0e441383144d7fa74cd1d0fe6b87809edd0cdb0773e18f8c0c188d3d20f523cb124a76441fa8⟩))
  (.fork 3815258785443515 3826228749739765
  (.leaf ⟨3815258785443515, 3820958304323335, 31, 0x18cf3852b08a3e5715c13bac98d50140a415ac14ae38e4706813c189099dadff9f036c8441e812cd126dc0196a6c6f078014ab9f3190329be004daf564d56c48b12608657420ee06d113ebec0346e234918472b5020113b41e190eac6992943ae80633a093878fdd4a5e8a8ca303b33456783b0dda8870add558754600ed4a94084b3b2a90042269f003a00f79cc02f38ab768⟩)
  (.leaf ⟨3821223568457485, 3826228749739765, 31, 0x1ff68fb8e1e3dcc2d080949ac4372c045974983428657f2079e0622280d0eb926f11fafd861c09799a65a34688eb680174c1477c001b87ef7c067d0545f006d57a1d037d8d748202634a54c43059ae8d628986cd0c010ab461720c862cc97c11ab26af709a0d1783c21556e0c51d2996fe3077fdcaaf614749048b032ed972580e3d0c33dca02315b29014401594053b25a7d2⟩)))))
  (.fork 3826875405276415 3906019453433515
  (.fork 3826875405276415 3867983519042335
  (.fork 3826875405276415 3846165812423335
  (.fork 3826875405276415 3836213435723585
  (.leaf ⟨3826875405276415, 3830455656264585, 31, 0x62f48244a0953cb1a8412e1022ad0e42b1d6cc054e8f03900074edd2c05f87f7230dae86aae04d5e40cfd0519604adc7906bc87d02b7f6915c2c243184200837747ac2b53424110dcdbfbeb827baf7eca03f6f5d72c340f9867b21c83254e42b93091520510515c60540b6bd9600fc103130218711a00009acda364027e1287610df0cec9486d404d5a02963165e4235a4cf47⟩)
  (.leaf ⟨3830835809635415, 3836213435723585, 31, 0x86b1533d0e17d0f03cbc5d3450e07189a533442b9c90a60197abeb8c63446b7390ef37e9a9408c4fcd7e071ef05a08079c950ad2a56fcf5bc1b2b31d7b177bbb9eb02534070bd10f874c7681ecb51e321cd02a68302b55a45b401e248e7a021461298f027706cdf80d53b94fc1243f58e1caa492b03906deedd9bc2191ca0163c44fa40449eacd56680b829800c02da200f78⟩))
  (.fork 3836241746967665 3846165812423335
  (.leaf ⟨3836241746967665, 3841254656666485, 31, 0x3b9aca0010b8ca47e841d9d6d5802064031a476e628cda12e2a1adac0554c64ba02df8d0ce047fe2166212be53c5e0070b4e17d1a172c2b908cf926e070af45099d848d130a1806aa75a340349fb9b870187ba510c9ad75e86337b782d6c8097d93a7c00221def10218711a000ca55d1ccc3d506e22005985782cc3afb3dc2915c1d0fe0c5cff26d5511feacf5782bb754b04⟩)
  (.leaf ⟨3841344656666485, 3846165812423335, 31, 0x1556739811789bbe3b8675eae12e14c3a8d82c1ffab8da20334da47c4287cc07890746d96f98075fccabf192aa25ecc7b1fa217b05b6caa3882ed82a1dc25d410ee40b814241b300ab9f81f4524d2b5b701b4af61c03b70dc6ec000373864c3581b875a074ea9b5bc211c718ec0bde56ce8004e3d4e35003a168b606bcab8fcd0e93f380f82fedc80d513efcb7db8813fa2d1a⟩)))
  (.fork 3846242541542515 3867983519042335
  (.fork 3846242541542515 3855981674301235
  (.leaf ⟨3846242541542515, 3850344656666485, 31, 0x30d355afd006eb6d264127400de6047286af8c05d5adf971471a4900444dc2ad5f1a1b2167543f1c6f17d13001f457c0ca0970b4020a6ae5883b3ad55581410065f94afed30b5108fb22f7843cbb87b1819db00eb300d5d81fb4057240b1b4112b3e2a31a9c43987c0e17d866009330d7cb40438434ec0022533eec03e8ecac004653c6acc02db9c89b0dcc81e640d31f99c28⟩)
  (.leaf ⟨3850415674349765, 3855981674301235, 31, 0xb96c36c8155703f3745eaf9206e046e8f4c18b440cadfd0ba7519bb00090c9e331c13fa56e0443af1a0d0e263d05c832cf73f51149550641010d9d59a7173f2dfb94da5c6b97c1da0f9cab441fdf35cf092e20a1847f54786e9038b51379824943822807817f393c1606b184b0819da81bc287edb4db2652a6e418368afc2b807f312bcec098360c221f3aa7fa6027e4f9bd7⟩))
  (.fork 3856218161957665 3867983519042335
  (.leaf ⟨3856218161957665, 3862844686650235, 31, 0x553a35f110e68362fc1a3126fde0a932357b911efca6c3080bc6cee904adae3d203e07153fc02cd7ef480908c07a88511658a312dcaf725185ea304e05094032288438d11fb6902f806888c2002fc0a40d8c24f0681cae10e741dde1d6fc04c5bb4abc0a187861751f45fba5503c03e2524137f3a1fd122c23efe02ef41ee101bff01a05c9a5fe630001264f926cb1d97379c⟩)
  (.leaf ⟨3862893989260235, 3867983519042335, 31, 0x6ada774d716fab5a5408dab64d480d545f0abc5d8d233f81d763eaa74819dca9a61fb9d746e8720869e9800b4783b4081cdfd9f703db208ee894fd81c7905facb5aa04eed7213706eebcdbf4006d5a1ad17e5c85bdc05d5ed49c04efc68ce0b98d9acba003ddb92a43765020db01dd34eb2405a0bf1970a9d6c7da80d608d44505a616a19c0cf0bb65a020379eb9010a5b0837⟩))))
  (.fork 3868410940542515 3906019453433515
  (.fork 3868410940542515 3889068080642515
  (.fork 3868410940542515 3879289074735415
  (.leaf ⟨3868410940542515, 3872712798586415, 31, 0x23e8c84b808acdf308808c8b4c9d07ea4b6adc3b517a6400a752f4d24081f9168c00cc0527c8917cef16d0a69aaca1c1a35f4c6608b9584cdc40019097036737e567c03558aeff0ad681fe3000e29bd530f9d5af3640c6f61c6500c74a446833c08b9d64aab58875c06f4032821234ea7b380cde401950090b370b42a4a1badb12b349f41016711b407028183b08c80856c493⟩)
  (.leaf ⟨3873412430057665, 3879289074735415, 31, 0xbfe9b4e2806db3139400c411e2061bf3f946a46a6ace4df06fed855a428620593d0ecfb38174b3f2c952112c0c4ce44bf493ba720f87ef43d80019a02d21c5b2a745806331d84a083c9deb78082dadbe91d67cbf3fc2279f90030861c46800834fffd460ee0a32d1817837d12f04b9d7899003c179e0708b69a996c09a81a2143a7bcf51f4148f1726407d6ea894cbd9600d58⟩))
  (.fork 3879368066264585 3889068080642515
  (.leaf ⟨3879368066264585, 3884012924656485, 31, 0xe6bae5700cc32fcb82274420f400e6f8d37450862708702d0334398987d2b2940464a101202f8f979412fbdeff1cc2acb4f7d1037e2ce6686113613e212774e846c00efd736f13f0ebbdc02c0f831ae00c79efa58018e7526c0925f5f93016640a90446a5e5d56409518998d043d5e83201554048170824c414780971a7f2407606c3dbc614bf5fd0312acdf4b44c01de849⟩)
  (.leaf ⟨3884414979249765, 3889068080642515, 31, 0x2ba280821efdba56802daa2411f1b1381a85c5e1e39cb8282648d8887e1f279e810dc40710c9859c71bd0677639bb00c6853b1e04f4e403305999dbbee04aa3d190025e793fdc07e1140d3006206928520f9f5159418bd59e400247810e043b36eb4c80242b805080d49c95bf066f6390f80fe33f35f19bb17c8500707b70d70731d3e4705536f643f0e0d36d74029206ec1e⟩)))
  (.fork 3889481706954585 3906019453433515
  (.fork 3889481706954585 3896715806954585
  (.leaf ⟨3889481706954585, 3892872090642515, 31, 0x316cac6a0528b4bee801cd935db12bc8a716c644d79c19263ba86ed46d5cc10970572317508098c94f7e05ccf5b490021b406bf00089ef86006304dc1b1a742d745c0902caf610b279a975c29d78c2b800e7c4e2c0430db2f9614678fe6ac081c8155d01a7d828381353af89b0ee2f6e5dc0e8166a46033ac1ee2400387c74918ade758f49077b9ec900a0ab5a901073e214d⟩)
  (.leaf ⟨3892899765766665, 3896715806954585, 31, 0x12cf720620606c04b3819951110d029a3f8a784b69b0830038b7cd6f002dc58efe0e809b964415b70ec0f2034392f2800e64d57b07ee41ee403b5cb4326085f32c5d428029203109f04c67e823729e6d70cbcb766c84c08bf87f1a16d594ecdaf17383f053f232fd02752ef616053da03b502adac31790a252597c03dfa781b703c167cd0431fcfc11f03703d590c2d442e4e5⟩))
  (.fork 3896839795676665 3906019453433515
  (.leaf ⟨3896839795676665, 3901520539364585, 31, 0x1fbe9cf2b182764a6400f9add80208fabdcd50084a5f17f15ce743444376a1434505c50a80a8236ae7e8e05380b98106ded63af505e108f654a69985fd30014bfb3287f4a4baab037888c1140e98b920208ad818db80cff8f26406104173dc9cf26c06f0863a5fad03386d627202ee2ffdc8006e300961aecc3122811c800aa02745032c5044b26882a07a78b2e94a95eaffea⟩)
  (.leaf ⟨3901570566766665, 3906019453433515, 31, 0x197fb0e4403fd9d995405c6ca0461a77f49cc017349196c0b8c09e38c018e082401d260425981d4b7b4e517c271357c28595fbe105137f2f9806f4dfb790e8af87e1825b2c65d40861c4680011aadf6331147b793ac30085f1e40b84d47eb878da2fd50011ff263dc1d07481090881d00a9408b47643f07839958189066eeb942c4c4270706603450ec2656087d940a53eda70⟩))))))
  (.fork 3906341728288765 4060056757666665
  (.fork 3906341728288765 3983567399260235
  (.fork 3906341728288765 3942055223854585
  (.fork 3906341728288765 3923229015656485
  (.fork 3906341728288765 3914432017145415
  (.leaf ⟨3906341728288765, 3910570566766665, 31, 0x26cee62d601984daa980449e58dd18fc9cf0b0332be70da0814d19ef10e366b6730f739c644c0543a0ad006f9de41f80f46e39db09c41f1ee87f1de06570db911f0f003b05d0640aa10b977087cd53bb3225b24866c280b2c749001cebb64839858f5b8155585aa74076b055bf04b0904e30102d53e1600f3e753304c900d8cc00d656c79463cc150ec004e0515600b0797e77⟩)
  (.leaf ⟨3910728529042335, 3914432017145415, 31, 0x90ea2b13d1d458e5dfc1d9e2b9d312065e5d18196b6894d00f31bbc0c10b18eeb30861c4680004fea7dc509d11c0cd4433ff437301dc9359148d796141d033a3901b00f28c74c8034fce17f4218711a000240f6ec501f81999e901893dfee80d9fd5bf2045cbc9d2c71f6afea703e9960a984181111a8025f05030c73878c087100709554413a3300611147a631b8327c17319⟩))
  (.fork 3914455666666485 3923229015656485
  (.leaf ⟨3914455666666485, 3919235556666485, 31, 0xd272ea9d0989c665588747f357710d8d232742150ed193118f659fa8157466fd306eb378314701310c940a1ff261d41f6ed9be70a1f20ecb024f4d02e82e057c1290012f959472b0123c5240a18fb712051007936c137a956d91eb75a111c2886cce5d02daa2931c528c1c6770b4903bb383884c5dc711f73d4bdc23a765f2516f1ccb020185e1ca270fedc8119c3b0740afd⟩)
  (.leaf ⟨3919549207313585, 3923229015656485, 31, 0x3feb2110d0226d470381b82a7df0161d7d4d540d2a17a5e19feef72784e6bb626a018fa00ef000909695f167429c3c411808a4ff08901b78ec018e709720f46cfad1c1540ee3db06211d9f586a35f3aa602a572eee0583bc36af0a7cc687ec1ce997f03020f39656419b0c93b21367ec274c676058bed02828c65681baf53fbb04b8408ab4a1b95994c03e96e0f740529f2abb⟩)))
  (.fork 3923340595839765 3942055223854585
  (.fork 3923340595839765 3932034332333335
  (.leaf ⟨3923340595839765, 3927599920750235, 31, 0x49922e1c90a0435cc6802370db6106c1db38f44e7e40dae034b481600218ab74a20697b48d2060e6ab4790e4ac3338006cb556612f899581d03eefccf9e18be4bea5c097b8db3526628199042e48afb2412f9cae0d451fc4d5de07b07f34a01e765f8bf05d3051df062116fa610217d633b40fef6a3ed007a30a9f410077da1e241c5cbe5410ab4617204acfd3148077ec77ec⟩)
  (.leaf ⟨3927890294323335, 3932034332333335, 31, 0xf34423cc04c731bb245d5becdae04871db8f0bfabb32c200a9aa5b98472b0ce78038e66a538a1c7c094d02a922574459220f89a00de44b3cc0c19dc008056f0f66983509ce0f705b87edda48f7ca565c03d1919fd804e1f044f0432f6a064c981dc33406b0f686784557f19e704835f7bd403b9a2d02040b46fdfc03a795b6e072050fa3046fd395e1088163c8a45a4e45215⟩))
  (.fork 3932450637954585 3942055223854585
  (.leaf ⟨3932450637954585, 3936191410750235, 31, 0xb0158ff7f206f02c42c01e2e60bc0c2365299c05d022236024043104038ab4eaff047cf437003b3e53ba70023e9abf8b19d4e2990e4c426f7814d9608bf13eaebc0340e573443705f2370b0c42f5c9b9d05bb4c30040cb77fb051266d9a5b014bcb85bf0403cb0834343cec73407f9fb87dc098637c1b036a67317c0e10e9b860e59385bdc4d24e1313011060c0c829656b277⟩)
  (.leaf ⟨3936241746967665, 3942055223854585, 31, 0x7c85ee7d02618df06c0714e32c005988008206fa509e7910c2e5e898273edc3db0861c46800eabfca505036a69f1b444256f1c92e8ef9aa44070b4e17d1197d9a3980a55ec98a05e9d761d012eee17cd0b26928b401579bef380fdc6c852c4bc7ba06e1336b52ebc23cdfebaf0dcea8f5e401c1713a87892cf6b285033f445628f14859a81ed348a540bd17aaa003702c6282⟩))))
  (.fork 3942169325698765 3983567399260235
  (.fork 3942169325698765 3962303691413585
  (.fork 3942169325698765 3951759404160235
  (.leaf ⟨3942169325698765, 3946407888823585, 31, 0x6e1bf7f60d73cdc3280d3c439bf01e8c1dcec12e79409902c334941c5de81edf9000fb42bd4222ddbb2c05be36ed8407e351cd006e99bb1a456a5679460cf964f700579cb2aef0675d219a458443a6520517c22c2c037b526970e1635b4588daca6e7742abd268042a3da0f821f25095a44000dce193017413101c2fb16c3530c51eaae540a47b7de62447f3e0101abdff235⟩)
  (.leaf ⟨3946449521176415, 3951759404160235, 31, 0xdb8ed2630b3173bb4c89c6cccd607a437e49c38ac394e70d10750ab8d70a97b062a52e7117494ca93a7109839ea1ec5691a7f75024a16b44014bb4196a09539fe9c4635c7f8f909a1adccb4b2c001d970226ce205c2321e280d0a0eae7db4065831b38039a3cabac0d46fdd8801795eddb43e3ad3306046044f07827b5605cf1ab080b5684b95bc7da08a564c2a88c7725fe0⟩))
  (.fork 3951862287867665 3962303691413585
  (.leaf ⟨3951862287867665, 3957695555532515, 31, 0x369c7dbcf0bd16a45d06faa7c4b31c2fae174c18d8a7dc6179a5c6be00767f22fb192a529ca82111821ea062b4b731c26b1d5563427ebcc6e80b21e4f7b01604863206d63621fb0d4c579b0c137ed86e70986742b4c10d986c54171e55c53c18eece7a5002cc2cd206925fcf6f115c3f28b05c471c69c0100ab8c882d7b72f380dd940836c010f586e4209b867de17e01c4008⟩)
  (.leaf ⟨3957696686676665, 3962303691413585, 31, 0x7438261113ce0f104cc5fa55708121bcf07a81644b65ee12c1cf49703161338940d9b0433f01b503521a032b0b0fb00d1193ae209230a655849c7dd36812d94e41a409722ed3511a7fc79bc50c083fb10a7e91d2b8a22a1566d24c52711c4abe4e502f04e1e83240517b454f0012357999c36ea3ee3f0375532e4c090fc0f54053049188c0d46fdd88001e041e6c11a8322fa⟩)))
  (.fork 3962499675766665 3983567399260235
  (.fork 3962499675766665 3971993686650235
  (.leaf ⟨3962499675766665, 3966444333333515, 31, 0x46803015b01f4a2f9fc14ae700d4044b4c44f0002ab6b2628c67803e8650688a3701c57b0a681993ce36d02bfc7d1f4027bf93960421ad08fc36835ff960e287140b00a168e78605c18d7c0c15c473500168c0c28f846824ca7448924ac6d400d1c588a00a6ba11441e5a16f990ab1f6580c38bd0b2f216e10b21d85c579a10304add3331c001890d180afe6434a41d67f55d7⟩)
  (.leaf ⟨3966636982854585, 3971993686650235, 31, 0x83539606702dc0b66c008cd8faae044a00582c0f4f37e9501cd4e9cb42fe0ffe9102ec50562400d122b9216ab60729051a08188b06a74c696c2677ce7fa018a95bb5870f71a7473793e572e47d5ef820b18a09d83a0078d9d2d7003cc103543514cc3aa1252c5823c0a3e71df201deaae5f83682a234c0b3d16145539d1a49f819202c81089edc43d731679631a001a0baf0bf⟩))
  (.fork 3972196564276415 3983567399260235
  (.leaf ⟨3972196564276415, 3977218223686415, 31, 0x40ed9c4c51ef0d5599c0ffd7471606ccb4c1c8386ab64660ce47339285e3541bed0a48095b1c1960f87bd0cefd7019c143bd709c0cc0d4290803b9aca000861c46800331a40c8907c4b20cf42af3ec06a1bf77b27d85d0704a6527ce568a244b21768ce05fd44ace8075777d2c0b13a9f0cc4cc450cd6323261574c2236a60dd1660e5f62023c4a25811b23d1d9cc184b7da71⟩)
  (.leaf ⟨3977579583367485, 3983567399260235, 31, 0x153a9d82b11fab478b420cad0ea906b38909c08565cd7890e60acc068b5654a82406d601c228b0a07b29d0fea34e1489f68c645d10a99e22ec6f1387b4806c678a880257c5f8f60e6ad88b6427a093cf702fe30ff2426e6f48ca09423774ec251b0971b1b8c82cad8baf869b69039c35e23451bacb2cb08ebd3cf7c17b0894f30f7f2113b01211624963770560b803b674cd90⟩)))))
  (.fork 3983828405556485 4060056757666665
  (.fork 3983828405556485 4020768085343515
  (.fork 3983828405556485 4002475033301235
  (.fork 3983828405556485 3994494584735415
  (.leaf ⟨3983828405556485, 3989884608201235, 31, 0xd863f2aaa0241852d7804a4f8a890653204ff84cc2a9e7f0a6855e928038a8fc6d2cc974c9c430828f491009abbd100610e7c5266942c49bc4041ea4550177352deec80720c09507d939ee4c2c2765a1a0a1fa51b5019ab9214327b3fdcf5c3ff576e9e07cf0031a02d8b964dc0689320340569e37b5f22494c863867c2dcb3e0b2cdc53e832a478d1000082704040de0811da⟩)
  (.leaf ⟨3990380360413585, 3994494584735415, 31, 0x2bfc69a76041b203ce814417c0e403516564709a3bcfe1524e0f3afac218711a0004b5d5a35c0fdb179930baa376f805793b0ac80cb24890684cabc52c721545f6f5c6c0728609026f15e34068749930e0208fb86a80871ce5e9020ea441f018821672f03c7281bf863b6e057a00b8268cb4530aaecd0010a704508019a1450f091ab69fcc04993e49b230755bea80e906781a⟩))
  (.fork 3994711056532515 4002475033301235
  (.leaf ⟨3994711056532515, 3998209750798765, 31, 0x4557f10290572c514f40ac92f66202063009981aa9d68d01a3ec2536c04a0c57cd07067691cc4be05871204b77f1c78034c4087902a998a4782a8a73d6305860c9ea8243a545bd21f181dfb00b436c46b09f8ebcdf009c6654af0b18f34ef43cdec748f05e4ae57e0031b44de015cc2d1b1c24a940d3a0827d5442c4ed4918ea1114a05be04bfd4460f18b3859f8c0c5b42191⟩)
  (.leaf ⟨3998295639364585, 4002475033301235, 31, 0xfdf9a6b602fc8e1db41594d9293091a1c4c9c6b2b5df360af6ac26382f6244d511008a94e3858d38dbe70909c9e720585e12ad40e7c0283cc42c1030f105c50a80a8236ae7e8e05380b9810e8edae44b0712fc1854040cf04992c10fb0478314ebf5700b8914a23c03e41a710095214c63815eeee3d90db1c2d7441e2c474f3025e77dbe418aec0190021878804c3f98289f1⟩)))
  (.fork 4002508675766665 4020768085343515
  (.fork 4002508675766665 4012180583367485
  (.leaf ⟨4002508675766665, 4007842014656485, 31, 0xbd6174d980b83e1fa589555c76f60005a36ba07e3b06ba829a8cb8d540fe13d5d60677c114dc7095f6db2096286b5a89b6497b76078d69344403f0e69081a09a4f6349791d9d9c11532d28b42b91659a20c0217c7900b371ee4403ad684754405b358510666ff4a2834c7a695908e0a9b2c41489a24b8033f5bd52023895d8ea0e7cf578200907e1f222970fe4268050e9088d⟩)
  (.leaf ⟨4007973371711235, 4012180583367485, 31, 0x1172f274b036820aa045e0e26561123b6c3ac0059a772e30498d7090c0fa75196203266a38b419fde29b40419a5ede864d2564a0020af991ec177ba8d53075670ad202ac27a8241bd95a58640174f513e0746eed2283648f954d04cf5523180e904b9a804bccf336412168bd0d154e28138471f8cbab3151eb4fd90cc2ead822147f49ccc4a4bc6434e0d78e1a8980e77c5e5e⟩))
  (.fork 4012400355566485 4020768085343515
  (.leaf ⟨4012400355566485, 4015658434467485, 31, 0x3f38e9d5c0068d96d840dbe16d5c1d603cf9b00d11d5a2c009834b28c59665ff6511d9edc9b40a1611fc4082b97719420f056af513b1aefc1c14f908deb041520603425a549a6912971ae40c0c30b8f440e7d25662c396e7d2f30a9243f480377007e2d334f35c03000d97123f036d202ed410e17f40d0595de992c0ce8e406c0013eb86cc0d41be6ee01c902da4413a4c0300⟩)
  (.leaf ⟨4015702082854585, 4020768085343515, 31, 0x1112141201a51a618d8363d010251f0ab7d56c9426c4ee0099ba85b703ccc970cf1517c9b0b807e91226703813d72ec5ac74e2e21a978cd7d07dfd6570c085ead9aec3d02337f4094e9c2dfc344a596c211ca27848029b6272740a9b0355c016ecf314914d3dfa1ac033d0af560d4db186d46cda1bad7098fd46a6c021b0487a077a7c820006568fded2272f4a044546b75e8d⟩))))
  (.fork 4020845696676665 4060056757666665
  (.fork 4020845696676665 4040359508201235
  (.fork 4020845696676665 4030507888823585
  (.leaf ⟨4020845696676665, 4024148196576665, 31, 0x2d80bea4d088abc170011d82ce6a085028248851b996d3b0595b453d016905699c037d56907c2b63c31520e8092fc6c1740d66d304bc391528098637c1b0946bd67902301d458c04ff23b7802b07c799f161dc694dc062c3413e0ff45101342c58c03e7153981236c5a39dea1c0b71592ec43b9abca5c02db7e309405541f66b072a25a3ec163e7defe01bfb9750870b7cdce1⟩)
  (.leaf ⟨4024556566666485, 4030507888823585, 31, 0x265d8c6993b7a849efc4579ff68403fd0851d023f4e4d17577f2e04a470d7bcc5d1589d1b3041c7ae3afb0ffad695700a28b9e262c3e668ff47b35ae7c40812e260203a30c452116fd299e1043ecb8d6919e5698f940289f553000d20347c4134f969fd05ee7681f0244eb48e40345a56a6835f6869f30e3a95e0d036d0e0dfe159ad82fd47a2fdb359014c5d8aac23f32c981⟩))
  (.fork 4030581644839765 4040359508201235
  (.leaf ⟨4030581644839765, 4035234086145415, 31, 0x570a122123b79fe1d8596c221cb03aa82084c28892e7370863670a082a57e8ed003b6483438478ff53e110c54aaf943301955450cc6643548007f5400c1bdabe1df4286a271cf13fdf1145c3a36b191b139eb15a4c0219cea8e1d98b730940a463ff680db497b3700cffef15b02618df06c18cad167a06695761b45fba3a99a019cb96734a9abae1fc18460ea6b07043a3a1c⟩)
  (.leaf ⟨4035235087576665, 4040359508201235, 31, 0x460ca10450500e8ce4060b187c39035ef7d1481885af39b316a00f76c1f2b668950a9c6608d42b6b214350043e958ac294ecbd2d071ccbcb0428d55cb59057005ac38a5ca096e91ae1691b0c3f06ec9a402fafd7808021d81ca3121d5f9bd002d59ce1e03243e3808f297f56b5013a2641502a490fd2013864cd350190d230a724b9e2cc7ca63714c72061de493144361f6221⟩)))
  (.fork 4040359612132335 4060056757666665
  (.fork 4040359612132335 4050651111176415
  (.leaf ⟨4040359612132335, 4046389415556485, 31, 0x430b7aa8900480e64b80682cde0d10dc133494240e7894705176ff4b43b3e7ed5802fd8f972c77c280a6102db035f683bdb3517e0e361d97507e858b33410f24a60fc6a84aef5f07fbe08e1c18d9ccd98055f86442467de359333bdbc8b8c412b3dc5bc088fa155f81806f080f2e4561d12c71cf542830938851934009dff8df2eaa9ca77d3385b82e00b2f17b6f435f1f0065⟩)
  (.leaf ⟨4046819665766665, 4050651111176415, 31, 0x40dcfc77003e17b36e88a2309e8107972fc51c05e0d550f13932e934c7af5ed6fa044205f9300055f54a11ad085540c814ddd5e40861c4680003b9aca0004b4d13748258ac3a9910acfc373016e2e09d40c8635d008159b7e5fa14e5579938065831b38039a3cabac0d46fdd881a6b271d6812fef298e08f0c30c702734ca66c081d57fd282fea5757f06ead9496c2528fbdf9⟩))
  (.fork 4050957010739765 4060056757666665
  (.leaf ⟨4050957010739765, 4055798500739765, 31, 0x327f1622a02cb401d6491b848ac704a4e4c02009d46f21f15ff3c12082ccaa940309dde414042619d0ad30f836d0d4826bc4d2170609d80b745c9294e0d0f32192df095f9a2ba4139bfcba24aaa3c2a62099f4da0e83449cec0202e1dd512c3c7b552712438131f3862795c6a608ddb6e33c05f6eec0414f96f1ad82dfdbe9500193d861b83b2cad013045cadd9ec13b5e44d7⟩)
  (.leaf ⟨4055911125656485, 4060056757666665, 31, 0x248325b44108758c674347b957db01da8f6d883f7d98f2f335da95c0c8f0c705492a89738448048d5e66704125d5ac81c67fdc9a0603861a181dd0e55770351bf76200842298a202927e3c880e0822b9c037fb9a4c430f9e66480aa3bf20ccbb210004d04e69bd0d018d8a7dc6021442a73056186712c0f730007100c887649606f93d09c805d7d215916cf7e666413e3d340e⟩)))))))
  (.fork 4060230433233335 4374447685443515
  (.fork 4060230433233335 4219786075343515
  (.fork 4060230433233335 4142520539364585
  (.fork 4060230433233335 4102089319823585
  (.fork 4060230433233335 4079388723349765
  (.fork 4060230433233335 4069764443333515
  (.leaf ⟨4060230433233335, 4065371335811235, 31, 0x3f4642c7e08aa470a386d9af730517bf91a888349d06a370fb3868308773b6379208a55b1d845c16247e4181e9ea7ec6fff0dca60a31e6ba3c54c69ae170fc7ec163042251f5151cd31d3570003d5cf2d23d4883a844c6abd8d6005a7a919423d6d3f9b096732ffa83f48ec4910afea50d4c076dd07360386d65e480dfe80ce1008790a63c2de3332ee11b26887747440ef7c2⟩)
  (.leaf ⟨4065403984367485, 4069764443333515, 31, 0x321aaeea401bd1b84100606f4e9d00c35e93182f1d83b7311fdaccba00db768dfc4540b76d1c8d039187e07fb1fd3b40bb04b4ae02580b7488b4475297b09f97fe9f4108ebf6280fd22fff38069dc05cb305f4f8d482025c1b2a08a78de29c01a39ea9c1137245afc2171af87b054bc5596803de4b0a3060dfeb948013705b031c851d981c024a852b80f61b62188373b53f92⟩))
  (.fork 4069884879288765 4079388723349765
  (.leaf ⟨4069884879288765, 4075459508201235, 31, 0x28e7d5efe0bbb18cdf02af3ec06a1a9f3cdf706267fdc7f1269fb9820014b646d006117c87c869e11c8db01f193a978ea989ed7b04776e95f0722a6d7030a2e4f9fd82319f82dc0ea7f8824c44431c71b032cd184cd61061e76f0cfa7dabac06666aabf165f0954d44cea3b8b701ae314b5421fe98d2b01efc2063c1d81b627112c123be388c8d71ecc0cbd7fddd017e104f2d⟩)
  (.leaf ⟨4075544333333515, 4079388723349765, 31, 0x51ae859cb0e562e0f10209c9b6761eeac77d0c72652fc6d0de016642411d47ca9a069904f48c98a59d94002f8967f6457382b9890450e390480a652f540152aa93d5413a1ca6570106e6fa1c0b832389109064cc4800877bf15b0ce8fa46545be8ee0d60cf56d48f41e1b77a77112d0e5cc015fbd481e07133302880b5a25c17021cf86dbc2fc6a8c050143afa2303db53ab45⟩)))
  (.fork 4079547435811235 4102089319823585
  (.fork 4079547435811235 4091855308586415
  (.leaf ⟨4079547435811235, 4085368639586415, 31, 0x1d3241fb3010de6dcec4d5a369230e4786e79437a4e424a22494c8638d355dfc890071810e6811eeea7c215f6a3b0e04257a77cb0898a219e41030c711f183fc97d8c3fac1bcb30e60acc068190176e05226465db4c12d23c34c158d210d984a85834e704fc091854de6a57dde0cfc996b101ff8095f7252c7b46c4265447d2514859cad3063a9c2a9108f925c7e850d773364⟩)
  (.leaf ⟨4085529570957665, 4091855308586415, 31, 0x368a7076d0ad92e810019f2a582d000d450e9826474aa6915584c2fa8113649cbd2eaa8a432c2519d21d4482b6bb71c0d50343fa0a66e4b4941feabb0ee07a42c17203b4b59b45015d3287b8d6e55749a03185e0568d9efc2dcc2ec05547bc649f392f71b1ba6d7a0470f3209f0c15df766803e75d19131b34485a41c9e988e3104760c1fc289feefe70345b131a0562305bcb⟩))
  (.fork 4092017305556485 4102089319823585
  (.leaf ⟨4092017305556485, 4097474489249765, 31, 0x175626f6a12cc3863100aa66291e27792c61e81abba8c1601b2da37a8387aab4a700d1dc428cbe22968b50918947ba42f78b68351245bb40fc428c861900bd946c53460eaaabba1bca5625d004c17a05925eb33bc984b2dc619f184d0641943069f35181fc136a3344b16d52a811925bcbbc06d37ad17103590c9f80bcc279de0e4e7f9db80e5c0f038150a2b356c72ac42790⟩)
  (.leaf ⟨4097567576666665, 4102089319823585, 31, 0x45cceb1213a242614e40d9df7873036a33d4b429991e6320c029327a8042107b0f088b1b9ef8418f39ea409940a42291b34a41b708e38414a803a1833b11d946188c810881c174176502c75c57f63160200b08811e00e871b37901296cafa02981067f20547515d1427ce593940e8c42141475ec4b19c0ddc25283c0d7ac613604c7ad18c83e345bbce033db47fb014903fa14⟩))))
  (.fork 4102371270176415 4142520539364585
  (.fork 4102371270176415 4122360021057665
  (.fork 4102371270176415 4110095313188765
  (.leaf ⟨4102371270176415, 4105730644839765, 31, 0x177ea651e05194436504c58b262008d404874c52e80b95b078d69344403f0e6908058716fb981d62e3e8705c9777628156423d8819805da86039adb589235f7e576f04e4baa00c01dc324788262a2aa74039f14d14823c0e686e085a242450203783e6f01c4f5b37c1d61a5c630344f07bd0199464bc11f413819000c86b3e3a00e9ac2468027476e3209797050000ad5cc87f⟩)
  (.leaf ⟨4105757576666665, 4110095313188765, 31, 0x1f84224c11b32d2884500c3ed0d02aca855301739eb85a209d5dd9741d6a959702804781134086aea8c71a3494ce6c4df67595b036c5b71982e4d7025008de6a11540303638900b0c685dac5616f94b82c7f9030ac1affd4bb2208ab1ae2412d7568d70861c46800667a606fe08085301a0253a4747300cdcf364c02a7f217608597f5c2c07bdc352c037e5d796444ed4548e⟩))
  (.fork 4110428325698765 4122360021057665
  (.leaf ⟨4110428325698765, 4116050491798765, 31, 0x2d5f67d4517ac09a2d8d98bf4861035cf3180892d04e08018e5bcc988376e8bf1323f1c47740851bf97560b795f1e6c114986f8b033d2a3d881dd31657b066aaf1e5801a6845b82aa1d7111c6a30968ab011fcd27f46e866aa4312fc8b6a4889315ebae003cb4d39003113766a0594b8fa584dde6934403ee6d7fb4830f99d4116d080621807458b3bb09772626c4131773c4c⟩)
  (.leaf ⟨4116057567666665, 4122360021057665, 31, 0xaafe25611d324142785188ae2b83ef9494c78316ddef8029d922258840567a85506e438ab1801dc5574f1289b329d43027bd3971044ce2da82db157879166447436c2f0c501cd0c0e2e78b43a1474d230c7cdd631905f7807960b2ca9d9043d02337f40cb56da4b89cc714ba90f07f11edc4fbb2f1b50588868e4414b040ad014179c63fc0020a79e8157ac791947e0a1de53⟩)))
  (.fork 4122646030542515 4142520539364585
  (.fork 4122646030542515 4132520319823585
  (.leaf ⟨4122646030542515, 4127488284301235, 31, 0xe7cb4f7e800b42512c04fbfc820d172d2db874090cb1f1b0eb052e2686a1f9b915014abc8a7c42f7479ff1341008bb4008712a50184d0efd505c62fd7f5069ca8eab05eaccddae03b44fe220121f8aa030474e87df831c1759f2012076fdcc228cb9dfd10743465285c8991ddf128841d6ac01646755406dabad46c4da28a776200690fb341555a7f1b0921e0917c62062ad0b⟩)
  (.leaf ⟨4127596010739765, 4132520319823585, 31, 0x4b9b9716703fa4ef5ac0b6e002f0079ffef9c44b2d2250106980e85f021b8b2377098773fe5424583a40e379f8ec0ac0c13559780bd9079a244bc78ef0111283573343730d854915115bd8ac07fe40b1a0f4dc7fc5c09aa5b21200d603640824f72de1a5250826cd08c1c635a6010102ad380a9a4ec4505c1b1477cfd8738182028a2e789808f4d9c840174ded23814c4a8841⟩))
  (.fork 4132665796867665 4142520539364585
  (.leaf ⟨4132665796867665, 4138622462045415, 31, 0x309e89b8800395e4a78f98c9ba3d1dbdb209d42164b76e60c6675acf424d482bb019b078afcc26ed79ed907fcf44d488aeae9fbb01a11f0b8012fbf5508117ade10a00f89510f705bcd07c50d23231b1b09e7082d48290d1fc3a097e43f690b3248584701ed7904840eaa0821317b3121afce52d4a13d27fe351e04286a271cf291dca64e403248470e00863c6da40a4cae3ae⟩)
  (.leaf ⟨4138704213323335, 4142520539364585, 31, 0x3c5b516e0a2102c314403197c110dc085cc6c18aef443105768190c024059f15404cf9e2c7caabb9dfd508399f61604c607cf600e29a6d79c0fd8aa772005bad9f90956865f490e4bc10c4c0898a20f80a2b5f208c047be39fa0bddefd6144e3d6749c01d0f2d13c03825859811bbb7736c195cb8b03198167dc8818caf4f5304ddb2c7442a71982350b1eb1a9804c2214eae⟩)))))
  (.fork 4142669243735415 4219786075343515
  (.fork 4142669243735415 4180809974343515
  (.fork 4142669243735415 4161337596676665
  (.fork 4142669243735415 4152484519042335
  (.leaf ⟨4142669243735415, 4148494033467485, 31, 0x2599a178e0cff4c00484eff286303abf8f3ab44af7d6988244d061474c1968ff18120602a3b048c6888860ef078aef0026aef44008a30220a028d6e68790a5d4c264c561a5ca292235e4d5fc0e74fb5a7229c1479482207ee27a08a51e14841102e3b030bdb4cbc680d45e786104bbbd92ac0e4bf90de0d7a5cb64452e4c555823b830d1a43e6e5fa2d0f93d3ca4844dbc6be7⟩)
  (.leaf ⟨4148554517313585, 4152484519042335, 31, 0x1338edee5058992a21c0a5bba42506ab48e45831f4fa1bf24f8a760bc12d4edb7020304229d817ad6b1e20e714ecf580e2e6886a0c6afea30869b39ad1d0e0b8e65706cb1ddb4c102cbf88ec06b4f5da91d77ff8e78012eaea8d01ec6c866c3b356fcc504564b96c809edca2e933c02e93483d97c00420861c46800043191b1a016e1f8cdc10c7a6d97011e658f50066437c4d⟩))
  (.fork 4152523213323335 4161337596676665
  (.leaf ⟨4152523213323335, 4156132335811235, 31, 0x52683e8b3050a333d600c3a92b8d0f544077ec065dd412902a49f7bc832ff6a414073d33f06c41876cd0b056831b1504a1b90e6a023c427294129bb2d6005fa63338c6a99044150954541870800988f4d017d83cab02aec07f0a16ed2360140f627a1a20e3e63221849320730f1be61a3158068ebc0d60a52c1c06003373cd931727c335b42729f3d36001737dedc05ddab1a7⟩)
  (.leaf ⟨4156155223854585, 4161337596676665, 31, 0x19db810c50337697dd4588846c36093daacfdc0f4d77b1901117d4af83d2f46b6529de2239a89679472a102a40b2b8c4ba4e095f18f85a654013f0246150401e306e0228e98c8c1d675713ac7286a545d018bf704682098be2fb03c30600d85f90c79760b62c9672c18740033902e5d9f0781fe12b7ea07b9ad1d9ccee4159d11bc7eb3e78ad05cc369095bf4bb7c38aaee7d4⟩)))
  (.fork 4161377223686415 4180809974343515
  (.fork 4161377223686415 4169984128249765
  (.leaf ⟨4161377223686415, 4166104163032335, 31, 0x246150ed0d8223359025b4415f30bf1aa3014024a852b817760dfb505a24a280e083f360fa89ebcc71391480729bec42f8b7bbe00e6b31a3c4ad07a1fc186504d44c8b9acb3ab0ffe95149860fa8d5b4027716802c101527f181dfa50194c2ad323cbc108947d45472a04ae44066fee19b4372a63ecd0fd462deb020b8bcae00102a90a8027a75cb56063682bf5400a43c102⟩)
  (.leaf ⟨4166108443433515, 4169984128249765, 31, 0xd18196370d1bdde7603cb8e014f159c7b6cb422317a53708788708243a7df732f12e596cc0c542e628f731f0ee92700e30c1840048f89deec148e0f6c2027ef78e141719685e60649f2525c07be7c7be01d1b1aa9c0b08917bd1a78995e98257036336043fbd4c3006d589a5c01e036fd602f0994815035eaccd4c2bb01dfb603e7afdc60541911d1509502f9000bfe4ee401⟩))
  (.fork 4170135506632515 4180809974343515
  (.leaf ⟨4170135506632515, 4175633650798765, 31, 0xc5900dab046af86800387785db531c1adb27010a181ced045fb1903c0cd1f302c2d128ab97ccbf78388004bc3c6a2c0a4150528294ccebba06daace6bd06b9305ef0083536b201fb8bf9eb80cb34613307d2a83910037ec8b2828be2ff33c98a8a41670116d527442348da33703b84636c0535306ae208f2d49d244d6fa37b8043d8b3b201f76a30f82ac6c2c3881fba65cfa⟩)
  (.leaf ⟨4175723555666485, 4180809974343515, 31, 0xfbbf2a1f0981188cb44fc4324800c709025282c7b72329070efd7f7c1b6b3c10f0111cf7c441ca69607416f9665aa041b388db40922a45ba0e3aa65cd0335e109e682f9191164044a1f665c1e8a7508f1a363cfb98334d02df70a55da41c03642c355503162bfdd86c6e9b5e80e446bd15080d0182080e22d8cf904fadf46f303caf5398c4e917d2ac044dfd6df4325cba80e⟩))))
  (.fork 4180936531542515 4219786075343515
  (.fork 4180936531542515 4199885928042335
  (.fork 4180936531542515 4190719335723585
  (.leaf ⟨4180936531542515, 4186063823349765, 31, 0x3d5c9d97e14ed0eef2035f56df641bf18e84b4740f921ae0b560951b4392f0431300c4c1aea0bbbcb8e5c03d6be0848043139dea26805fc46c2e42f88fc02c1057af804191231710dcd7fe5036298ab47111c0a3d68049b681ee10c8c22b0c855971a582782d3c03806c1889dd365d4f180c1008dd46704ed311e7820a91c57203830197b81c8e72aab03a54c5d1033f265ac4⟩)
  (.leaf ⟨4186091921057665, 4190719335723585, 31, 0x2a370bc932090ac1030113ee9f641273740a602e8bb58920b0995d0f814bb5efc50e0632eae00187bd21204ae0a6558fde0dc3ca247aeb2cb43ac085b3011ef3222f04b5e5b398093e393c68046b072f20a8fd987141bffa7a860161da7de8b13fdb8ec0211560878120136e5b188e4d026c218711a0005a4990f0832c44fc530e2b911784128ab9795059eaa66a02b6870911⟩))
  (.fork 4190723489249765 4199885928042335
  (.leaf ⟨4190723489249765, 4195667576666665, 31, 0x20c88e10a023a4068192b77947701033465010572b8a807034a732d9c50b5fe657010d5a4264333c10a580a5427c9e031cb4de50038e0493a42d6e532cd0ec65c2b240271a97540174d6bbe84b16d52a806336c9c381f38f1df406338ba24826d5814f11a6ac3860c3eec1a62321fa353b21218d7d3840233f5a6402908941e8053b4b7f404880bb00d0861c468000fa10d9f7⟩)
  (.leaf ⟨4195757576666665, 4199885928042335, 31, 0x8dbb0b580ca1f05c340f6d3d64210d3b17d306e1264ad4087e6e3df06e867c743079168e74401b7767102151918b5c75ec4b19c099f42f394318d0349234a706c1ac10b4a09980759ebca201d01422e31c96c7578813ceedadd03b6048e8402a4e72f40698983854047fc98f7002d0ec31c02ea7fc2822fe87f0c822007c000086072633025eb266fb01411556e02fb502b60⟩)))
  (.fork 4200073949364585 4219786075343515
  (.fork 4200073949364585 4209430015656485
  (.leaf ⟨4200073949364585, 4204333323333335, 31, 0x218711a00055c0829202733798450b650d131805a7dc59207f7d198f00af9d3f1b16eff89edc3746f700d03120347b4153f04813011dddc3406e3681be40fa11ad2943d2e0c036023f11d1182102bf6230d8652baf0163d0e1cf28680fe8603f1077c2a006d012ed8245b69ec41027e9adec88e5e762104fbf60b6053d0e762f1cefdf45443ce4c25640388c11720666c4522c⟩)
  (.leaf ⟨4204337508357485, 4209430015656485, 31, 0x3e363816302eac312ec49e472ebd091d27e2500cac20ebe11971abd2088c23cffa170b45255c0dd85525b099f42f39474cff8b26085579f4183c21d1df0187fca48c81affd4bb2071170577c066437c4d00a5b1475056821420f023653034ce3a2332600312473af81f92c0dd81fe1cb7a186c0f7b01d0c7a8f75184c17442ef0db6ce1ef4a223ae08b02d7a63644133d3851d⟩))
  (.fork 4209489113132335 4219786075343515
  (.leaf ⟨4209489113132335, 4213349521176415, 31, 0x608bf27402dd0e9084023e39211016ca1d6d00e2216e1a0aab8b84d0a6a30b156126ad8133012c3052aa01958cb3541b30ded2b011dddc340c6e59e73a00738d505c03199a8fd1102f0043c1e9981c40003cb4d39094a39af0010a3cedcf80390664b4046a8c0864900c1da502150f1326c11d0ec9be0e979f1c6c28b9589850bb0b92fe004fe39a96032a4c86643c59565f8⟩)
  (.leaf ⟨4213458138288765, 4219786075343515, 31, 0x8742749541b3bd41d94400288010025da9fd4405c1c2f3f0c81708e8c09e4f759e17e8d59b401b6251f5124a522d57c5cbd480932014a74a5ca8b3e67bc0218804af4029c1118814ac7c4a142af084c2f0fddfb5d50922c4cdf81a80368d7424b182d8403123eaf783e2eace9a0e10d8f4580826d4b0613406647cdccb9269a10f49c5637c323e242d2082772e494050ae50df⟩))))))
  (.fork 4219883119635415 4374447685443515
  (.fork 4219883119635415 4294689993423335
  (.fork 4219883119635415 4256258920750235
  (.fork 4219883119635415 4239366120711235
  (.fork 4219883119635415 4229871676145415
  (.leaf ⟨4219883119635415, 4225017980642515, 31, 0x1a72a3aac18749855b465e22a3af1173af885435bf0027910762786e44fa71fc9a0c4cca24d410b8ca7c9010ed8beb0cd34e600d02e58b7a6c624e580e2228b571a9843ae531d2093a61551c4bf1baaf01fc1cca91c1592671b801ba68859432d3d4a7f0cddd807840e8b444e4073e53cfd84a91aab55061fd219443c107635d0698f06414248e1a0bd1c4ef0bdf04d141887b⟩)
  (.leaf ⟨4225357240798765, 4229871676145415, 31, 0x130a6cb2018f6e5b3c86ec8b475092f0fefc844be9435e0e7db19f283dcfc231100c968f3841968cedca09afcce0504ff86bb1622b231bff03779e296008990e0a205372792fa095c5ce0f812f8955962a0a6236e0093cdff580373346a182a43bdc9e00b423b8b8353b3943e0b46fbf77405685806f0bed3ad67825d1ed47310b0710da4254d63fde40664284e00b2649b25⟩))
  (.fork 4230267049364585 4239366120711235
  (.leaf ⟨4230267049364585, 4233743403323335, 31, 0x388c8d3bb0ed5593c74035a4e900078b30c400035a4e9000245648a4c416c02c0d0020f2919c35ffffc7506634e6d6408098129a0fa8447cd40d2362f950b1b3d47c81205f22551b54f612488aafbf20605b034b538a73851dad04be96b8047ad4ee19809247d99e804d3b76e2017f9c24b404596edd600babd3ca005289fea70b17441e3012fd7abd0074ea020646d41f77fc⟩)
  (.leaf ⟨4233767085343515, 4239366120711235, 31, 0xd53bed354abf7b216001c003a04031ec943ac02eb70b3522a0e1b5d09fc75507f28c6657c5422dc3316a3e37eef4942a0d6e11a00cdd978f80709ea6ea0d319f484855029b3191617e3d23c43990bd530566567fdc297ad31b90ecbaca36409495887c0c907bccc03b705bc972ca821516822b33fec100d693a400140c5c4c2028819b0f8035a4e90012a0653a80632f4aa66⟩)))
  (.fork 4239385966698765 4256258920750235
  (.fork 4239385966698765 4246203739586415
  (.leaf ⟨4239385966698765, 4243026628288765, 31, 0x1f7c2eae063668cb50245ac955501a770172c39fec4c970a9e9fac9c095e442660a70bab0c4035a4e9000204dd80f816194d0c200d693a40008eeb2b2d0b174f1da81535a5c0906c2e2f9d00e6c4c0d413961f2c60604e102f833a8174c041ace188f305c843cef49cc9b414314207af1140d4fac5a6030316f6885cf4ec9290ae1976b7c46eeddcdb05a5e87a883a21d87a3⟩)
  (.leaf ⟨4243033332333335, 4246203739586415, 31, 0x22872b17501cb9ecff86155c11180e6fe3cd604c86ba89201053ff4e80e67f26a31494a069a03241ef33018c6638b3401c592d3f1891cd25e0170d4b1e90451d42b6c04448c3af00493fb8c82fe6eb4250197abeb8c08ed406b206cbd618742540be400080d37743023bbbaea3081e6c3f3052e4c5558165d447b7c035a4e9000161a2f77418a63732300d693a4004a8194ea0⟩))
  (.fork 4246474489249765 4256258920750235
  (.leaf ⟨4246474489249765, 4251742969457485, 31, 0x9395f65e60fb73faaf41295a7afb038b9a21a8230dc4eea0275fa94087d0e603340737b4465802657fbd41dc1d317f40bed719050edea09b7c1be9f25e10f2d4ee8346156a0c9d1deb90655816e369ac902c39a54a80406c1f7f016d656544ce6eb4f660938b71a188de9e4a9407e740e60807f4c20fa10e2a3ba609b915d6d30b1c0de32c51e1e23e41231246a9c8378b8c50⟩)
  (.leaf ⟨4251838219635415, 4256258920750235, 31, 0x1d271e7160dc5ec7dec1ecfcdb4a00001ceff83925e82dc08da6ac9c8ab4e9b1aa01b0db4f8c2e9f10324019d3e5dfc2ff97b9f211ae19bbac5205b923b01d1d3f8883a03477740664a113cc2daaf25c303a87453480e30fa04b017d83cab05c7b57d6908abe020c866d29fbad0f9126e5581e30450830e40a0c99c12e0ec3ea025f4d34acad089a4810868c6a1a4dd8afc2ef⟩))))
  (.fork 4256307340057665 4294689993423335
  (.fork 4256307340057665 4276332988823585
  (.fork 4256307340057665 4265722706954585
  (.leaf ⟨4256307340057665, 4261337596676665, 31, 0x5c7d869bc001e0caa0857b55902b05cf034cb80411bf12709407b83941d33b5d472a3816e6d429c237d341386e1b36c32dfd7c2801e3bce26c46cf694011733fcb26c048495dc5078280bb1c09b081c405de286dc0c002716ddd0a4094123024bc04a7f24bb3220780ee7e4ebc02afeaddd014468832e1334451e983ab3dedc61036214f1c044b986df26b3b7eee826ee6fdc0⟩)
  (.leaf ⟨4261371270176415, 4265722706954585, 31, 0x5fd1cc9760f503cbde01ee26987e11e44a7504714941d270a29a339e03d85653770cd89e426c141b999590ea70f68d0380446cb200cbeec7f028a7c36bb01fa10ac60006748cdd0455970a3c2cf0bd68d0abf2cfbb822d43eb624be315bd802b09f66f604ed52294c7af78320804803d8ad80c0fa42f209cbc2f6580125d08df2b00160034058cb0a6a00b545f71c1ba574db8⟩))
  (.fork 4265926531542515 4276332988823585
  (.leaf ⟨4265926531542515, 4269960803423335, 31, 0x628cc992f10722cecf01ec791a21026e7cf5183256826170cd95946183e332011f0958f3e4701d70653af0daf7f55202b2b345e02f41dbbadc5d591250c02dff86768055da37bb0b9e357e34295f47bb4037db8b5d40bc1fdd640618fe741c0391fc9e2035b3e24a80e56659b4120700b25c521540ae20c6ebcdf48134b20a811d556de52443868ad6714b948535c09dda0665⟩)
  (.leaf ⟨4270049196576665, 4276332988823585, 31, 0x3aa807c2f4c23e0017c54b9a4fb1034f2a49a07a9a1451d024ce08d4812f1d43921699d278bc2f8ba435c05094d8a4c0340326af2fccdcec741f2b04c9e30652f2550d03d519900203f1a3b82cb13e0f236e6caf56871fa4881e16d4b4259005ebc4b6e099545af6c18e07bc2d06c498ccdc562892bca0c1b33ff004fee5692600b145b18475c8829b60096603a7c20272b191⟩)))
  (.fork 4276927825264585 4294689993423335
  (.fork 4276927825264585 4286064190364585
  (.leaf ⟨4276927825264585, 4281765443333515, 31, 0x7295823ac0d1aa0627416fc3647b026b3983dc2f8c5b0ae1b2ec91f3c0619822f7108423908028644f3f31a49572e803490ffe3703492be9303034eaaa116e63e071009946e8fa06a13dbc7c0e9fadf630faef125a93093f4bfe01a1bfafb45fd6819fd06edcd4a6cac66427d5014efe145c12c0a0235123a7b7ba87de0045bb0b39fbf4a40e0da8c1c01a9e1be3c0e17d8660⟩)
  (.leaf ⟨4282014966532515, 4286064190364585, 31, 0x3cbf0ff9a0030237c380a60fea64012fa1d62c3aba948a005c4dfa01817115461410e545e5c006ac9a0ad1703945b1408e702f9d152c06eaa01ff1488bc0ed0939a8ca37da4e89060fc4ff4c138c31ffc1e3ce9173837802c797075c81d0203f42afa1510f580ad1439cb91020174f0c298c33c8a8135020ff9a0ac1715744950e328d6d4059aefa12e07a2cc7910146934337⟩))
  (.fork 4286208443433515 4294689993423335
  (.leaf ⟨4286208443433515, 4290855443333515, 31, 0x218711a000ed90d76d093819a3700c39b7c71005cff4b9404c5bf1500c243bb7c81123f59a683df4215b909a57c1f3841f326de90b2619699c4636f5d9200ddbd1d2462bc123c8020d6f924460071ccde0ab7922b941382225bb0578727144b0bc392b6037abb0eb0497300de2052ca4cb5465ac2f1de0d7439cbb0016899ef00db27f27582c95ba11204a2ae5e54167aa99a8⟩)
  (.leaf ⟨4290865443333515, 4294689993423335, 31, 0x7ca911cc8020d690480218711a000478a6aae40ff30ded506b37c63fc1546d675306135775cc05a7dc592069af5d3d4a3741c8260861c468000f5bd05bc10a3a81090080aa8d6f08f8888b546ce4bd884006510adf8786593e5d0d32d067e45b886f89c03ca77cfcc479afcbe30d0c1ab9b08f899e43f0e58bd8068060cd82680120770bc01bce8f3b3026b0c893422203b5e3⟩)))))
  (.fork 4294854912423335 4374447685443515
  (.fork 4294854912423335 4333591605676665
  (.fork 4294854912423335 4313615806954585
  (.fork 4294854912423335 4303943014656485
  (.leaf ⟨4294854912423335, 4300585477867665, 31, 0xc4a0db6040b93e894545c7a770130a9038bbdc6c68e0ef2048f809d1c221dc056207586660c806d0c762900e5146c006d5aca6c32280bc8e0090ebc5752021e16f65846fce21011112cc1c280d03be0fb03055e7a1018ff2ce6f11b229bc102684384f0092656684c1bc727c26189c88b3519d1d4a4af1331d656cc0d3a0bd6102a803ac50444a2fd92070f4d077c540e2612b⟩)
  (.leaf ⟨4300622568457485, 4303943014656485, 31, 0x2af1fd5b021bcbd2f0040a48c1800cdcf364c0d3778f9d0011fe2b74c3416badf034089b7f81484eac0204ea1bcdf816b9823a0095fa6f9440209e347107f72c7864084fa15f00424eacb4c47718a11916e8e960ac0cc1ccb3c0531513b102b118b16407311383340a14977af08a13351187b9117a6a07bb72e440a4d25bf620828dc22c42fcf72958125b03634033688b586⟩))
  (.fork 4304026377867665 4313615806954585
  (.leaf ⟨4304026377867665, 4307849508201235, 31, 0x2fc04c4ee07daecb26c03131203c10d75a481416c415fbf1ba9c1c2e019037fbc7060ebf3d241cbad75c213ba86c75c03fe9cdea0140d0758045f2832ae0e4db91ab0033822771014fca3e3852ff2c0c40495514d4c5bb7fe4460c432ad3149ef97557b07bc6302900990e62eb288cf186c8192335e6712e6e63420133d3851d0644a5cd10095b5783e0f52f6a068142dedffa⟩)
  (.leaf ⟨4307910680176415, 4313615806954585, 31, 0x887ee4b8b0b3c85f0d845419911b18585c80ec1f1eb11e50df048a0801a74a620541ef8eb170cd6357f6107f539011c1b098c8ce3467842530474c5bec102534e25640109ed898033f0b7150274f77a2413e5b35724081590d6f03e390031c63fcaaa2005c9c935288e96626c20a9c04c8640be0023521d4bc02e1c6c08fe7cb07684e5288151ac445a0bdcac51802db1f990c⟩)))
  (.fork 4313641925264585 4333591605676665
  (.fork 4313641925264585 4324033332333335
  (.leaf ⟨4313641925264585, 4319728529042335, 31, 0x13314cce52c033cea5c393ab32701579572cb476f4fa55d043de099f81e1116ff10d148886cc215880b23130a6ca9a4481a09bb309d782e7fc08a04911c264e62bd5051c3430d40e90e4349006ebd57923bff117c48176c18ad40d691923343a3d3210308ecb550a01913e98701d9c842ec03b1a7d25d23bf6de88c440523ac01288d9ded403f71ed9828b5cdb80873691e652⟩)
  (.leaf ⟨4319743649739765, 4324033332333335, 31, 0x24317ceb60a082661281fafb28880390ba856815af025fc0526a8319421fe49e4a033038f9540c963727e00d693a4001e2cc310000d693a400263682f7b049b6b223011dd656990941da87e409b6114850854e216dc7e444e7cb212521780404a9742383c23a94cf0774b6a6340cddd8078436c76b17c0a2da4171c169842cec1cd5d40f3c202a49fa1075ecf6a24d4c98096b⟩))
  (.fork 4324233333333335 4333591605676665
  (.leaf ⟨4324233333333335, 4329553845811235, 31, 0x17f441dac17f618e0a01c7e695c4018b3e66a40d667342e04e1d82d5c3652638b11a716c48401d65c46f800f15de05caad73fad709cf7b566c0981704bf028747e2088bdc65d61337e3fc12811724210a2d23a5963057da8ec380fa0dd531c40c47c7e0128258261829b31682844613db3482dfb72ad90823ba4bf86c08ca9ee00d693a40009036b549054a55eedc035a4e900⟩)
  (.leaf ⟨4329616259739765, 4333591605676665, 31, 0x6036c520b0017d78448035a4e900014d4184b418f7bcfd300d693a4004a8194ea00ab41160d408098129a0fa8447cd44698086e002d2fa3a280aaebf78704758c6dac035a4e900078b30c400035a4e9000d3f2659e81584fb8260144378dd0983d8560d0a09489c8c051c171ee1b0c7b1b8847780044154666b0730170b5ee56004d9c94847ca05816e0dfa5abd380d0ff5629⟩))))
  (.fork 4333743403323335 4374447685443515
  (.fork 4333743403323335 4350198415556485
  (.fork 4333743403323335 4341929786650235
  (.leaf ⟨4333743403323335, 4338519672854585, 31, 0x27ac73bcd33836be62442b56e64d111d4ac4681ec7dade91d3baa6ce913eea92bf0d84e13cc005bce29cc0c1851fb5c0828f79270e37e096705f432e372044a1f665c0f9c1659302b4b08d601788b43671b87c5559c0b724e424065abfeac0057002c3e11ce614e0c4ced59f28041dbaa85002cf75d711ed3625c186eccc0b5808312fd6ac15da7ff98056fe536a408d27e522⟩)
  (.leaf ⟨4338716761711235, 4341929786650235, 31, 0x32d435d9a0122f0d084006ad1e31011d69f28846371f577030d0e06600227d1b4f0fd0bb8dcc8ad496d840bb569b9a8031980e4600b742242851c996f9402eaf65b8c1aed222e7010388aa341d7bf644e029a40de244618e84bc13b5cf56d42779b76bc097f9853187afb3e3ff082c9dda6c163b06eb51405ec1f8c319defd6305cef248dc105bce2b70006028c783b2eb28d9⟩))
  (.fork 4342122740260235 4350198415556485
  (.leaf ⟨4342122740260235, 4346461040542515, 31, 0x114522e50911731655f407b2035e6041971e69c04ff407d5163ba660c03819093cc1370b06264549d0f6b214a12ae37815d8d8f4b081b307ef4241c98ccf00c31f9e8030766618f11d75845a800300cb4c00cff250a81cc8eea950a99cd46c03ff01d6c20949917a100b0ede706023bacacfc211328fd229f77c2f4c25748f7a7094c20dfc060f141cc4000165bd18457f6ecbb⟩)
  (.leaf ⟨4346744084367485, 4350198415556485, 31, 0x564af2d0f2359eb7c7594ea5ae01b8ce69202a1a097d809487acab407bc4db4d0adf9197a8314c3370200cbf618f05a2704fac07855620fc22924f77c039f13e7300f58159fc001ec062fc380393ca20978472c18754c7603b0c7191fb880b41499d6015af68ee44a98d7ba50f1a7d6028550fa16410c80a7461c87ff4be9704a9c9ffd0061631e4c048839ac1c06d308221⟩)))
  (.fork 4350218729823585 4374447685443515
  (.fork 4350218729823585 4362975880364585
  (.leaf ⟨4350218729823585, 4355107350260235, 31, 0x3516bd300863df2f0010d3d42cc12b0e2c74038e281dba177f1bd6a4065dd4129005022ea782ce8e6b491251c4c51c2e24a729817c042bf300438bf8670be9c480fc0da14b4d424620ecdc0764e1c8ee0c3dd1ea045b88e2e7b2dee134c683a686964f15334d19600a6a3e5980726c5ee2809bc79c262f6584f6480e921e74907d01a93683b7fd9df10228caf2907dc8ebe40⟩)
  (.leaf ⟨4355134001798765, 4362975880364585, 31, 0x37176bc910d49ce59f4446b1054505bba757543f2f7217d1fbd0cc49882c9e9e6e0f1d8127c47a48bb0ac627c7d94f8214662f1b00897c03685b7871d651fc360591830a5640b6357c77f5701026e16cd04d0440f0ca611e57fb232fecb17856eefad853de4e65ad83c888d8230770c4133803e9855a6199e5046c911587c09408d86ead38367586d640d43577ea011ec115a5⟩))
  (.fork 4363006308586415 4374447685443515
  (.leaf ⟨4363006308586415, 4368163468457485, 31, 0x18736a34f04b5c30f5ca6609e7371a792bb7ac3478f9ae5115387aa84ebb2c4ff8043c1529043296363261730b06cf022131deca028e5b5f8c184051fba105875ec805da7f96a709132d339c12ba60c6f143d66c49042a438ad60d9aa772c014ed7e6fe091a92e2d008efc178c040fe2da2c93d68c5bf1077ff751c49f97e5dc0c1f3e0f6c3926bc29113543e5f50321026d21⟩)
  (.leaf ⟨4368558271711235, 4374447685443515, 31, 0x2b5300491010e28fb2c79149d6c7043d682c84490e04bee12f045b3c0a0002df46022da3a35c73c1ca2d50cfe5a85d04d0ba969502d549e3a01668c9ed11a0e1a723c4aa0bd9510f11e46a2c94a937daa3cc6b3641067a7eee1a08a763d20457c5cff1307903700681fefffbef136741c170426f169f407e1f753f87d89fbae1099942f76c1b1f439d61bb3642c080fc8fa4a4⟩))))))))
  (.fork 4374921345967665 4999794193045415
  (.fork 4374921345967665 4686358074735415
  (.fork 4374921345967665 4530948138288765
  (.fork 4374921345967665 4453367476698765
  (.fork 4374921345967665 4411444892686415
  (.fork 4374921345967665 4392151786867665
  (.fork 4374921345967665 4384689993423335
  (.leaf ⟨4374921345967665, 4379819296954585, 31, 0x30407c6f3017a1da64824196581900963273bc1d47bbb0c05d9c3ce7c03e9420bc2a4f685af81ccb2e6cd0817eab1589b3b921272b5f4b3cc037f6899fa032d35e61015a98626531b27c92943af5989453c979e08e43aa0f50a908ede63a3411b379cf61e0da76470262a2460d0bc9c230d814b683725094081d7a82f533e0df01d4a77be00014aab860478cd83084def94259⟩)
  (.leaf ⟨4379832746967665, 4384689993423335, 31, 0x4e12134d804cb955f180f8f10e361c201634a81700659ca1925fe482054f233b9f01467a073c90a29b48a00fa85c51414776bd21201c0169881f5b101f107d556b3004f19a07c422eb56e7b800929353706cf4a6cbc2bcb3fb7d033cf554f0307655eac0d7f5b679411210ac000e5ce59bdc452d9d4690120770bc014d70ab3616e98cf208fa0c69f4410be8d85ac1accb7d65⟩))
  (.fork 4384696015632515 4392151786867665
  (.leaf ⟨4384696015632515, 4387982159739765, 31, 0x7ecfada910e8d5e26406868437a02a1793190430c21c4406b5e309a452d1fd6be04d48a5b1c13320ee290029b56f7002f146ee107d5aaf8d414b2932d5069c0fc51c4930948530082d6e11035d0e72ec088f022ba4134923db60286ed6740347bcf939230b4758504d4f1e498271d57b3940c562fcad0a3d3461bc12f5e267d073ce6303c161956d02136d5eef680e287351c⟩)
  (.leaf ⟨4388111345967665, 4392151786867665, 31, 0xa90195f921571f74383d6a2b3e80e6fe96c9c352c72342040663da9432fd1e70a00ceab1ec40a7561b140bf3dca56014ac128f0036b8afbcc2711cf0ed1de522ef908e4616f4c0448abd4441fe456f84220f52adbc1a075736302e8c13e4c340ac12e710b58c67646906e4b430b06a6136c06811a3ef00aa5c58640708b4e990430860a4025419d2611a748df37c3a1474d23⟩)))
  (.fork 4392209639586415 4411444892686415
  (.fork 4392209639586415 4403129553433515
  (.leaf ⟨4392209639586415, 4397644433333515, 31, 0x218711a000216718de801975ac270d20b9bed040ff135a527ef9b6d581f3357cd300ab0b3b4092939c1a300f276b55445bf6e72831b52ec10854842b549073a9809b844270085303a8ec153464940280c0885a929542fd848fd91c853ce17c2b281491c09daa719443861117fa3e429055140c0f10fe50473131b7003ea171450855a9caec75250d04621d8506f5c32a3043a7⟩)
  (.leaf ⟨4397880446566485, 4403129553433515, 31, 0x27887f2c20a0b14d024c2fe854d4140c1db8f013eb60ce72288e0b7302cbdb1a0511694691300ec0902552130b2504c4ddc0698d0082246a4c2e060e35103dfd2dc4011a9ee67b00e03e28ccd8dd6b02e07fb2124d044d3faee50766ada17c1054b27cd2e4cdacaf81ff7b3aa301606f10901d59c2b480a79bf6e006af97f66832cf7a35a00d1e9c191012b5485202085e1210⟩))
  (.fork 4403180583367485 4411444892686415
  (.leaf ⟨4403180583367485, 4407407581642515, 31, 0x43c7e8c5a10f31bfdc43ccb2bf480a573df4b005012906c0200018b6413d4c9cee036e423f0810b9e3b8b1623520218191a5e4ba04c6915008902f8a54707fa0c9bf4588fc41af05cd9d7df84ecb00a9a055908f62025c6b963b389a61d92c3e1d772bc05285dc99400510136907529c56ac1047578210ff35dfce02bca4e5a21ea221409c7bf33b831008f492b8803b6ea3ab⟩)
  (.leaf ⟨4407422208586415, 4411444892686415, 31, 0x73e972b000f5b9cbfe803561a4f8027fd451b4528068003181f862c0c1670fb63b09e9ce7a5c789df78bc00309fd9e0b4840fd8a0ef2f46cf011c73f31205a4cf3c103f8233f5b0312f70f9883915a24d129eff163c3c6792d970a585736b05822387f50591a9e3f422eda3cf602ec1caa0403354bb3f098625e9ac0246a533507d01b1b2c150e16a1000d2a5e3f818e9410c8⟩))))
  (.fork 4411466361750235 4453367476698765
  (.fork 4411466361750235 4432629978942335
  (.fork 4411466361750235 4421128170176415
  (.leaf ⟨4411466361750235, 4416013004723585, 31, 0x135d8c7801643e369606673e3be818cc4b75b4148c3e2a61f9103f76838fb072de0dee23b97c207bb4cbe00e03e28cd498ee926100ed19b82c093a3154531352929f4029495a9f12d6c4d860098e1226310b3ae58d01b9d672ee06db8bd72423f2e85310b8eadc6b819c933dda003828abd80818c026602b24bd98801f29eba80e0eb64de442f633791060116c5603ea34f4e8⟩)
  (.leaf ⟨4416096930542515, 4421128170176415, 31, 0x1cbd83683087cde5bdc7a5135aa4042a1e804400dbf04110a0498d8b096d963f391a3cd925dc09d3f95b0034b9b04d013314cce532048aaa080047a8300083b74fe143a80e774224965be52003a61d1fb03a20e08282585494cd25925bfb3404de24f73183761d8c81fdc6998700d9baa0a057a9ed61f0ce236faf84ad585c030617ffd76cdbfe4d0e816c9cd72a803030de48⟩))
  (.fork 4421128323854585 4432629978942335
  (.leaf ⟨4421128323854585, 4427029786650235, 31, 0x6087d5d46085667f1d40281659ca2cfbb999ac6e6bb36b20172e16a5401276344d1141d415f808f4e3af907eaab1c7818b5c1e4631e0c6423c77d5ab07518d1783b9c277b6a7410f07685f380b0464d5720bf367588388c8d3bb1c099ef76c28b478c4903775e4ad42907565dd26168710206e40173e40308c398341b252c20f143be1048c4447515213840e9c9b821c82da50⟩)
  (.leaf ⟨4427100705676665, 4432629978942335, 31, 0xb93a91d5e1733e3fe280c4233b9d029434b59051da4705f0235eb475cafee56b3a03ee15a28826b0fd64015dbe006702af02cb03077159ffc456606f728180cee9ab4908f70e28117d121a2094217fa2a0f297ae94c4082d3b9a025d0f48bc1c7ea7a4006b00655dc28d6e687910abd277e832b44d13703f94cde580f8d8727307edbb6558f8d40b9e60e2738e584101a85fca⟩)))
  (.fork 4432709138288765 4453367476698765
  (.fork 4432709138288765 4442355564276415
  (.leaf ⟨4432709138288765, 4437018664188765, 31, 0x22ef2d200174dbe5f0346b09dbd027d584b8c1914235531a54a5251108a87fac40f1c8799f402f3eb3141acc12a99c27ebf75ac0309cf10dc02ff7d96f0c1db2f5e44b079a4a7009b914b0c311f9e90003d9f97f6867fb8fb8903b49450b80570b3011204885a86c369f3f5430ad1bd9bac8c0e6f1a6023bacacfc45d1f04c300e7dd9950481025177133f689104011a0014d⟩)
  (.leaf ⟨4437022798586415, 4442355564276415, 31, 0x932e48f0303e2844b707e5c89960116c464f3807eddec8c258f7caef086d844df902748fb7c40d02efc702b614623f068bce43e01d461880ec179a1aae308dd8fbb4019821a4990352898468232c4007529654f89683df3293681718e1de8813c98ae3f12e83f325c18d520bdf065c46b16c1b2da22de1c2c82fd802028d99fa0087ff1b9415a4856261ba29614800ba59c230⟩))
  (.fork 4442769956532515 4453367476698765
  (.leaf ⟨4442769956532515, 4448092441542515, 31, 0x436e99b45002a1060b02a2fd881102b28668541a81616630d50dfaf2c30e6793260880f453182865ecbed08e620c1e811814fd841d8ea7270806d308221075f9b32bc4bf2bcd7205574f4df427e8709f5072dc08834aeac9968404a4ef60707ab9e307e1fe6a49db4a84b128083d51cde6f8031b2a2f607e54444b40be0f76022add1b8a3c08eeb2b3f26eaa609102d4681961⟩)
  (.leaf ⟨4448145915632515, 4453367476698765, 31, 0xe22f874b059aa83ac842b0c4192017bbe5c48e746f4cdf1495e387a430b01fe450cac9794f0d3c087084026f1e70983c300946f0d66698b9cb4f6f445b0009f4afd43060c501d30018a82a04a56a8a070326ea1ac0167beadda017d1db6440da9a7c6d0b7fa0fea010859bb6e189e173cb405ddeb6da03e6b432fc17c51cd951f8aec2e4831942c2af15bfdb2354442e2626c⟩)))))
  (.fork 4453489394323335 4530948138288765
  (.fork 4453489394323335 4492123432333335
  (.fork 4453489394323335 4471597904723585
  (.fork 4453489394323335 4462440096576665
  (.leaf ⟨4453489394323335, 4456767011176415, 31, 0x1cfa32981234ad0e64638c64b6110862c1f280f1fcd5890002b696100285a8a591d56e0c5b809504ad0206515f33fcb1f73c09c01578a5fd4291b388dd0534b229345b38ee24707f8985ec0103d5495a050557817c41b15b9a112d7ca4a4c000f52e7206ff0897e42f1d550db03e2ab8a98444a3919e06adab47b80db6bd51a036ce30c440aaf872a8093de2b65c04913718a⟩)
  (.leaf ⟨4456909665766665, 4462440096576665, 31, 0xb55278e81262841ac42d6cb7bc409004208980d1aa392c08242578e8339fb98f52a0711e1f47587b7e5d031fbae5a8000708b9c0dc5de4e3437c95e4600177e37b1cce00568460346eaa0d0050f93eae00e5bae904a4e8dd5873095f1186413b5e44d70533417dec3ead02c1a0f66574e101341103c3275528e320226a9c7d73c90314bac1eedcb91007c84f372c72a02cf95⟩))
  (.fork 4462777686676665 4471597904723585
  (.leaf ⟨4462777686676665, 4466861021057665, 31, 0x3057864ed0d00b666dc4d70dce07036e0d26545969d2ff40289dc0fe07d9806316068efb02040205dbe4b094803f1501922e82e801c79f9cdc71f3ef21e08dfe7a7882fefb5b020f74bb2a20342477ed116014a4f3401995f82907f12fdf9807e351cd0006baaddc04047752b7181916296c06236ba7d17951a7f5821b2a09320e49af0a44668daa93816d43d2d5012ad969e8⟩)
  (.leaf ⟨4466992780364585, 4471597904723585, 31, 0x36956e2c503e25ed61c25ab4c4e619150d0fb80794cda3f08127c689c41c20e8ce0c6d22baa400aa6743d105a68772c4ae64b0c2037c8d9760339957cc0067e923da478ca4628139eed83da81fb5609eb0f807d53ec0a1443b811012f54ad48cdc70f4c043df2abf005081df5b0b395e68fc0703dd360038e8efc300e0cc62b802c8926af45c244f4e52e2472e0a04414c6d1d⟩)))
  (.fork 4471645063032335 4492123432333335
  (.fork 4471645063032335 4482026628288765
  (.leaf ⟨4471645063032335, 4476702382686415, 31, 0x852ce7340011d9417c409988a3d21ab47b08080c194ca7d10605c7818263d706f11e5e34ded40f92f2a90017f7c74342f533e0df01d9d229f824d91873f09f35562203ec0f36bd01d5eb4bc471554e61f1e15f3ae3c0db82579f0a3fc0a57805c381b5d0472ff94b84837a71e10a1a8c50e88a14efefc0e5088e40062876fbb4067c3a3fe13a429ce850586d028bc58d384996⟩)
  (.leaf ⟨4476717186145415, 4482026628288765, 31, 0xe77c5e5e0afb1fa4fc6452709700b35ded9fc0155621ff0c6350f560a325a918917bcfdbac90d442c5b308de8c38f44e56553c102611dc82c219460b0704dc9458640d7dfd0db20790f3638472b0ce7800a9aa5b988d524e67111cd25b0280e28c62a30233fb45c0169bc5b2b17166c438c2298a2dd309b7d6bb90174f443090e92598cf83cc630a101cd4b233bc78eee92e5⟩))
  (.fork 4482033255160235 4492123432333335
  (.leaf ⟨4482033255160235, 4487212313323335, 31, 0x67f50f6f612165e19ec0e51b6a0a0136cbcee42af55be000f36ecedc830fafefa32c99b379a8454544f8608ff2b5bc48c4bcd7c60ccc624a482f7a4f4bf109f3da4e41a217120413241dd344105473bcf047efcc61c718c3b7130b35acb1841124b265f202a2bf2d877a484136063f85cd500160baff400a257054414776bd2120f55783b4f2e9012f701a5ecbd180067d08ae⟩)
  (.leaf ⟨4487530676145415, 4492123432333335, 31, 0x171ebb3e0d564144f00734426832131dd77e407de85f8a037aca336802688111a08635d76a44326c00871f3f7761490c4045e4d1271c73be4715c2314a106432e8842b18aecae0bda16088003fa446f0049c40d62040cb66e9b173b87d2a853eab3617041df0f5784fb7ad3c001e57912f80c94cef4f0d218ac3a41830c8dd7095aa919480148e0aec14d9b7f62c4b94194eb⟩))))
  (.fork 4492124119635415 4530948138288765
  (.fork 4492124119635415 4508734691413585
  (.fork 4492124119635415 4500411327145415
  (.leaf ⟨4492124119635415, 4496022740260235, 31, 0x38bbdbc1f05ae608e80cb623938d0487ce97603cb1506890e4dc1b5d02626c557d1a829e382851be71fc11dd51c80cc03ccb608a1834ceaac8701c5f5ac1ac7823acc2156a72bb06aa60690819f74c49b04179d1d0c0692c91b503ac2b4b7005516e54d0a9b0355c016907dce30dad379730218711a0000ee6b28001dc7848cc05b2bc68c0139dd1eee00d2ac14e40703dd360⟩)
  (.leaf ⟨4496181418357485, 4500411327145415, 31, 0x6e3e980c934967f9c8c1ca6bdc4124c8e37cc80f534091d29521fa9d40ec0902550f4fe7025008657e3b801871042ac4859b2eb90024ff7fdc34138784f0c9473d3a41ac592bed020a04442414711482002b7155be407c79e37b037a53765c00211c45a08597d569802cd159101f29816fa87d4c838390762e87968111d3bd86253ee85acc13408bdd000f276b554280e64c18⟩))
  (.fork 4500669984343515 4508734691413585
  (.leaf ⟨4500669984343515, 4505204071957665, 31, 0x26bc1362a0e286e331c34c3bd8c220d6669300724c2f2580623a68bcc26b000ce018cac76f54bd2343f5e021ea642e47d191281f109e012d984f727ae3f090cc2bad815d20856c02b7155be45555dd3bd121b8c7a440093fdff7086e10957c26a17095a01871042ac1ffb2492b096a7d6c840ec0902551ac1d2581c1f2e03c0806c4cc61985d64f110f01db8fb4f408110c9d3⟩)
  (.leaf ⟨4505470429042335, 4508734691413585, 31, 0x1f8d56fa20f1291864c08dc98cfb009a2044680deb28cda01f7a17e2800616473306a69503ec47af30fba08872318440734426830d564144f044deee5b604c342ddac218711a00072447833c1a23c04fd16e45bf0c42a55c0bde0f000a33f4359f3c7470199ab742c2f181ea610a5baa5c7046adb5e9008b90ea49c0e30f4ca4030ec63d0482b6bb10f06fb57d550588f20598⟩)))
  (.fork 4509007350260235 4530948138288765
  (.fork 4509007350260235 4519349213132335
  (.leaf ⟨4509007350260235, 4514290554433515, 31, 0x212e592d21276dd20c444b8ff97c08f49672f430fafefa319ca70d83400a74c365065aa81ad41b855cf6423a2dc146c769971d6012e50653ac5366dfd8b0052382bb07eb66746101e57912f80b75aa863111080ad745b7fb986f1974373ec0533c6a42300fe911bc05a8106ece106432e884040cf04992dc593eea809d3f95b01adc7236c44d9310e4e0484f414204ebeb9def⟩)
  (.leaf ⟨4514387431542515, 4519349213132335, 31, 0x5ef3f6eb228c96a4624030c804330ba030e4942457bad690c0649cb9c0215ee3131e352fcf4c06ff837f42166057cb05627b486305ca4dada062074b122325cf87314015e4f5f6202a2bf2d802f9494d6038ada4624133616ef60f741e123003e490efd125df383d411fbf318717393ac2805c9e67b3d0bde93d2fc2614b241616de214e7037a3bcc7701931898bc23fcad6f1⟩))
  (.fork 4520072019357485 4530948138288765
  (.leaf ⟨4520072019357485, 4523979586811235, 31, 0x5f0a3f92b0169b687ac0620d26ec045c1eddd881cb4658d00a864661c02e232fa50cebefbd64453f2a38c03abdae5cc2321288a20ae1e1bf684e3fada6501204c2aac3a496633e1831d07f005bb7cdea0002878c90c169bc5b2b0701a78cbc4226abcee15f69a0efc5252a50800f99ea003c5ddd0718c030599d6fc13fe1ae9f04dc9458642b18d7d121aa03917e8074fa1c04⟩)
  (.leaf ⟨4524012064349765, 4530948138288765, 31, 0x15e7ccd20c0082367f7c19fa48f690ce655f300344d5bf6719a7cba4ec73769977709f7afd1986454343ee1af28d74c80c32573e20157c1a9e46eeec53c500c2ea47807da481f040e4a3ec488806976c7f067c3a3fe09bc9934b40893b16b1027c3a8380320cf69d7828ff0295e13c8e5d310a841ab48901d5eb4bc4c81fd9eee15c1b91b703204e1b691665c995840e27bbf96⟩))))))
  (.fork 4530961245967665 4686358074735415
  (.fork 4530961245967665 4604658888823585
  (.fork 4530961245967665 4567867240798765
  (.fork 4530961245967665 4550302829823585
  (.fork 4530961245967665 4540027980642515
  (.leaf ⟨4530961245967665, 4535215391798765, 31, 0x42edbce3081e775b64192a336cc0bfbed6c0821115971f009b914b0c923555c3d094803f1500205dbe4b068efb0204e1294970202c42a756c02a78ac3a1171b3e69424678659f11e739b59c752a52c6114b604f7981dcf28c7216d6f49698701c5799001c0f74d800e430227008eaa55ca810f7caafc126e8a5ce84322478120e2236c1580159eb27e139fd201741ad354ed9⟩)
  (.leaf ⟨4535591637954585, 4540027980642515, 31, 0x10c056824048acf9b8832ddfd887232c9f2c780e6fdc4a10f6a3b0c9c24d47379e07b23e83d4b30fd8d8108c9713b9016f3ad3f2039c8459dc52f07eb790c18c5d3b824010822602e3b8c6a43052f3c6222060d1ca423e8c84b8060b0d7904884aeaf8a08c26120d8625e82945086ca824c85e5469fd6149f0b7ba45601b701601f8d473401e9a59f7d004a9961a401995f829⟩))
  (.fork 4540242949364585 4550302829823585
  (.leaf ⟨4540242949364585, 4545901988823585, 31, 0xa91422c50702dd51ac9f16dedb80083c0fb6c103d5495a1ec6d3e7dc14d2c8a4d1317e9e68c18a1d2352252d2845e009504ad02088589da680c62ec0c4125cbca7b40f1fcd5892430ac2c14591aef9c001268a47fc36f43d3e93368f3f8ccd54c2ab2802981a3db90639448780fab40b06814cd05f7b04ed79135c2461296c101400e3844633a7a72c0d6ef9e86c47aa6ea95⟩)
  (.leaf ⟨4545960052045415, 4550302829823585, 31, 0xdfa4dd451295aa281c55ea88ffa102aae79180dcbb76f706e94bedc4308897c122c357ddec40420fccaa0d66698b9c23514c4ab0637af3f105ed2da6281a3ef5d1b015ae4f2160b7012a4bc04f213c0d0c2c07f91452578e1e913104f34fc2c7c4c6df0bfab2e8b80c0e5f6be0ca4101f5405eef97120c23b0801012220218e09236657f499de8ec1f10996f04c41e3f906fe⟩)))
  (.fork 4550535633686415 4567867240798765
  (.fork 4550535633686415 4558892694443515
  (.leaf ⟨4550535633686415, 4553999905632515, 31, 0xc5976ce25651b0550155d3d37d29c80f10bc300f678e408341e99d423988307a07f0f484b82aa5ebf850c399e4c9835437ebcb06a058598c0aca19a150678d5a5a4104c81ea8002a1060b02dc04a92f06e581ada00e03f83160c29a157701387a0c9015bfdb23543948df8d0144d8fc5c42540be40005f14736540f9ad0cbf01777adb681a09fc4a2121b982a2c10859bb6e⟩)
  (.leaf ⟨4554072174735415, 4558892694443515, 31, 0x13dd4f177624cb923c0c1f0bf6e2d1ed4e3e3740305678171fd7d77c48468c5447c023bacacfc098dc9f4506ecbd12ec211fc76801c3d37f84422b03b4230002b696100285a8a5902e09ebadc3fd53ef0213266436d83a0c1fdda082e528260427f23e8f052cab8e6c055e297f512eec5b7a413939bc7f07c05a3e9c3ab93531204931620d453b7b5b250e657ab5d44205ea412⟩))
  (.fork 4559031020711235 4567867240798765
  (.leaf ⟨4559031020711235, 4562975761711235, 31, 0xb1c4f2750bd8613b982a54823450a9e35a46c2248d60df14ecd605dc1cfeb3de906cb688b780c6540bb60342f6829418d520bdf12e83f325c13c98ae3f00001e2c9c6460b2dcb0696b2c6605040197e5084926c2f42d83cced500572bff700b223b98e17f042e0843b10599b31d461880ec32ddfd88738d8ffd1540d02efc700f8af030a44d7a8962301410e66780066c1e88⟩)
  (.leaf ⟨4562977201413585, 4567867240798765, 31, 0x491c795d52366d46cf0011a0014d049ad6c3c482a26c4c700e7dd995060eeb606316a75d9f180a50d3a0b1fc831a61878d997c37015c2cc0440b8f891d700d0b2095c2f70a6b0e11fcb3c154311f9e9001f7b2ad38c0f26b9da602201124441f6bb2c9b1b890d75ec35f0ae9420ae6ece6f403f37f06110e06349c89c192fb6f1a54a525102de8b469d0bd7d2634803b93c435⟩))))
  (.fork 4568176975343515 4604658888823585
  (.fork 4568176975343515 4587516050635415
  (.fork 4568176975343515 4577776431542515
  (.leaf ⟨4568176975343515, 4572806107313585, 31, 0x2395c551f009aa8b174782b148572817f92b940f8d8727303f94cde5832b44d13707f4d9a99422dbe3395180569e0c032d11020305c9802f180383d5d0a0450d5a38c039137b8d091361e3643158ba75c10b211916065f4c74fe3c30cad35456606f728019713c13899c8c5c4209ac3f59000fb8568a212671390741f5ef58340e5e69b8440d796c0d8148198ae2808ab916ac⟩)
  (.leaf ⟨4572856066532515, 4577776431542515, 31, 0x1b252c20f0308c39834a4bec7417007072db3422311ce6402146083600c4ccccf30a528d4364216c1c88801e6ce755439dcfb8f418134c6a5cea2a2513d06cacc75ec09e4570d822b052d8a014b65166f08ce63b5943fe5caca106573c5dc53482c9ef90049d8d13405cb85a951a4d15081c05375f4ab020d1dc4dc34c4aad861dbd711eb88fe2dc2c003bad725e0101a85fca⟩))
  (.fork 4578214184301235 4587516050635415
  (.leaf ⟨4578214184301235, 4582704097576665, 31, 0x19f993a2f01ba9e48443cf79537104d9741d041bebe26601327107c6813afb47b50024643d8c04de24f730ac1f2fc8018d3f8e1c0e90149c444c3ada15713c948f210a290cc8860774187fa86cd96076d19e7069bd01e5fd4cc912a4e3f2b8205f9008b01b60797386bb29b08700fbc6a16428126362c1a55db8bd0227e31bd2087cde5bdc1ccc2b50c35255e2cf42059d6465⟩)
  (.leaf ⟨4582793444467485, 4587516050635415, 31, 0x524a53a79026384898c154e3feac18ecb794b80ecc016fc03370526ec16b9823a00b59bdc6bc39faa0154024e8c55143c3dc12bd444163b6bc0380f8a33081eed32f837b88ee5f07fafaa51c374c770ee1801ad5a0c148c3e2a6161a697780713b6bb750d87d9c3e805e0d550f1288a754b4058e0a9a7178a90ebc8c0cc3f0e700c2a8045418276deec0617ffd76c4ad585c03⟩)))
  (.fork 4587912064349765 4604658888823585
  (.fork 4587912064349765 4596422064349765
  (.leaf ⟨4587912064349765, 4592445566666485, 31, 0x1f406c6cb0091a94cd4294de35aa03bf8fdd481f9fd70250591a9e3f40eec8ba5b0296da10883eda449780a585736b03bff6056e001a0ca0a4c4ab67c5502587bae1c62614d245204bd0dfb441a98f9c224321e1fbcc66c9a14309532bac58035ec0f85264154da28465ebe4af041df0f57800a5e723e037ecea7c841168b79001e57912f87d23ab6b200e6ef7d541026d4469⟩)
  (.leaf ⟨4592510921057665, 4596422064349765, 31, 0x38caf9f6f0836b4153413237dc6809da978fc0394ab8b8405ae608e8000109483507529c56ad2e313db110b811327b85aa8fc54d0224338b98173675f7e0a395054f42faa82c72023b28f75c16fb8e9260d7639011c5a56a65000144fa995020d9082880191ec3f80588d48086079cbb2d3413d4c9cee1647d546401a09fde2910f31bfdc438407b70002e1db55681e5c302be⟩))
  (.fork 4596764047954585 4604658888823585
  (.leaf ⟨4596764047954585, 4600200025656485, 31, 0x2cddf17ed0251f5990c1fec8493436375ac0b80380f8a3313cbd20370020891a930250a02c102413d082708216d59885368ff02b0c56728fa00ec09025507792436f41c3c7949d02e10407c82cbdb1a050da0c0cd64678be075a015a118f2027757b0220df06d58c84295697d0108f8b2cd016706659504d2e2416c0a3de2efc115dbbdf3c16b9823a0008f492b880eac4f744⟩)
  (.leaf ⟨4600239433233335, 4604658888823585, 31, 0x698dd616f00c058ef4c60e79720d13788558f045bf6e72800f276b5545c2155eba08f2a11df012a7c1b6d00ab0b3b401f3357cd302632a4dd4143cb79710cc7310e744ed848ad3103fc4d69407d7343530b2aecb18401975ac271d10432a7c2b82e9ea301cf0392c40d1e9c19131e6496ebc9885403a1075670ad200581bc42407fdecea8caba2c306e03642a09402def6902c⟩)))))
  (.fork 4604919453433515 4686358074735415
  (.fork 4604919453433515 4649801584443515
  (.fork 4604919453433515 4624674519042335
  (.fork 4604919453433515 4613763419823585
  (.leaf ⟨4604919453433515, 4609560429042335, 31, 0x77948bbe409c473c3b4225a3e7e30e913511b0033aac7b11d1c9dcfe0320a8d84202e1703f783d6a2b3e809502f900035d270ae80a9253b89800d1eff8c026f8a59b4158d43e43005bc87afc616ec8d1b3312da0fa82156a72bb056d98e0840991fd440009f44ee9472c73ddc92190c0ddf09c5f15283182a68350c0e52b16ee086165e3ac2216a4a55192500a0300ea3b054d⟩)
  (.leaf ⟨4609712591642515, 4613763419823585, 31, 0xf35adc3b0fa5e14c2435852c89f21651b9fb4484ca0a05014f58ba7c942dc1e1710c30871100a85e4c64128a76f04c175dd02ec00a28a68102871eb72d0bf1ecc3d42b0cbd2310fb15eaab825419d2610430860a400708b4e990d5148fb8c372e82d3304782b8db496d8a6763096a970bd804619fedd091dd215307f48b96ca0448abd4440cc0f9e7300e4acb92045430eedf⟩))
  (.fork 4613893989260235 4624674519042335
  (.leaf ⟨4613893989260235, 4618930243233335, 31, 0x452d9d46901c8a29ce019b562fce0cf2c008bc3e1aeca650792a29fb853fc3ebe80024a4d4dc714b668e02a0b001e0c98d1888c82428a6d22857000dc7319e901cc0c970fcf52a0b7bf272fc470ea80180351fafcec392af436a00fad61e38161956d020bfa5eca3028f4d186f03158bf2b453fc77c81121e39c19005e714970026f34d374475382d6c0ada390d0c17422c944⟩)
  (.leaf ⟨4618942342333335, 4624674519042335, 31, 0x2502075ea1a81ec25a0577eb8cf4082df930a0356b12b830573fbe6180f70cea7a02f1eb235c11707b7764c83a20ecc0b50207161cbe113750466109b2b13f8c07a687d4b957de059f470260a318cfa01034a3fd8a4250de940d2fd7c5d1400a92fa9f705d5eff12c1fafd4f4f0bed4014c82a8d5836c0140ac5d7041fd609703bb03f2a0082bb2e6a602d25f220c098d8e2b3⟩)))
  (.fork 4624821430057665 4649801584443515
  (.fork 4624821430057665 4637559903423335
  (.leaf ⟨4624821430057665, 4631243969457485, 31, 0x766f19fdf1f627eeb841f87dd4fe109bc5a7d04d9d0705c0a491949180208d9fdf2359bef5e067a7eee1a1130e142cc265fe90d100c70b9a1884db310fa343c3260d4463e215260118a710ac683869c8f2054586f442171a33f119138bbd60050b6986d259cd46cac686cb34f20aa63b23ac817daafa304f912822c131d614bd0be2e90d70b073c9a3f0c3cab014c2ee01e2c8⟩)
  (.leaf ⟨4631332600739765, 4637559903423335, 31, 0x71dfb312902f8d9ae9c12bdcd4c7197c265ca45bddcf2840e49af0a44307cf83db22f65f0c8c93d68c5bf0c10b3ea540835a21f110b6f210d85041b34930dc5af145019dedec10096f8a121817bbe40e315cd40aa504161d7b20089e6fde74c8d143e8f17393ac2801a01f87e10542e32084296f476740bf70d0700454e1eaa155e554cf78ab86c984e03f23e929018de3c830⟩))
  (.fork 4638069680176415 4649801584443515
  (.leaf ⟨4638069680176415, 4644675477867665, 31, 0x367586d64236af68f7889f7c8c5b20e3f5356c5e352329707a93c7a6829d1562ea25c68c4f1c0b505555920be3fdd4818c4c723e0ebd95cf046571cf76e1678eb13ac8ff1347a71a7498522c174b9004907561ee3a01970be1eb2f45a365140d9c689230573fa9b482fff5a48603a1e38f9072f38e2e82dc3525954216a36397028ba75f40420789eec280305bf7c4d81f6ce7⟩)
  (.leaf ⟨4644865998201235, 4649801584443515, 31, 0x8dfd6977a49ba1d9e9809bc79c2609c155848854cd346580e9a1a593c71612b62428f5fe456806cbf0ec2123b6c3ac0311061ba50920db11bc8ace4bf6511009324780438bf8671c249719ac444817066038db895e40dd492ef20161b721bc2ce8e6b4908725d4a5420f95ab9208b5ffcd240ad9865cc0b823edfb8483ec3a3000a131de8010d3d42cc0863df2f000d3f1c26d⟩))))
  (.fork 4649907219635415 4686358074735415
  (.fork 4649907219635415 4664406774301235
  (.fork 4649907219635415 4656365628288765
  (.leaf ⟨4649907219635415, 4652757458457485, 31, 0x183ab51100671fa01dc41c47d23404d2c910340f25074980347790b10129bf4b9a10a5337544158f1f368042b48f63c31c647ee2234d481b040df8724800439bf81cc271c95c2f001ec062fc0f58159fc039f13e73022924f77c032fd28b9c2a1b48ab5043918bab8167b8aba60ae7b3e78822df193570adf9197a82cde38dfa0a86825f6056f2510b7096174bcfc15898a736⟩)
  (.leaf ⟨4653082441542515, 4656365628288765, 31, 0x2a67351b001c25673b015bf94da900cff250a800300cb4c1eb8116a64914cf8d4b0dace363f40bbfc1b3b1b8c88695c056102f7c01fcd0e2a8063f5545907c05a3e9c12d84afcc0e782abfc81f0dee83e013fd01f541065c79a70229d88f50285252a4e072129f5041546915c21a79029b583294e61490047b511d06173d82b4127f9e433c2645b8b730ab790251c0eee7e900⟩))
  (.fork 4656426176650235 4664406774301235
  (.leaf ⟨4656426176650235, 4659584325650235, 31, 0x27e4f9bd70aa9c7915c28ada87550a46fba0fc02dd0890a0a6ad9d43c0843c07a10a214e0a90499c4e41d15fd7fa8d80227d1b4f030d0e06601859dab8207d556b3000e87e9d35011d69f288006ad1e310dd7fe46ec47e17d7e81e89b0b36c2c4f84bea01039493a84696c0aad1f4081e1b82adbe93650844ca3f4808eeb2b3f02c3b79c180e64bd2aa05b0622f682961c5f0f⟩)
  (.leaf ⟨4659984128249765, 4664406774301235, 31, 0xb011a4230708a943cc4947ec7f30e37e09670388a3f7fe016f38a730361384f303434ffecb40cfb409a9009dd167882247f2d16009d34f5e40eeb5c9782545e0d4d03b232ba9401fc4029d47b11bd56f256c58299c27ac73bcd098da2cc545e64030650006028c78105bce2b712366e3e68203911e0311866962542513526041da698d25823cb67fb0008cbe54582779b76bc⟩)))
  (.fork 4664448676313585 4686358074735415
  (.fork 4664448676313585 4676171539364585
  (.leaf ⟨4664448676313585, 4670503892686415, 31, 0x15825f4a509140dbbf88bba91618104440b86c8167926a8340c866c900488eee7628d484f34410eb011ca11e81141040c9b981c1071a202b346237c08341cf423a2b000e85a2d802719952bc0b4be8e8a08cb452dfc6a1586d30134cb421040491ac0903a98fb33f82b9a14d411f2d9f965090f800fe6041dbaa8504ced59f2811a4dc3df000a6144070a93542c48907a8bc26⟩)
  (.leaf ⟨4670510455566485, 4676171539364585, 31, 0x28209984a3f236b9a58239e776ac02df988788227d108f70daf7c80dcdac704c9b0a6cc5a0a050588908910f0da29fc2570eb788286d2ff48430e6245790e7e270efc0f9a19f08006c12b3200fc1f7442001482e5402a0296793119331b338026aa2c5d22f4fd63280a776090116a6c8a95081c03d7b7097f3f87b02a720958c2516115c841dd213bb0170661afcc5fd863828⟩))
  (.fork 4676256596676665 4686358074735415
  (.leaf ⟨4676256596676665, 4680947500739765, 31, 0x8ca2c4e49178be5f14410d1f54b8000cb9d94005a205a6f045817f1d48d401e0a80d8a40b1381d7b3da8911beb35d744c86ccc1306e6c9e51823b3ab96d154c4a2028150da2b5314398938488eef0fc482112be7f5c0863551770c486ed2bc85636eb3b1b69ccae6409b611485030ba24c142ab64658d049b6b223030c57e27309ba270a182ebf2dc9f0a9268c9840e42ea15a⟩)
  (.leaf ⟨4680949196576665, 4686358074735415, 31, 0x4b3760220c1cf607fc080250ac30d8fdfe5b8a2d736e0200be6a0ec0096fd869b216d8a570817ed34f4436b1f78bd092bf37cb80c867adb6c0ec4d067407939ee9a81ffd312c3249768af9c5e2640e7001990df13428d14ec1a03ca231d80540cf8a7e092fa33d1c33008c7b11286aea5e06f78155b20651fcf9f4149fb86b204227ff80c2b46a841400f277b9193035128ac⟩)))))))
  (.fork 4686384193045415 4999794193045415
  (.fork 4686384193045415 4843867664188765
  (.fork 4686384193045415 4765356796867665
  (.fork 4686384193045415 4727032140798765
  (.fork 4686384193045415 4707595776145415
  (.fork 4686384193045415 4696141786867665
  (.leaf ⟨4686384193045415, 4692019695443515, 31, 0x4334c4df50546b111681da1394a20e2969e70cce758900527c0d196dc7b23cf76a00ed3929640bd95b66e07aad4d10c39010aef509d3dde8900d516d09f145390b19ce64de7f57098ba64c282a52993a019a7a8151029a18a52804b42505544137ec937462f05b5281f1eb11e518585c80ec2ab0298fd038065e1e40cdc149bb05ae608e803cf8e87fd04e4db375c4ddee8437⟩)
  (.leaf ⟨4692059756766665, 4696141786867665, 31, 0x45ff01b20235e237ac03373cd9301029230600b1e4f2170ccf042960be929a5c12aa665bfb40b5b3d252015889f7689ceeb0c760bc23d72302c90ec4cd00c6659e9428cf7a87d0bf3bb5090223a456ee10c68af4a408774b6ff040d5f35140723b85a11c348446f81194d95711a879035e08fd75c07805b1057efc0f5743c880d018955f403131203c197d73e15c0b035a51c⟩))
  (.fork 4696502430057665 4707595776145415
  (.leaf ⟨4696502430057665, 4702451249201235, 31, 0x6e05343480cafbe0d501df8d2d192dafbbc09cbb60bf30d07fdecea8c46574720f2832e3436c0eae330b5092d660d2c3b49008d003303e79ccc23024d0400e03e28cc33688b58609c473c3b4225a3e7e31d6a119b447f9cf8a9a07bb72e44094cf72dd702519c836466afb58a4301aa9dd4c084fa15f007f72c78640209e3471095fa6f94416b9823a003ecfe922c62ab4d897⟩)
  (.leaf ⟨4702613213323335, 4707595776145415, 31, 0x38c40316b034fe4a9f4286390325012d1890b890c6dfb590202aa35bc36ad4a3ab380e15216c2013b3a8706135775cc525b0d6620a53063a78726a4b9a603593556343a49d79f515038984ac06818e14115690d7d4c04619fedd05f686a1d44cc7595b3015d97ba5cd04c3ac4007eef62b9c1b2c5f2ed1b1f4824a4730e7f44803d63eed9c2bac27fc1052d1659e0560b6bdb5⟩)))
  (.fork 4707716240798765 4727032140798765
  (.fork 4707716240798765 4715714594723585
  (.leaf ⟨4707716240798765, 4710963462045415, 31, 0x30387bdee0b76d3385406764918405bdbbc24434abef40e07f2ffe4b41c013805a23fd6c37700075b7dff0083c3e68405cff4b940c39b7c7101cd0d84a1037c0afd702abf2f4560f8059ac743993250c709c473c3b4225a3e7e3025c8bc13408911fee104cf5bd3480481dc2f001833609a00a7561b143ca9e75ec4479afcbe303ca77cfcc5b886f89c0103f2b9740ab95d905⟩)
  (.leaf ⟨4711260204323335, 4715714594723585, 31, 0x3045ea7e29b23f66244b076db490371615ae82f56499370239c0be7459054e79c1352ad25181711546140f77c816c018ad7a08108b1161cd07153f928d04a2ae5e5414cd2c8ee13a4a287e8016899ef026df45932837a15bbc704aa3d190013db43eb00107fc1ec838fd2ae7825daf4f2241382225bb0ab7922b9434d5f6eac0cd9b90b0c663306b1108ecff3a642282f8ef9⟩))
  (.fork 4715939290364585 4727032140798765
  (.leaf ⟨4715939290364585, 4720422990642515, 31, 0x1a84f6f1f02651ba3e831254e12104fbf91fe41683c58aa05b5efb25c111d11df905593269743490ffe371a780bab7069ba0b8d70186608bdc5c44ec21b0120770bc0452d9d4694118fc848c013344b840a70a69bc01b58e012000cc94749059aefa12e01db6ccb68700ced727051b65fd10daddc45c8004500adec3e2eace9a075c81d02007a780b1e0bf62af1e4727b03828⟩)
  (.leaf ⟨4721085776145415, 4727032140798765, 31, 0xcb0644ab451c9565f892bceccad06684762742a3ad1f150be2e90d706d591e1c10cbccf71c8089f11cfe01e216fc3840b2eaff14fe82b36840e69fc2f20718a06c082818a36e30eaa01f0bc917f5b50213062aaf080e17d866001a9e1be3c3af5989451436f4c5e42d043144214d6f4d8cc084ebaaec014efe145ccbecb390f1701d16d780686febed0b20df05b85a83c484b⟩))))
  (.fork 4727360005632515 4765356796867665
  (.fork 4727360005632515 4746702082854585
  (.fork 4727360005632515 4736474489249765
  (.leaf ⟨4727360005632515, 4732644933467485, 31, 0x89f4f832102bfe72e3ca8f93f2850c9f0c805c44c8f872d0d9ddc22cc2b71c12750226d11008549a08dcc0879e0c1c067a66c349037fbe1ca05c4b40b7b18a33264bc20edd3f850809cac64432d978ed3115222a6082d5ceec3209559fa5543bd2372f411d23b0f84376d1e4190b1036dd24691bee9221acd4f6084463e215260118a710ac89f65b4480d3041278015b6b88aa⟩)
  (.leaf ⟨4732713517313585, 4736474489249765, 31, 0x2afcb3eee0b3c2f5a3411bda4f6c008fba79d005a958ca418f6f155a44eb7d738d110d15406c094f3201b0247dec69842b9c90a6000c68002036c5c425e0ea0df6b241af7ea4c20b264fe1fc1ee26987e02f75081f091357d8720a76c7137c2bf0be52f259aeb08f81b6ced8a5167a328290134b20a810c6ebcdf481c6e26c340d69c67ab847807b8280026e1d1bc05c8b07de⟩))
  (.fork 4736567982854585 4746702082854585
  (.leaf ⟨4736567982854585, 4743172594443515, 31, 0x4876481840dd86d1ba04cd1147a604b9da14e4e17701e30068eb2f478306a838af06d67c586c0f121bf550a34e259949debfbbec0f36c2ca8c1940111cd09eea12c1ca823f1e6122229486783c704ecc11c73246f84669b56c730a5160d4f4355db01ed0517fc7558feb341c231bce7a193c0fd203596008bbcb48012067dbb91190b7db8c218711a0001eda5cd5d67bc132be⟩)
  (.leaf ⟨4743206260413585, 4746702082854585, 31, 0x7fc5b86d005f4815d181399886f1048fb60b3c0a569d55f0af591eb4430a51029807a53ea1f02c10039eb02ebee02e4280c03314096a37cefc07474fe2205bc2314042638ffcc705370b41cc7d26dc05c0ba7c40c9006c36d3e307b58382cc8c788d0f7172401c5300aace944c06bd2f5e482aa2f18f50168b9d7c81d271e7160e3e03f6dc3c99bc92307ee14774431f22e337⟩)))
  (.fork 4746783119635415 4765356796867665
  (.fork 4746783119635415 4755771261750235
  (.leaf ⟨4746783119635415, 4751998534467485, 31, 0x4098dd6e0516ee7eb08de9e4a940938b71a18d4244a8b703c54ad2a4255083e74024db820308b2b30df00d8d6db1300188add7d07c379fe5805d5adf971b6b5b288c855a3dad6267b4c532809d7ea502020a6ae5881ae4195882d52a6c2f03dec6a34c1c8e62b17083278d66708c40956d82d4a3609a02d72e299c75efcb9b9022a9f3d9c1530afa0801cb5c5c34390283267⟩)
  (.leaf ⟨4752006010739765, 4755771261750235, 31, 0x34461f5401cd808c4c01b73e39f0197abeb8c2fe6eb42500493fb8c804448c3af22a6f418f006651557f179e82ea342f0d42a4200cd2b23b87cd21de1c0d210422ec090ad8db606a8f435ac01ead19751d5ef53f68072e7b3fe083b5d22ed0b84c913d09cbbac6cc100bae7b60af84ad46c15f5087130b1c0de32c0592658bc1a58630ca007f100a751a0dbe7c480c637fa86⟩))
  (.fork 4755835465666485 4765356796867665
  (.leaf ⟨4755835465666485, 4760088059457485, 31, 0x683f3801317746607ac218608f3201984daa983e6627a0703b61c2c1c27a3dc25d05c843cef41ace188f318e0034fc08d4d5c57007d556b3001ecba8fd912187fd38c1462c970906d4dbe13063ad4ce8a0d4c2bd5bc095e44266191e50def82af889b2006b4598608483fd070a10dd5dd3043fa21841d122007346c18ff5e1d30d66ad9364075bcd3ea022be4a930356a3c2d6⟩)
  (.leaf ⟨4760090094367485, 4765356796867665, 31, 0x97854383816af119b38216db69f50a5eb4c6e4159959ff710e642f54c3bf868a0e0e37e09670388a3f7fe0d319f48480709ea6ea0b5134fd607a18862a80e3a4af2e033a823407066adba0fc8817c1e8b0d9a1fcdcc2e24599d40d8e89e130b025f4fa805719970ac02eb70b35038eca2bbcffb7e256507960a407c0cede12d4052e1a00582695f14a31004adbfcc5c860d969⟩)))))
  (.fork 4765633608201235 4843867664188765
  (.fork 4765633608201235 4805105015632515
  (.fork 4765633608201235 4787583686650235
  (.fork 4765633608201235 4776488284301235
  (.leaf ⟨4765633608201235, 4769732950635415, 31, 0x6d41f77fc0c0dfecfa42c5d1078c01978671081eb292cba1cc2628d9c0a060ec23052172ad0038fee36f00cc02f898c17d0d23330a9b0355c00bf62b9b802d5ccfc900b699ee2a1ec6ff81307ce79964c013f9073f04698086e00fa8447cd408098129a0e70fcd6d057b91328e01750405a863784734604982cdd5c262bd9c6402349f94880f010eb6030a17039e80dbb81a3b⟩)
  (.leaf ⟨4769998284301235, 4776488284301235, 31, 0x10b8ca7c9074316616463cdeed761de5e790c83b8ce7415029075b800b93d7cc2b4dbff761607d0b8762b095358ff7898489cd7a0ca111f9302abd5ba170987fa0fa411724210a05c26c67788c4ac3ce206f7b143584a24274430435a032d030e1d9fd7120f6061d901d5fe7b314ca397e8018804fd011fad56aca0117121a7c04d2c785d86e77642b807f8e1d4f8307189c87⟩))
  (.fork 4776915415264585 4787583686650235
  (.leaf ⟨4776915415264585, 4781765796867665, 31, 0x449a1b1e600c9b707741b6251f5102d3a55ea05454c0f280efaae65046c42e97c20a4aaa1a2826bcb17b900a77d485484a47f73f07f53cf1f00451e9a0a13450621ec713bc2f7c0d7f77798415b828a2811f2e4eb9c385da3a3f07fda3fdd80f36c65961080a91b1432d3d4a7f01ba6885941592671b810468f5be408a7e20cf298814cad85e72ee83d375351bee03251e6f2a⟩)
  (.leaf ⟨4782059756766665, 4787583686650235, 31, 0x191937f7f0eaa7376640f019273310cc28204463726a9450e34113d38196db9e5a04bbfc7e7c158696fe40142b9437c52dbefbf739a7f31c8c88a1cabf718e5552848370950554154dbd90fc3834db5d017e6964d20237e5921218969bd2f4039be34dd16f1bd05b465f8460440abc2130bc079460621136e6877b0398da3c483731b812ec16ebd4637010a0b17583a0ea8ca3⟩)))
  (.fork 4788062040542515 4805105015632515
  (.fork 4788062040542515 4796255812423335
  (.leaf ⟨4788062040542515, 4792873371711235, 31, 0x7a2c178181c1dc3383e7c0a40c085579f4189b4d0480b1ce0b273501f555acc02b24f58f44066437c4d1c4d0c6a7008cfed17000a6fc7ce43b9a4622a0580fe5e04081c8155d0d0f35426c11a76bc2f05c7c4f70803b4e4a5918e16e6698265c7394f210e515f845844a84220df1dd58b8153a966cd01cb72bc343b617083113a2d39150a9b061cdf00c666a3f43628c7c20⟩)
  (.leaf ⟨4792899765766665, 4796255812423335, 31, 0x72a21474060399490c1fbacb34002c793c85c05a7dc59202b36b62841ff219ceb00b51b3ce827337984512f0e201d00b5e98d910c38c7d3ac71408eba00db6ce1ef41f8a438cc00c2b479f02f12e632c0b1661970488609841918cd842a281f92c0dd80312473af845a8e36fa1e1e0dd29019378620b03126492dc08d94c0d30ecc9d00f015703ae460177d94e343525be79b⟩))
  (.fork 4796301554433515 4805105015632515
  (.leaf ⟨4796301554433515, 4800791052045415, 31, 0xadaf0883d00ec88878c0f6d3d6420ca1f05c341c8991bb00b12e230a47aa0fc07408fd9150d418ee7d12f1107f1b0e00a351d920095aa62fe4240174cd70bf3dca56013efd82d8223979d88400f1e09010feb7189e8245b69ec40e596c53a8075ecb2f60616c9a2181e4297b5c1bfd89e5f4422f8a52f0e3f4ab9e033631043c01c156484c377f1229221fb3f531c6f0c13e40⟩)
  (.leaf ⟨4801006010739765, 4805105015632515, 31, 0x1d4b7b4e53634c66ba429b18fb100830280bf800c6717020260fde8ac0826e7c0806bfebdf5c030a73d562232e1bff005f0215191aec0e327002ea7fc28002d0ec31c047fc98f70741d2042422a6ffe7e02052da1986a4666d7c0740508b8c07981773009a10e13c0a28f589851866716de09c6956e8104d7d121e8739e7816d079168e744011b0ff6d0ce1752d580bcb41c01⟩))))
  (.fork 4805145087576665 4843867664188765
  (.fork 4805145087576665 4824870759942335
  (.fork 4805145087576665 4813981335811235
  (.leaf ⟨4805145087576665, 4809328935650235, 31, 0x7aa0d46202f764e0b8582154e0605329bf0e40cbd159c500b4fb97580481dc2f00094432e54e0c301ab10aa10b97703d2c974ee058e1dd3d85479d77990cdbbf5cbc3eec1a6230ded67895004b46242e0b50436c0403c1c145f0ef87ba4901f38f1df410d848d7ec9f883ec881047621c901fa640f360c7267557cb50b559c507e27733d40d64d558d04f799c608266b70873⟩)
  (.leaf ⟨4809393984367485, 4813981335811235, 31, 0x5d2d6bf2304a2ae5e546b729423405a4990f08218711a000a5cbb14f44ac77e9b90211560878b13fdb8ec0861c468002eaa6d4b7093e393c684b5e5b39811ef3222f03ac085b301b75430dec868ff55921f8b5aebe41d3a1baf100255aa3c80c188d3d201828c72480187bd2120d6dc0f6940261c7d13052ed7bf142c265743e190830fa481438c1c98023ae64e848a9600fcf⟩))
  (.fork 4814100893423335 4824870759942335
  (.leaf ⟨4814100893423335, 4820462245967665, 31, 0x9d992245c083b74fe141b6b3c10f070efd7f7c0c8b4287f07fc0beaa8818672dca093289fa1004daf564d0306cde1ec6317d50a00ac8e907bc2eb522b60461766bc701b444fafb00d1b88d247257ef2210eac6992944366c522511ef9c32c4895a2e61a1c84c17bb0547eff604084b3b2a902886cce5d3cb609bcec353d4fd7003271a9baca835d3e182eba28d62c0a60fea64⟩)
  (.leaf ⟨4820677009357485, 4824870759942335, 31, 0x9799a65a251a779ee41e04e27ab07ccde78f0024a852b80c972ea0381137f5b7d04798e79b439e6d7e07047c10126c4fadf46f31030dfa28810ab461720c862cc97c11ab26af7090a373a0823afd705205587610086c6e9b5e81ab4ecc260346c2c29a0759853e4832ed972580dc3ef362c01e473f6c294cc6c5e453b25a7d218b463c99c3b5ece18204eeb2635419b0c93b2⟩)))
  (.fork 4825063823349765 4843867664188765
  (.fork 4825063823349765 4834148196576665
  (.leaf ⟨4825063823349765, 4829235556666485, 31, 0x357271bb00a3cd7ab400330d2d7200837747ac2b5342411155b5ff1b409847720b03f6f5d72c0e43e0532262a29059c1443dd51b0ff513a1a84ee093f4a00dfb22ca0298e98249009bd3b4b8000ec3b4810df0cec94438d3dc611367e329c8235a4cf472f323c4ea01d3241fb305baab5e98b50cd60da274eff1d4c170e2e70c07942e50ec10a181ced03280521200d0eb926f⟩)
  (.leaf ⟨4829320015656485, 4834148196576665, 31, 0x25b4415f30a7ddb68680e573443700660d7ed859266feaa07b2d478c86d33eab250c5898d26c28cf3637702618df06c683465b1e01e036fd6017d47ed681e5e3761041b7bb766f0159a60fa40f05432650e8f43f808148e0f6c2081bba3fed895905b2a23679009ec2594ad88d18abc0497812e1022ad0f965597b002bba8b2a07ee9973e81a59c71021870f07ed02efd8202c⟩))
  (.fork 4834186482686415 4843867664188765
  (.leaf ⟨4834186482686415, 4838914419823585, 31, 0x1aa9d68d0071fcb417c1e3f75f6b021e6c433c284167586523e945f00064c5ec4000ee6b2800218711a002191d02818395984a1e040549fc6009dc5a00b0faddec9ac22431234920adb21da82bb754b0402a2fe1ee0086b1533d028bfd2db82e2f4f0a10cd93111c888f87009c07189a53343e0aef5db1b947d339c306ad245202d8ca094c1599b01972dff369b8823cdee71e⟩)
  (.leaf ⟨4839004002423335, 4843867664188765, 31, 0x886c61ef00f5d22b5434d3a5cff095bf4bb7cb99f124790edc371bb0000dce19309c1ef183c0e79fc14b0f95c6196c345d301d5231f6c3e9c0b9767c1e03bb721c78098637c1b0999e412e866b45ce871a929cf804218711a00072274829c6becda8ab02064031a4019780fd708a3a6323052c00f0770d4642c2981bc641f7f14df1566684af94f17801c2d385f5489907672⟩))))))
  (.fork 4844088874343515 4999794193045415
  (.fork 4844088874343515 4921978756766665
  (.fork 4844088874343515 4886069460635415
  (.fork 4844088874343515 4861508049364585
  (.fork 4844088874343515 4850883622132335
  (.leaf ⟨4844088874343515, 4847134343735415, 31, 0xa71a3e1400cdcf364c172355386022a9f3d9c097d34d2b01a3af035804649d54d2d1974a860485c06a280363f205e01c957582e0c63d3f97c2aec07f0a05c082d418675eae12e01e7b7af1425515061c09879d10a82cce21f930a1f301e2407193a5b204a6ecb5800366788d401d7f32afc48465577c056831b15006c36d3e322ae0e655c0a927def201977504a45db4618e0⟩)
  (.leaf ⟨4847172174735415, 4850883622132335, 31, 0x98360c2220b291dbd011592e5b20ac83a8144101485c7401ec6c866c012eaea8d0666529be85c46b3ca407e4ea02f427d44bf270741f7b8e0686c859d507daecb26c6bb139641032825c2d00829ab96206b90656200e2e6886a145ca996e010f5c699320a80bf14c2d4d00efe2622a5abc02508ddd3b02a028ae680d5d81fb4046044f0780e6a2c98401776ac69c6b9c63de6⟩))
  (.fork 4851089319823585 4861508049364585
  (.leaf ⟨4851089319823585, 4855971095276415, 31, 0x7a5de736118407ed200f4bf01950d541d98183b1958d6e13d5be4390974c8eb2615869728a41700e02a1049d141bc831c6a131b0701cf47184f612aefd18cbc5caad6cdadbfbb10408bad4c09f5a7e350e0212de68a40cfaf4a0cb05f40382b26a1deb0a535da478287edb4db0794ac0024066437c4d011e658f5010c7a6d97016e1f8cdc043191b1a0861c468003d97c0042⟩)
  (.leaf ⟨4855981674301235, 4861508049364585, 31, 0xe4979335d036274c1781376cb1d100c898f1cc7bae30a0206572e2c0c73374be720b2ec733b09e68c5bad14d92d275c1cae10e7409b115bb880fd8aa7721036dd1670442ba3fab0c247c8db89b10294bf134787828c3717b44f3062655c964403197c110b127008cc7c41548c20232b9101835846ae8c1936ded1d004993e49b18f69a561c88ce382e90392fe43780efe11519⟩)))
  (.fork 4861510455566485 4886069460635415
  (.fork 4861510455566485 4873412430057665
  (.leaf ⟨4861510455566485, 4866926531542515, 31, 0x1c22b64980a1a89c73c190045d9121be23a7c143f9927fc03aa82084ca2d6c3d170600e971444f062f9de0b7ceb192817eb2d6a813bb5c84dc81955c43d13f52d60e81980717e818fde37f40385c7058401dd34eb242e03631c90084c37ce023f8e7cac033c2ed968080de7ae404296c20dc125ddd0080b620fc9081b6571c6e068c49bf781d67f55d7033926005d639ecbc9b⟩)
  (.leaf ⟨4867292489288765, 4873412430057665, 31, 0x64eeecdda27ecc8666c23e8c84b809bffe7914047c37a7a07ea4b6adc03fc32adc05312a210405d37b48e023d36721013c84a2110c7d13a75494ad03b5f0b5195618c1706c51df03a7965e4d30fba1e5d1aac83e6e00f8c8ad7f0cf022e758c1d80bafa0dcc361524816c2b2e40337900654318217dde0304d565e0dac13a1730a054ecb18261dcff95297182a194acaebd23f⟩))
  (.fork 4873786431542515 4886069460635415
  (.leaf ⟨4873786431542515, 4880465761711235, 31, 0x971a7f2407606c3dbc092c5d2770b6c55e1e42a6e414e011b32d28844a26cca75075b4e0854e7bb031b70c5b77be004e284ae273fd1621ebc1f5291d7f3bcc65d5f84b03133910b183f5bec92e83e3770eb5240b300364cd0fc065aa165cc8755672b420ecaf60744816f38e3083c328a2cb9e4a0d9d06e7738ac8073c9c3a93a9e7f0b9c052af229f0df74a9708324271353⟩)
  (.leaf ⟨4880577009357485, 4886069460635415, 31, 0x6206928520f9f5159421db5e1c10ecdbad320301237b3f03f8cfcd7c66ec5f214052cafc05c0d73cc602006a1ecf688d6bd1a0f129de9e9e0788737eab058ac948d80c491cebe1508829590738a14e96000829e7a0505e718ff0835b96e1809fb752db22f6bce5b0c2f8bb57912774e846c2c7bb0c781411d62054031e7be9609899342e016640a9043883cfb4605f4509ffa⟩))))
  (.fork 4886141746967665 4921978756766665
  (.fork 4886141746967665 4903432423333335
  (.fork 4886141746967665 4895001125656485
  (.leaf ⟨4886141746967665, 4891151786867665, 31, 0x2c9e6a5d719b0c5a0dc5b5f7bc7203aef87dac185a19a80087b233698231a4b4320348e10b481fce6f60934d839fbf4048a0ed74039b2029f41eb5a32ef1f86bfdee860369be0d06f0135e4c2daa2411f050b6b69fc582058f9812d9fd17e812b6456be0e4efa0f506e866aa43011fcd27f47276c37f628904bd3f001a6845b8178a3dd5586d6d6bcba04aa3d19002a7e2129f⟩)
  (.leaf ⟨4891460021057665, 4895001125656485, 31, 0x3f0e69081a37036bb80841a2b7e210375561c218711a00113b515238371d36a900ac65d8df0034edabcf07349c52640a807e17d053da03b502adac3179070a2794d0218711a0004b5d5a35c250da72dd174747e2b01a344e6fa05ee6770909b10294bf1585be52e02c31a176b099f42f394062608c3d1b5730425c15c8c5d42002a70f7ec08e2d118305ccf5b490086e0a0f2⟩))
  (.fork 4895049933301235 4903432423333335
  (.leaf ⟨4895049933301235, 4899417825264585, 31, 0x26502908a0785da4b7c2377d0bc50375bba6ac0cff8f26401d57c2ebc042107b0f1668dac07050190e68c0863a5fad03386d62720309bc00205281f2b1f064c4665ac11c800aa02d261008a0d3b0882de01c4f5b37c203783e6f0ecbc755ac1876ad0690b66bcf1584171201ea0336a2788801536979a14a575827923a58282e00a9b225cc12bd5b4150540f5979423729e6d7⟩)
  (.leaf ⟨4899613163032335, 4903432423333335, 31, 0x47fc98f70741d2042403b9aca000861c468009de4b187a0582e6b0103fcba95de05d589bda822ad8203a05240fe8500cf6d1fec1ef77ab618904ccb15b0242d5b8283cb586b8b070fa0fc103e9e4bf3701296cafa0011b0ff6d035b02d030022ed23f620dbc9c79032ae63677012eec333817142a02a0e12c5924832beb121c00e860cec4238e1052a04ffc7bff8be70a8a32⟩)))
  (.fork 4903484033467485 4921978756766665
  (.fork 4903484033467485 4912687686676665
  (.leaf ⟨4903484033467485, 4908206555532515, 31, 0x170bd27750f164f09bc3468451cf225b24866c090018181039703c0e01122b43220cf8dc78a805a21d78e0ecd096bc0344f378f818233faeb803595b1e518f30543b0013814558067fb7bab03069f3518184d06419400ef5a63c0171b2811869dfd273011592e493c2cdfe50c401305e81644484b9a892ffc5f16105fdea855a0861c468000540a18e30bde2da0d4e5cc59841⟩)
  (.leaf ⟨4908320684443515, 4912687686676665, 31, 0x35c6eb84c033a3901b01c67ffac50861c468000903dbb1407e06667a40624f7fba0367f56fc81172f274b14511dfdd420b237f3216a8df544473878c0871007095544cefd4f6d807a42c172005b871eb3011279637415e86395e0a66e4b4940d50343fa12928c0a24d6637eb3e0946748750a14ccff5909c41f1ee858e45725f099f17b83c19f2a582d072bb327e003b05d064⟩))
  (.fork 4912943085839765 4921978756766665
  (.leaf ⟨4912943085839765, 4917442110739765, 31, 0x206b7b4ac1e4bb3b3341e7ba632b2dd34806880021569f909e65746ec304131a7d12a70da7282886cce5d177da9acf815f1244802ecf02e8c4058e0a9a7219e148c205d5d79fd3015ff6644408cf64e2b11f4f1d23c35b6b3c4f104760c1fc1c9e988e31215fe613c6184e209300f31bbc0c10b18eeb3021c8e2b4403e75d191054b5ef6782c43180fa0d7d86fe840d49d83d2⟩)
  (.leaf ⟨4917541314556485, 4921978756766665, 31, 0xeee5eafc02dd6d489c060ad52d8183a874bd02dc564bb109bfebba4c433644c130e1d364cc0544fd0132016960e4203931c3306061f309b148bf7732a70422f4f1501358c35a60950711870b15f11d29014a7caaec74d80e8060808e4bab4132ab5546102fee6dd489eb8269f19e3a0e5f4157466fd306eb3783141a44b4826158d210d9812d23c34c0d2d8fc860287c83b2c⟩)))))
  (.fork 4922198049364585 4999794193045415
  (.fork 4922198049364585 4960141813854585
  (.fork 4922198049364585 4939063184301235
  (.fork 4922198049364585 4929401709635415
  (.leaf ⟨4922198049364585, 4925177408357485, 31, 0x43f395e0709a257675482c8252e407e6638530034117b320e9d08c04c02c4395d40092a14ae02fc6a8c05021cf86dbc0b5a25c17071333028815fbd481e026541bf1c0fef6a3ed047c10126c193f87ee10786dde9dc33d5b523d09502f9000235f3adc401dfb1dfb029911d91807952e03f82a31bac1d02618df06c11fc701d51593ffcf5c0f500d9dc18e436e3fc52d698609⟩)
  (.leaf ⟨4925642759201235, 4929401709635415, 31, 0x36268cdee01efc2063c28b75e00018b93a4edc1ac3da19e0bc9020d581633e969104835f7bd403b9a2d0201fbbb218c083e2f71c224ae888105a4e452151b0b0ba3f815d51f46f17813cef541b076ce3d0175a776702319f82dc0a2e4f9fd80a018cac00862add2881a5ed23480b0fd5d16411ddba57c16fd299e1006cb5566123e7bc67d02e87646800ed66e096c1845f21f2⟩))
  (.fork 4929536931057665 4939063184301235
  (.leaf ⟨4929536931057665, 4933590703045415, 31, 0xb69b5ae9335809da681bba867e507328a0d001c9ab93b71349384c4c044183032311edaa710002609ef902580b74880bb04b4ae0346a1873012d1f932117299aa324c2525c9a811cac339e00e399a94e0b6a402638741ebffbf02a92257440608566c700c35e93180606f4e9d01bd1b841052a3caa67031523cd080967ae664039e55a32426907782e031961fd188c8d71ecc⟩)
  (.leaf ⟨4933891556566485, 4939063184301235, 31, 0x160c0610e1336b52ebc5aa8006470018288b8401c1713a812922a893502dbf2b2a108947d45493e64b3a30a31e6ba3c8a4cb10cc07b4d22950836fb3365296bbf482c678cf37e107047f6798308d94a6701740888d809010c41000e3617e3c824fed4d70023e9abf80d647f5be20aacca9643d86d8862074df357f814d9608bf1093736808013705b03069f83fcfc019835fb6⟩)))
  (.fork 4939101052045415 4960141813854585
  (.fork 4939101052045415 4949092441542515
  (.leaf ⟨4939101052045415, 4943127712132335, 31, 0x4de83cd960bec5b0d4c6816537970c3e7999201c07094cd04a3089f100d46fdd880d77bf6ff41874003390632b459e804ac11e4e1be94279e435d4b244b0d1d7066d8218711a000e43e7464ccd76a57030d8227aa940974fa48a01da8f6d88347b957db1d38464b28070b4e17d0ad9c7eb54254e3379b0aa58fc104245c7cfe6174a4f8db417839715e008790a63c0dfe80ce1⟩)
  (.leaf ⟨4943268745723585, 4949092441542515, 31, 0x43321c0eb0be3d3f0f8064f6186e1501215de833d5e449034b87ca260065831b3808655aff803e3ad3306046044f07808c0626e002e1dd512c3449cec02099f4da0e82368863c2356acbd4a43b5b6490425d9a8b8702f2464741089b2b1884912803de0295663bc6023ca4d4522b8812b3b83dac169830a7d2ff0606f21ccda70175f48564286d6a7081a7839427c2a3da0f82⟩))
  (.fork 4949348888823585 4960141813854585
  (.leaf ⟨4949348888823585, 4954600886867665, 31, 0x6d52ddda300738d505c17d3a46d608dab69a08386c386740353ba89e44570fca2c0ed7ba091020e8344580100ab8c8864e075013059f21033440d4610540b0b2354ec243329f8e12bdf5a62107e48e0db0b517da93804d2e09b405b8b82750683eb486505a33c5f48218711a00020f4401341e90df927169ffb71c0126e1fb251634fd67787e36a21282a52e71174b1e1fe336⟩)
  (.leaf ⟨4954656164349765, 4960141813854585, 31, 0x477b27d270b4e80ca88238680d0f08a4026530076a3db62288a8559b5528122130145ed153c0034dbf2f200277fe37c45612b46807743955dc0d46fdd8804a3089f10ccc1bedf00601bc203c34f261b3a0b24129a40e353562e30e6fabfac426b1d55630d5026b014ae4dd879e099b1ff85c0b21e4f7b01604863206d63621fb0d4c579b0c137ed86e7018585d21c0b6c0d7da⟩))))
  (.fork 4960164871750235 4999794193045415
  (.fork 4960164871750235 4982644915632515
  (.fork 4960164871750235 4972281287867665
  (.leaf ⟨4960164871750235, 4965404069457485, 31, 0x199beb9b502bfc7d1f4027bf93960421ad08fc9041e964b081abfffbc0570a1221128640b4b846824ca74412f167ba81d8cd12cb0871b131d027d2c063c00bd463f1c944137b681715e6840c12b74ccc706e119acc02df5b04e80a7998f8b04d10644490a21df2e6cfe8847d1f0a35572d649cae59c8304ddb2c74427fc61606034464eb88248c299561df0a029841d6a95970⟩)
  (.leaf ⟨4965443433333515, 4972281287867665, 31, 0xb28d84d180efa76d3782565bea6903d3cdfa5443989e6d92b1380d4bc9243e60b903fd0851d1336411e430997631a641b79ebfd217bcf8f90c0880a13ac0233c7a0b42c45adb7d1252c5823c11b91d77018ddbea1842675f29981e57e6081c18cad167a13562169480a463ff681e1f2adacc1596897b430c4ac7444286a271cf38d0e03b9ca34496c200d384834fc28892e737⟩))
  (.fork 4972308558457485 4982644915632515
  (.leaf ⟨4972308558457485, 4977608011176415, 31, 0xa97164dd21a77c75ac0c729cbac08c0751630251af59e4071dc705941740d66d30d1a661f600ffd7471611612cbce80e18d659e0ce47339282665c4e471e9426b0a80873e1b6f1ca2a87f584989bf80103b44fe2201f12c833d0abcfb01a9540bc796d05ee7681f01697a3bee00a27d54c06795a63e5059784d57c89834bf8e0e8c311484cd9403c5f08f12896045b222c1e9⟩)
  (.leaf ⟨4977779319823585, 4982644915632515, 31, 0x26b4311a011ca27848047887b564047f13b374095bb83ad0ce99ed11c217ab66bb16dfd25e6c8cdc4f56516b1d38b8815ee07f2209099b38043038b9e2d0fb6b3746c4096423161852fd7f4016a4f768a070eb048242508ddd3b0946c25c6d379b4c6ac0719ff6ebc06fee5d420e0eccf99019c802f5505ec2253cc43558ddea032e162e604d8185e84153981236c2c58c03e7⟩)))
  (.fork 4982652989260235 4999794193045415
  (.fork 4982652989260235 4992157985343515
  (.leaf ⟨4982652989260235, 4986852403323335, 31, 0x21e86784c0ddc01f8b4a9dcdb8e209a5967a88422a268170b23afcaac4ec6bbf07083c15abd420ae5dc6508744fa5a466ec5f2140889a2d8640260d2ca30c85b6628c5fdd6c8b20a51f1637015f1244800410a89cd8418f15f880b2cdc53e832c514e11185c0b89e00dabd2fdb054ea760ac47ead1e2d0832b43aa41ace2427009cf82deac5e27c1fde03052be7582a6c0d570⟩)
  (.leaf ⟨4987312313323335, 4992157985343515, 31, 0xd2b0abbeb04256f1e4c2fd947ea901b9cbfcb85fb04a9791f4e57ac5004993e49b2448f0463c0989fd6351a1bb391f888d2b486f126193784c1d1bbb48a005d3d44f85eb19dbba042cf2e97c3c0ede4200aed3b84680176f959d18d6d73c0c106697b7a067f78a6d00c99a8e2d0882ab6e942744348ff18de5ae59821d8ae48f07c4dd473051df1c33c0a02a281fc42ff7da6b⟩))
  (.fork 4992188933301235 4999794193045415
  (.leaf ⟨4992188933301235, 4996667576666665, 31, 0x2d373f03c02d0db11ac1fcfa216304769c9b202c63cd3bd06ee3cc15838b88da310f337dc5b8454cb4a2d1b139d40ec4452816f813c5ddcfd803f0e690816f0bf43d00c5b42191145eff5808258a1ad6a0581cb9808218711a000e41edb6c019df0453711d5452cb86f2f56dfd09151df7b8218711a0004b5d5a35c258826ae31c23dfd56052ec5db1c0b22226f1485517dbd7⟩)
  (.leaf ⟨4996722706954585, 4999794193045415, 31, 0x1c4bf06150cd2cb8bc44f5f404bc253f668c643b374156701369110e02427279c8037167df441e2c474f3025e77dbe418aec0190021878804c0257256870f5040cda81ffef8d061b813d38b81aa9d68d01141289570218711a0001c406b5301557e4d790143a4223401b364e6d1882a55aa40aa66291e0aa29cf58c0cd5285030250c28a9c243a545bd0e41edb6c00cfd6f548⟩)))))))))))

end Loop5.A016069

namespace Loop5.A016069

private theorem endResidue_ge (base n first packed : Nat) :
    first ≤ endResidue base n first packed := by
  induction n generalizing first packed with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (Nat.le_add_right ..) (ih _ _)

private theorem decodeResidues_bounds {base n first packed r : Nat}
    (mem : r ∈ decodeResidues base n first packed) :
    first ≤ r ∧ r ≤ endResidue base n first packed := by
  induction n generalizing first packed with
  | zero =>
    have hr : r = first := by simpa [decodeResidues] using mem
    subst r
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    simp only [decodeResidues, List.mem_cons] at mem
    rcases mem with rfl | h
    · exact ⟨Nat.le_refl _, endResidue_ge ..⟩
    · obtain ⟨hlo, hhi⟩ := ih h
      exact ⟨Nat.le_trans (Nat.le_add_right ..) hlo, hhi⟩

theorem PackedIndex.valid_bounds {index : PackedIndex} {base r : Nat}
    (valid : index.boundsChecked base = true) (mem : r ∈ index.values base) :
    index.low ≤ r ∧ r ≤ index.high := by
  induction index with
  | leaf c =>
    simp only [PackedIndex.boundsChecked, beq_iff_eq] at valid
    have ⟨hl, hr⟩ := decodeResidues_bounds mem
    exact ⟨hl, by simpa only [PackedIndex.high, valid]⟩
  | fork lo hi left right il ir =>
    simp only [PackedIndex.boundsChecked, Bool.and_eq_true, beq_iff_eq] at valid
    rcases valid with ⟨⟨⟨a, b⟩, hl⟩, hr⟩
    simp only [PackedIndex.values, List.mem_append] at mem
    rcases mem with h | h
    · have ⟨a₁, b₁⟩ := il hl h
      exact ⟨by simpa only [PackedIndex.low, a] using Nat.le_trans (Nat.min_le_left _ _) a₁,
        by simpa only [PackedIndex.high, b] using Nat.le_trans b₁ (Nat.le_max_left _ _)⟩
    · have ⟨a₁, b₁⟩ := ir hr h
      exact ⟨by simpa only [PackedIndex.low, a] using Nat.le_trans (Nat.min_le_right _ _) a₁,
        by simpa only [PackedIndex.high, b] using Nat.le_trans b₁ (Nat.le_max_right _ _)⟩

theorem PackedIndex.rejects {index : PackedIndex} {base lo hi r : Nat} {reject : Nat → Bool}
    (valid : index.boundsChecked base = true) (mem : r ∈ index.values base)
    (lower : lo ≤ r) (upper : r ≤ hi)
    (checked : index.check base lo hi reject = true) :
    reject r = true := by
  induction index with
  | leaf c =>
    have ⟨a, b⟩ := PackedIndex.valid_bounds valid mem
    have ca : ¬ hi < c.first := by change c.first ≤ r at a; omega
    have cb : ¬ c.last < lo := by change r ≤ c.last at b; omega
    have all : (c.values base).all (fun s => s < lo || hi < s || reject s) = true := by
      simpa [PackedIndex.check, ca, cb] using checked
    have tested := List.all_eq_true.mp all r mem
    simpa [Nat.not_lt.mpr lower, Nat.not_lt.mpr upper] using tested
  | fork first last left right il ir =>
    have ⟨a, b⟩ := PackedIndex.valid_bounds valid mem
    have ca : ¬ hi < first := by change first ≤ r at a; omega
    have cb : ¬ last < lo := by change r ≤ last at b; omega
    have both : left.check base lo hi reject = true ∧ right.check base lo hi reject = true := by
      simpa [PackedIndex.check, ca, cb] using checked
    simp only [PackedIndex.boundsChecked, Bool.and_eq_true, beq_iff_eq] at valid
    rcases valid with ⟨⟨⟨_, _⟩, hl⟩, hr⟩
    simp only [PackedIndex.values, List.mem_append] at mem
    rcases mem with h | h
    · exact il hl h both.1
    · exact ir hr h both.2

end Loop5.A016069

namespace Loop5.A016069

def checkDecoded (base lo hi : Nat) (reject : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, first, _ => first < lo || hi < first || reject first
  | n+1, first, packed =>
      if hi < first then true else
      (first < lo || reject first) &&
        checkDecoded base lo hi reject n (first + 10*(packed % base)) (packed / base)

private theorem decodedAllAbove (base lo hi n first packed : Nat) (reject : Nat → Bool)
    (above : hi < first) :
    (decodeResidues base n first packed).all (fun r => r < lo || hi < r || reject r) = true := by
  induction n generalizing first packed with
  | zero => simp [decodeResidues, above]
  | succ n ih =>
    have next : hi < first + 10*(packed % base) := by omega
    simp [decodeResidues, above, ih _ _ next]

theorem checkDecoded_eq (base lo hi n first packed : Nat) (reject : Nat → Bool) :
    checkDecoded base lo hi reject n first packed =
      (decodeResidues base n first packed).all (fun r => r < lo || hi < r || reject r) := by
  induction n generalizing first packed with
  | zero => simp [checkDecoded, decodeResidues]
  | succ n ih =>
    by_cases h : hi < first
    · simp only [checkDecoded, if_pos h, decodedAllAbove _ _ _ _ _ _ _ h]
    · simp [checkDecoded, decodeResidues, h, ih]

def PackedIndex.checkEarly (base lo hi : Nat) (reject : Nat → Bool) : PackedIndex → Bool
  | .leaf c => c.last < lo || hi < c.first || checkDecoded base lo hi reject c.gaps c.first c.packed
  | .fork first last left right =>
      last < lo || hi < first ||
        (left.checkEarly base lo hi reject && right.checkEarly base lo hi reject)

theorem PackedIndex.checkEarly_eq (index : PackedIndex) (base lo hi : Nat) (reject : Nat → Bool) :
    index.checkEarly base lo hi reject = index.check base lo hi reject := by
  induction index with
  | leaf c => simp only [checkEarly, check, checkDecoded_eq, ResidueChunk.values]
  | fork first last left right il ir => simp only [checkEarly, check, il, ir]

end Loop5.A016069

namespace Loop5.A016069

def triple25 (n : Nat) : Bool := (132678366621198671047093128107543042579763089566115319212680500112110566724438760382310701685366189834936169476114243632691947173822524665089779734439442316458878566400 : Nat).testBit (n % 1000)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem table25 : ∀ n : Fin 1000, triple25 n.val = lowDigits25 3 n.val := by
  decide +kernel

def fastSuffix25 (count : Nat) : Nat → Bool :=
  fun x => match count with
  | 0 => lowDigits25 2 x
  | n + 1 => triple25 x && fastSuffix25 n (x / 1000)

def fastLeafAudit (base : Nat) : PackedIndex → Bool
  | .leaf c => (c.values base).all fun r => 2*r < 10^16 && r % 10 == 5 && fastSuffix25 5 (r^2)
  | .fork _ _ left right => fastLeafAudit base left && fastLeafAudit base right


end Loop5.A016069

namespace Loop5.A016069

def shards : Nat → PackedIndex → List PackedIndex
  | 0, tree => [tree]
  | n+1, .fork _ _ left right => shards n left ++ shards n right
  | _, tree => [tree]

theorem shard_audit (base depth : Nat) (tree : PackedIndex) :
    (shards depth tree).all (fastLeafAudit base) = fastLeafAudit base tree := by
  induction depth generalizing tree with
  | zero => simp [shards]
  | succ n ih => cases tree <;> simp [shards, List.all_append, ih, fastLeafAudit]

def packedShard17 (number : Nat) : PackedIndex := (shards 5 index17).getD number index17

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
theorem firstShard17 : fastLeafAudit (2^index17Bits) (packedShard17 0) = true := by decide +kernel


end Loop5.A016069

namespace Loop5.A016069

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard1 : fastLeafAudit (2^index17Bits) (packedShard17 1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard2 : fastLeafAudit (2^index17Bits) (packedShard17 2) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard3 : fastLeafAudit (2^index17Bits) (packedShard17 3) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard4 : fastLeafAudit (2^index17Bits) (packedShard17 4) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard5 : fastLeafAudit (2^index17Bits) (packedShard17 5) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard6 : fastLeafAudit (2^index17Bits) (packedShard17 6) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard7 : fastLeafAudit (2^index17Bits) (packedShard17 7) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard8 : fastLeafAudit (2^index17Bits) (packedShard17 8) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard9 : fastLeafAudit (2^index17Bits) (packedShard17 9) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard10 : fastLeafAudit (2^index17Bits) (packedShard17 10) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard11 : fastLeafAudit (2^index17Bits) (packedShard17 11) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard12 : fastLeafAudit (2^index17Bits) (packedShard17 12) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard13 : fastLeafAudit (2^index17Bits) (packedShard17 13) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard14 : fastLeafAudit (2^index17Bits) (packedShard17 14) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard15 : fastLeafAudit (2^index17Bits) (packedShard17 15) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard16 : fastLeafAudit (2^index17Bits) (packedShard17 16) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard17 : fastLeafAudit (2^index17Bits) (packedShard17 17) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard18 : fastLeafAudit (2^index17Bits) (packedShard17 18) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard19 : fastLeafAudit (2^index17Bits) (packedShard17 19) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard20 : fastLeafAudit (2^index17Bits) (packedShard17 20) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard21 : fastLeafAudit (2^index17Bits) (packedShard17 21) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard22 : fastLeafAudit (2^index17Bits) (packedShard17 22) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard23 : fastLeafAudit (2^index17Bits) (packedShard17 23) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard24 : fastLeafAudit (2^index17Bits) (packedShard17 24) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard25 : fastLeafAudit (2^index17Bits) (packedShard17 25) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard26 : fastLeafAudit (2^index17Bits) (packedShard17 26) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard27 : fastLeafAudit (2^index17Bits) (packedShard17 27) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard28 : fastLeafAudit (2^index17Bits) (packedShard17 28) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard29 : fastLeafAudit (2^index17Bits) (packedShard17 29) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard30 : fastLeafAudit (2^index17Bits) (packedShard17 30) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem auditShard31 : fastLeafAudit (2^index17Bits) (packedShard17 31) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private theorem verifiedAt (i : ℕ) (hi : i<32) :
    fastLeafAudit (2^index17Bits) (packedShard17 i) = true := by
  interval_cases i
  · exact firstShard17
  · exact auditShard1
  · exact auditShard2
  · exact auditShard3
  · exact auditShard4
  · exact auditShard5
  · exact auditShard6
  · exact auditShard7
  · exact auditShard8
  · exact auditShard9
  · exact auditShard10
  · exact auditShard11
  · exact auditShard12
  · exact auditShard13
  · exact auditShard14
  · exact auditShard15
  · exact auditShard16
  · exact auditShard17
  · exact auditShard18
  · exact auditShard19
  · exact auditShard20
  · exact auditShard21
  · exact auditShard22
  · exact auditShard23
  · exact auditShard24
  · exact auditShard25
  · exact auditShard26
  · exact auditShard27
  · exact auditShard28
  · exact auditShard29
  · exact auditShard30
  · exact auditShard31

set_option maxRecDepth 30000 in
theorem verifiedWholeIndexAudit17 : fastLeafAudit (2^index17Bits) index17 = true := by
  rw [← shard_audit _ 5 index17]
  apply List.all_eq_true.mpr
  intro shard member
  obtain ⟨i, hi, hshard⟩ := List.mem_iff_getElem.mp member
  have len : (shards 5 index17).length = 32 := by decide +kernel
  have hi32 : i<32 := by rwa [len] at hi
  have eq : packedShard17 i = shard := by
    unfold packedShard17
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hshard]
  rw [← eq]
  exact verifiedAt i hi32

end Loop5.A016069

namespace Loop5.A016069

private def strictGaps (base : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, data => 0 < data % base && strictGaps base n (data / base)

private theorem decode_lower {base n low data value : Nat}
    (h : value ∈ decodeResidues base n low data) : low ≤ value := by
  induction n generalizing low data with
  | zero =>
    have : value = low := by simpa [decodeResidues] using h
    omega
  | succ n ih =>
    simp only [decodeResidues, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right ..) (ih h)

private theorem decode_increasing {base n low data : Nat}
    (gaps : strictGaps base n data = true) :
    (decodeResidues base n low data).Pairwise (· < ·) := by
  induction n generalizing low data with
  | zero => simp [decodeResidues]
  | succ n ih =>
    simp only [strictGaps, Bool.and_eq_true, decide_eq_true_eq] at gaps
    rw [decodeResidues, List.pairwise_cons]
    refine ⟨?_, ih gaps.2⟩
    intro value hi
    have hv := decode_lower hi
    omega

def PackedIndex.strictChecked (base : Nat) : PackedIndex → Bool
  | .leaf c => strictGaps base c.gaps c.packed
  | .fork _ _ left right =>
      left.high < right.low && left.strictChecked base && right.strictChecked base

theorem PackedIndex.increasing {i : PackedIndex} {base : Nat}
    (ordered : i.strictChecked base = true) (bounded : i.boundsChecked base = true) :
    (i.values base).Pairwise (· < ·) := by
  induction i with
  | leaf c => exact decode_increasing ordered
  | fork lo hi left right il ir =>
    simp only [PackedIndex.strictChecked, Bool.and_eq_true, decide_eq_true_eq] at ordered
    simp only [PackedIndex.boundsChecked, Bool.and_eq_true, beq_iff_eq] at bounded
    obtain ⟨⟨sep, hl⟩, hr⟩ := ordered
    have bl := bounded.1.2
    have br := bounded.2
    rw [PackedIndex.values, List.pairwise_append]
    refine ⟨il hl bl, ir hr br, ?_⟩
    intro x hx y hy
    exact Nat.lt_of_le_of_lt (PackedIndex.valid_bounds bl hx).2
      (Nat.lt_of_lt_of_le sep (PackedIndex.valid_bounds br hy).1)

def PackedIndex.countValues : PackedIndex → Nat
  | .leaf c => c.gaps + 1
  | .fork _ _ left right => left.countValues + right.countValues

private theorem decode_length (base n start data : Nat) :
    (decodeResidues base n start data).length = n+1 := by
  induction n generalizing start data with
  | zero => rfl
  | succ n ih => simp only [decodeResidues, List.length_cons, ih]

theorem PackedIndex.lengthValues (i : PackedIndex) (base : Nat) :
    (i.values base).length = i.countValues := by
  induction i with
  | leaf c => exact decode_length _ _ _ _
  | fork lo hi left right il ir => simp only [PackedIndex.values, List.length_append,
      PackedIndex.countValues, il, ir]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem verifiedStrict : index17.strictChecked (2 ^ index17Bits) = true := by decide +kernel

theorem verifiedStoredCount : index17.countValues = 32768 := by decide +kernel


end Loop5.A016069

namespace Loop5.A016069

private theorem shortSuffix : benchCanonical25 1 = [15, 35, 65, 85] := by decide +kernel

private theorem valid_low_pair (n r : Nat) (hr : r ∈ benchCanonical25 (n+1)) :
    r % 100 = 15 ∨ r % 100 = 35 ∨ r % 100 = 65 ∨ r % 100 = 85 := by
  induction n generalizing r with
  | zero =>
    rw [shortSuffix] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel
  | succ n ih =>
    let p := 10 ^ (n + 1 + 1)
    have hp : p % 100 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact Nat.pow_dvd_pow 10 (by omega : 2 ≤ n + 1 + 1)
    rw [benchCanonical25] at hr
    simp only [benchLift25, List.mem_flatMap, List.mem_filterMap] at hr
    obtain ⟨u, hu, j, _, value⟩ := hr
    have hrj : r = u + j * p := by
      dsimp [p]
      split at value
      · exact (Option.some.inj value).symm
      · contradiction
    have hmod : r % 100 = u % 100 := by
      rw [hrj, Nat.add_mod, Nat.mul_mod j p, hp, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
    rw [hmod]
    exact ih u hu

private theorem twoSolutions : ∀ c a : Fin 10, a.val = 3 ∨ a.val = 7 →
    (List.range 10).countP (fun j => permitted25 ((c.val+a.val*j) % 10)) = 2 := by
  decide +kernel

private theorem lift_length (p : Nat) (noquad : p / 10 % 10 = 0) :
    ∀ xs : List Nat, (∀ r ∈ xs, r / 5 % 10 = 3 ∨ r / 5 % 10 = 7) →
      (benchLift25 xs p).length = 2 * xs.length := by
  intro xs
  induction xs with
  | nil => simp [benchLift25]
  | cons r rs ih =>
    intro valid
    have h := twoSolutions ⟨r^2 / (10*p) % 10, by omega⟩ ⟨r / 5 % 10, by omega⟩
      (valid r (by simp))
    have hblock :
        ((List.range 10).filterMap (fun j =>
          if permitted25 ((r^2/(10*p)%10 + (r/5%10)*j + (p/10%10)*j^2)%10)
            then some (r+j*p) else none)).length = 2 := by
      rw [List.length_filterMap_eq_countP]
      have hp (j : Nat) : (if permitted25 ((r^2/(10*p)%10 + (r/5%10)*j + (p/10%10)*j^2)%10)
            then (some (r+j*p) : Option Nat) else none).isSome =
            permitted25 ((r^2/(10*p)%10+(r/5%10)*j)%10) := by
        simp only [noquad, Nat.zero_mul, Nat.add_zero]
        cases permitted25 ((r^2/(10*p)%10+(r/5%10)*j)%10) <;> rfl
      simp only [hp]
      exact h
    have tail := ih (fun s hs => valid s (by simp [hs]))
    change ((List.range 10).filterMap (fun j =>
          if permitted25 ((r^2/(10*p)%10 + (r/5%10)*j + (p/10%10)*j^2)%10)
            then some (r+j*p) else none) ++ benchLift25 rs p).length = 2 * (rs.length + 1)
    rw [List.length_append, hblock, tail]
    omega

/-- Each canonical residue of depth at least one admits two lifts. Computing
the size of the deep index therefore requires only the four base residues. -/
theorem benchCanonical_length (n : Nat) :
    (benchCanonical25 (n+1)).length = 4 * 2^n := by
  induction n with
  | zero =>
    change (benchCanonical25 1).length = 4
    rw [shortSuffix]
    rfl
  | succ n ih =>
    let p := 10 ^ (n + 1 + 1)
    have hp : p % 100 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact Nat.pow_dvd_pow 10 (by omega : 2 ≤ n + 1 + 1)
    have hquad : p / 10 % 10 = 0 := by
      have he := Nat.mod_mul_right_div_self p 10 10
      change p % 100 / 10 = p / 10 % 10 at he
      rw [hp] at he
      exact he.symm
    have hlinear (r : Nat) (hr : r ∈ benchCanonical25 (n+1)) :
        r / 5 % 10 = 3 ∨ r / 5 % 10 = 7 := by
      rcases valid_low_pair n r hr with h | h | h | h <;> omega
    change (benchLift25 (benchCanonical25 (n+1)) p).length = 4 * 2^(n+1)
    rw [lift_length p hquad _ hlinear, ih, Nat.pow_succ]
    omega


end Loop5.A016069

namespace Loop5.A016069

private theorem readDigit_mod (x i n : Nat) (hi : i < n) :
    (x % 10^n) / 10^i % 10 = x / 10^i % 10 := by
  have hdiv : (10 : Nat)^(i+1) ∣ 10^n := Nat.pow_dvd_pow 10 (by omega)
  have h := Nat.mod_mod_of_dvd x hdiv
  rw [Nat.pow_succ] at h
  have h' := congrArg (· / 10^i) h
  simpa only [Nat.mod_mul_right_div_self] using h'

theorem triple25_correct (x : Nat) : triple25 x = lowDigits25 3 x := by
  calc
    triple25 x = triple25 (x%1000) := by simp [triple25]
    _ = lowDigits25 3 (x%1000) := table25 ⟨x%1000, by omega⟩
    _ = lowDigits25 3 x := by
      apply Bool.eq_iff_iff.mpr
      change (lowDigits25 3 (x%1000) = true ↔ lowDigits25 3 x = true)
      rw [lowDigits25_correct, lowDigits25_correct]
      constructor <;> intro valid i hi
      · have digit : (x%1000)/10^i%10 = x/10^i%10 := readDigit_mod x i 3 hi
        rw [← digit]
        exact valid i hi
      · have digit : (x%1000)/10^i%10 = x/10^i%10 := readDigit_mod x i 3 hi
        rw [digit]
        exact valid i hi

private theorem lowDigits25_addThree (n x : Nat) :
    lowDigits25 (n+3) x = (lowDigits25 3 x && lowDigits25 n (x/1000)) := by
  simp only [lowDigits25, Bool.and_assoc, Bool.and_true, Nat.div_div_eq_div_mul]

theorem fastSuffix25_correct (n x : Nat) : fastSuffix25 n x = lowDigits25 (3*n+2) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (triple25 x && fastSuffix25 n (x/1000)) = lowDigits25 (3*(n+1)+2) x
    rw [triple25_correct, ih, show 3*(n+1)+2=(3*n+2)+3 by omega]
    exact (lowDigits25_addThree (3*n+2) x).symm

theorem fastLeafAudit_sound {base r : Nat} {index : PackedIndex}
    (ok : fastLeafAudit base index = true) (member : r ∈ index.values base) :
    2*r < 10^16 ∧ r%10=5 ∧ lowDigits25 17 (r^2) = true := by
  induction index with
  | leaf c =>
    have hall := List.all_eq_true.mp ok r member
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fastSuffix25_correct] at hall
    exact ⟨hall.1.1, hall.1.2, hall.2⟩
  | fork lo hi left right il ir =>
    have both : fastLeafAudit base left = true ∧ fastLeafAudit base right = true := by
      simpa only [fastLeafAudit, Bool.and_eq_true] using ok
    rcases List.mem_append.mp member with h | h
    · exact il both.1 h
    · exact ir both.2 h

private theorem mirrorSquare {p r : Nat} (ht : 2*r ≤ p) (hp : p%10=0) (units : r%10=5) :
    (p-r)%10=5 ∧ (p-r)^2 % (10*p) = r^2 % (10*p) := by
  have hr : r ≤ p := by omega
  have hs : p - r + r = p := Nat.sub_add_cancel hr
  have hsum : ((p-r)%10 + 5)%10 = 0 := by rw [← units, ← Nat.add_mod, hs, hp]
  have hrem : (p-r)%10 < 10 := Nat.mod_lt _ (by decide)
  have remainder : (p-r)%10=5 := by omega
  have hdifference : p - r - r = p - 2*r := by omega
  have term : (p-r)^2 = r^2 + p*(p-2*r) := by
    have h := Nat.pow_two_sub_pow_two (p-r) r
    rw [hs, hdifference] at h
    have hle : r^2 ≤ (p-r)^2 := Nat.pow_le_pow_left (by omega) 2
    exact (Nat.sub_eq_iff_eq_add hle).mp h |>.trans (Nat.add_comm _ _)
  have hdouble : (2*r)%10 = 0 := by rw [Nat.mul_mod, units]
  have hd : 10 ∣ p-2*r := Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq (hp.trans hdouble.symm))
  have hmod : (10*p) ∣ p*(p-2*r) := by
    rw [Nat.mul_comm 10 p]
    exact Nat.mul_dvd_mul_left p hd
  refine ⟨remainder, ?_⟩
  rw [term, Nat.add_mod, Nat.mod_eq_zero_of_dvd hmod, Nat.add_zero, Nat.mod_mod]

/-- Reflection in the residue period preserves the entire allowable square suffix. -/
theorem mirrorDigits17 {r : Nat} (small : 2*r < 10^16) (units : r%10=5)
    (allowed : lowDigits25 17 (r^2) = true) :
    (10^16-r)%10=5 ∧ lowDigits25 17 ((10^16-r)^2) = true := by
  have periodDivides : (10 : Nat) ∣ 10^16 := by
    simpa only [Nat.pow_one] using (Nat.pow_dvd_pow 10 (by decide : 1 ≤ 16))
  have both := mirrorSquare (Nat.le_of_lt small) (Nat.mod_eq_zero_of_dvd periodDivides) units
  have scale : (10 : Nat)^17 = 10 * 10^16 := by
    rw [Nat.pow_succ 10 16, Nat.mul_comm]
  have square : (10^16-r)^2 % 10^17 = r^2 % 10^17 := by rw [scale]; exact both.2
  refine ⟨both.1, (lowDigits25_correct _ _).mpr ?_⟩
  intro i hi
  have digitEq : (10^16-r)^2 / 10^i % 10 = r^2 / 10^i % 10 :=
    (readDigit_mod ((10^16-r)^2) i 17 hi).symm.trans
      ((congrArg (fun x : Nat => x / 10^i % 10) square).trans (readDigit_mod (r^2) i 17 hi))
  rw [digitEq]
  exact (lowDigits25_correct _ _).mp allowed i hi


end Loop5.A016069

namespace Loop5.A016069

abbrev storedResidues17 : List ℕ := index17.values (2^index17Bits)
abbrev mirroredResidues17 : List ℕ := storedResidues17.reverse.map (fun r => 10^16-r)
abbrev expandedResidues17 : List ℕ := storedResidues17 ++ mirroredResidues17

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem packedBounds17 : index17.boundsChecked (2^index17Bits) = true := by
  decide +kernel

private theorem stored_small {r : ℕ} (member : r ∈ storedResidues17) : 2*r < 10^16 := by
  have h := (PackedIndex.valid_bounds packedBounds17 member).2
  have top : 2*index17.high < 10^16 := by decide +kernel
  omega

private theorem expanded_distinct : expandedResidues17.Nodup := by
  have ordered := PackedIndex.increasing verifiedStrict packedBounds17
  have nd : storedResidues17.Nodup := ordered.imp (fun h => Nat.ne_of_lt h)
  have ndm : mirroredResidues17.Nodup := by
    apply (List.nodup_map_iff_inj_on (f := fun r => 10^16-r) (List.nodup_reverse.mpr nd)).2
    intro x hx y hy hEq
    have h1 := stored_small (List.mem_reverse.mp hx)
    have h2 := stored_small (List.mem_reverse.mp hy)
    omega
  apply List.nodup_append.mpr
  refine ⟨nd, ndm, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, huEq⟩ := List.mem_map.mp hy
  have h1 := stored_small hx
  have h2 := stored_small (List.mem_reverse.mp hu)
  omega

private theorem expanded_len : expandedResidues17.length = 65536 := by
  simp only [List.length_append, List.length_map, List.length_reverse, PackedIndex.lengthValues,
    verifiedStoredCount]

private theorem valid_from_digits {r : ℕ} (bound : r < 10^16)
    (units : r%10 = 5) (suffix : lowDigits25 17 (r^2) = true) :
    r ∈ benchCanonical25 15 := by
  rw [benchCanonical25_eq]
  have h := canonical25_covers 15 r units ((lowDigits25_correct _ _).mp suffix)
  rwa [Nat.mod_eq_of_lt bound] at h

private theorem every_expanded_valid (audit : fastLeafAudit (2^index17Bits) index17 = true)
    {r : ℕ} (member : r ∈ expandedResidues17) : r ∈ benchCanonical25 15 := by
  rcases List.mem_append.mp member with h | h
  · obtain ⟨small, units, suffix⟩ := fastLeafAudit_sound audit h
    exact valid_from_digits (by omega) units suffix
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨small, units, suffix⟩ := fastLeafAudit_sound audit (List.mem_reverse.mp hu)
    have both := mirrorDigits17 small units suffix
    exact valid_from_digits (by omega) both.1 both.2

/-- Verify completeness from valid distinct values and the independently computed
canonical cardinal, without re-generating the deep residue index in the kernel. -/
theorem coverage_from_card (audit : fastLeafAudit (2^index17Bits) index17 = true) {r : ℕ}
    (h : r ∈ benchCanonical25 15) : r ∈ expandedResidues17 := by
  let a := expandedResidues17.toFinset
  let b := (benchCanonical25 15).toFinset
  have hsub : a ⊆ b := by
    intro x hx
    exact List.mem_toFinset.mpr (every_expanded_valid audit (List.mem_toFinset.mp hx))
  have ha : a.card = 65536 := (List.toFinset_card_of_nodup expanded_distinct).trans expanded_len
  have hb : b.card ≤ 65536 := by
    calc
      _ ≤ (benchCanonical25 15).length := List.toFinset_card_le (benchCanonical25 15)
      _ = 65536 := benchCanonical_length 14
  have equal : a = b := Finset.eq_of_subset_of_card_le hsub (hb.trans ha.ge)
  exact List.mem_toFinset.mp (show r ∈ a by rw [equal]; exact List.mem_toFinset.mpr h)


end Loop5.A016069

namespace Loop5.A016069

theorem verifiedCoverage17 : ∀ r ∈ benchCanonical25 15, r ∈ expandedResidues17 := by
  intro r membership
  exact coverage_from_card verifiedWholeIndexAudit17 membership

end Loop5.A016069

namespace Loop5.A016069

def checkAnchoredRange (index : PackedIndex) (base period low high : Nat)
    (reject : Nat → Bool) : Bool :=
  if high < low then true else
  let start := low / period
  let count := high / period + 1 - start
  (List.range count).all fun j =>
    let offset := (start + j) * period
    let lo := low - offset
    let hi := min (period - 1) (high - offset)
    index.checkEarly base lo hi (fun r => reject (offset + r)) &&
      index.checkEarly base (period - hi) (period - lo) (fun r => reject (offset + (period - r)))

/-- The coarse prefix supplies bounds used by all queries inside its interval. -/
def checkAnchor (index : PackedIndex) (bits length width suffix tail anchor : Nat) : Bool :=
  let scale := 10 ^ (length - width)
  let coarse := 10 ^ (length - (width - tail))
  let first := Nat.sqrt (anchor * coarse)
  let last := Nat.sqrt ((anchor + 1) * coarse - 1)
  let firstSquare := first^2
  let period := 10 ^ (suffix - 1)
  let suffixScale := 10 ^ suffix
  let middle := length - width - suffix
  let base := 2 ^ bits
  let reject := fun root => !lowDigits25 middle (root ^ 2 / suffixScale)
  checkHeads (fun head =>
    let lo := first + (head * scale - firstSquare) / (2 * last)
    let hi := first + ((head + 1) * scale - 1 - firstSquare) / (2 * first)
    checkAnchoredRange index base period lo hi reject) tail anchor

end Loop5.A016069

namespace Loop5.A016069

theorem root_between_anchor_estimates {first last k left right : Nat}
    (positive : 0 < first) (first_le : first ≤ k) (last_ge : k ≤ last)
    (left_le : left ≤ k^2) (right_ge : k^2 ≤ right) :
    first + (left - first^2) / (2*last) ≤ k ∧
    k ≤ first + (right - first^2) / (2*first) := by
  have square_diff := Nat.pow_two_sub_pow_two k first
  have left_diff : left - first^2 ≤ (2*last)*(k-first) := by
    calc
      _ ≤ k^2-first^2 := Nat.sub_le_sub_right left_le _
      _ = (k+first)*(k-first) := square_diff
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have right_diff : (2*first)*(k-first) ≤ right-first^2 := by
    calc
      _ ≤ (k+first)*(k-first) := Nat.mul_le_mul_right _ (by omega)
      _ = k^2-first^2 := square_diff.symm
      _ ≤ _ := Nat.sub_le_sub_right right_ge _
  have hl : (left-first^2)/(2*last) ≤ k-first := by
    apply (Nat.div_le_iff_le_mul (by omega : 0 < 2*last)).mpr
    rw [Nat.mul_comm (k-first)]
    omega
  have hr : k-first ≤ (right-first^2)/(2*first) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*first)).mpr
    simpa only [Nat.mul_comm (k-first)] using right_diff
  constructor <;> omega


end Loop5.A016069

namespace Loop5.A016069

theorem checkAnchoredRange_rejects {index : PackedIndex} {base p low high k : Nat}
    {reject : Nat → Bool} (positive : 0 < p)
    (valid : index.boundsChecked base = true) (upperIndex : index.high ≤ p)
    (member : k%p ∈ index.values base ++ ((index.values base).reverse.map fun t => p-t))
    (hlo : low ≤ k) (hhi : k ≤ high)
    (checked : checkAnchoredRange index base p low high reject = true) : reject k = true := by
  let q := k / p
  let start := low / p
  let j := q - start
  let query := fun i =>
    let offset := (start + i) * p
    let a := low - offset
    let b := min (p - 1) (high - offset)
    index.checkEarly base a b (fun r => reject (offset + r)) &&
      index.checkEarly base (p - b) (p - a) (fun r => reject (offset + (p - r)))
  have lowerQ : start ≤ q := Nat.div_le_div_right hlo
  have upperQ : q ≤ high / p := Nat.div_le_div_right hhi
  have hj : start + j = q := by dsimp [j]; omega
  have hwidth : j < high / p + 1 - start := by omega
  have horder : ¬ high < low := by omega
  have all : (List.range (high / p + 1 - start)).all query = true := by
    simpa only [checkAnchoredRange, start, query, if_neg horder] using checked
  have selected := List.all_eq_true.mp all j (List.mem_range.mpr hwidth)
  let offset := q * p
  let a := low - offset
  let b := min (p - 1) (high - offset)
  have both : index.check base a b (fun r => reject (offset + r)) = true ∧
      index.check base (p - b) (p - a) (fun r => reject (offset + (p - r))) = true := by
    simpa only [query, hj, a, b, offset, Bool.and_eq_true, PackedIndex.checkEarly_eq] using selected
  have reconstruct : offset + k % p = k := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div' _ _
  have lr : a ≤ k % p := by change low - offset ≤ k % p; omega
  have hr : k % p ≤ b := by
    have hm := Nat.mod_lt k positive
    change k % p ≤ min (p - 1) (high - offset)
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  rcases List.mem_append.mp member with h | h
  · have test := PackedIndex.rejects valid h lr hr both.1
    rwa [reconstruct] at test
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    have ht := List.mem_reverse.mp ht
    have htp := Nat.le_trans (PackedIndex.valid_bounds valid ht).2 upperIndex
    have hpEq : p - t = k % p := he
    have lt : p - b ≤ t := by omega
    have rt : t ≤ p - a := by omega
    have test := PackedIndex.rejects valid ht lt rt both.2
    rwa [hpEq, reconstruct] at test

theorem checkAnchor_rejects {index : PackedIndex} {bits length width suffix tail anchor k word : Nat}
    (valid : index.boundsChecked (2^bits) = true)
    (upperIndex : index.high ≤ 10^(suffix-1))
    (member : k % 10^(suffix-1) ∈ index.values (2^bits) ++
      ((index.values (2^bits)).reverse.map fun t => 10^(suffix-1)-t))
    (anchorPositive : 0 < anchor)
    (coarseLo : anchor * 10^(length-(width-tail)) ≤ k^2)
    (coarseHi : k^2 < (anchor+1) * 10^(length-(width-tail)))
    (fineLo : (anchor*10^tail+word) * 10^(length-width) ≤ k^2)
    (fineHi : k^2 < (anchor*10^tail+word+1) * 10^(length-width))
    (wordBound : word < 10^tail)
    (allowed : ∀ i < tail, word / 10^i % 10 = 2 ∨ word / 10^i % 10 = 5)
    (checked : checkAnchor index bits length width suffix tail anchor = true) :
    lowDigits25 (length-width-suffix) (k^2 / 10^suffix) = false := by
  let scale := 10^(length-width)
  let coarse := 10^(length-(width-tail))
  let first := Nat.sqrt (anchor*coarse)
  let last := Nat.sqrt ((anchor+1)*coarse-1)
  let left := (anchor*10^tail+word)*scale
  let right := (anchor*10^tail+word+1)*scale-1
  have hc : 0 < coarse := Nat.pow_pos (by decide)
  have positive : 0 < first := Nat.le_sqrt'.mpr (Nat.mul_pos anchorPositive hc)
  have hl : first ≤ k := by
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt'.mpr
    exact Nat.lt_of_le_of_lt coarseLo (Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide))
  have cHi : k^2 < (anchor+1)*coarse := coarseHi
  have hr : k ≤ last := Nat.le_sqrt'.mpr (by change k^2 ≤ (anchor+1)*coarse-1; omega)
  have hleft : left ≤ k^2 := fineLo
  have fHi : k^2 < (anchor*10^tail+word+1)*scale := fineHi
  have hright : k^2 ≤ right := by change k^2 ≤ (anchor*10^tail+word+1)*scale-1; omega
  have inside := root_between_anchor_estimates positive hl hr hleft hright
  have tested := checkHeads_covers tail anchor word wordBound allowed
    (by simpa only [checkAnchor] using checked)
  have rejected := checkAnchoredRange_rejects (Nat.pow_pos (by decide)) valid upperIndex
    member inside.1 inside.2 tested
  simpa using rejected


end Loop5.A016069

namespace Loop5.A016069

theorem noAnchoredSquare {k length width tail : Nat}
    (long : 17 ≤ length) (width_le : width ≤ length) (tail_lt : tail < width)
    (lower : 10^(length-1) ≤ k^2) (upper : k^2 < 10^length)
    (units : k%10=5) (two : (Nat.digits 10 (k^2)).toFinset.card = 2)
    (checked : checkHeads (checkAnchor index17 index17Bits length width 17 tail) (width-tail) 0 = true) :
    False := by
  let scale := 10^(length-width)
  let coarse := 10^(length-(width-tail))
  let head := k^2/scale
  let anchor := head / 10^tail
  let word := head % 10^tail
  have powRel : length-width+tail = length-(width-tail) := by omega
  have anchorEq : anchor = k^2/coarse := by
    simp only [anchor, head, scale, coarse, Nat.div_div_eq_div_mul, ← Nat.pow_add, powRel]
  have cpos : 0 < coarse := Nat.pow_pos (by decide)
  have spos : 0 < scale := Nat.pow_pos (by decide)
  have ap : 0 < anchor := by
    rw [anchorEq]
    have cap : coarse ≤ 10^(length-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_pos (cap.trans lower) cpos
  have al : anchor < 10^(width-tail) := by
    rw [anchorEq]
    apply (Nat.div_lt_iff_lt_mul cpos).mpr
    simpa only [coarse, ← Nat.pow_add, show width-tail+(length-(width-tail))=length by omega] using upper
  have wordBound : word < 10^tail := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have decomposition : anchor*10^tail+word = head := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div' _ _
  have coarseLo : anchor*coarse ≤ k^2 :=
    (Nat.le_div_iff_mul_le cpos).mp (by rw [anchorEq])
  have coarseHi : k^2 < (anchor+1)*coarse :=
    (Nat.div_lt_iff_lt_mul cpos).mp (by rw [anchorEq]; exact Nat.lt_succ_self _)
  have fineLo : (anchor*10^tail+word)*scale ≤ k^2 :=
    (Nat.le_div_iff_mul_le spos).mp (by rw [decomposition])
  have fineHi : k^2 < (anchor*10^tail+word+1)*scale :=
    (Nat.div_lt_iff_lt_mul spos).mp (by rw [decomposition]; exact Nat.lt_succ_self _)
  have digits := indexed_square_digits_of_five (digitLength := length) units two lower
  have anchorDigits : ∀ i < width-tail, anchor/10^i%10=2 ∨ anchor/10^i%10=5 := by
    intro i hi
    rw [anchorEq]
    simpa only [coarse, Nat.div_div_eq_div_mul, ← Nat.pow_add] using
      digits (length-(width-tail)+i) (by omega)
  have wordDigits : ∀ i < tail, word/10^i%10=2 ∨ word/10^i%10=5 := by
    intro i hi
    have divisor : (10 : Nat)^(i+1) ∣ 10^tail := Nat.pow_dvd_pow 10 (by omega)
    have eq := congrArg (fun n : Nat => n/10^i) (Nat.mod_mod_of_dvd head divisor)
    rw [Nat.pow_succ 10 i] at eq
    have digitEq : word/10^i%10 = head/10^i%10 := by
      simpa only [word, Nat.mod_mul_right_div_self] using eq
    rw [digitEq]
    simpa only [head, scale, Nat.div_div_eq_div_mul, ← Nat.pow_add] using
      digits (length-width+i) (by omega)
  have tested := checkHeads_covers (width-tail) 0 anchor al anchorDigits checked
  simp only [Nat.zero_mul, Nat.zero_add] at tested
  have covered : k%10^16 ∈ benchCanonical25 15 := by
    rw [benchCanonical25_eq]
    exact canonical25_covers 15 k units (fun i hi => digits i (by omega))
  have bounded : index17.high ≤ 10^(17-1) := by decide +kernel
  have bad := checkAnchor_rejects packedBounds17 bounded (verifiedCoverage17 _ covered)
    ap coarseLo coarseHi fineLo fineHi wordBound wordDigits tested
  have good : lowDigits25 (length-width-17) (k^2/10^17) = true := by
    apply (lowDigits25_correct _ _).mpr
    intro i hi
    simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_add] using digits (17+i) (by omega)
  rw [good] at bad
  cases bad


end Loop5.A016069

namespace Loop5.A016069

def digitsUntilZero25 : Nat → Nat → Bool
  | 0, value => value == 0
  | fuel+1, value =>
    if value == 0 then true else permitted25 (value%10) && digitsUntilZero25 fuel (value/10)

def knownFive (k : Nat) : Bool := k == 5 || k == 15 || k == 235

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem checkedFiveBelow10000 :
    (List.range 1000).all (fun q =>
      let k := 10*q+5
      !digitsUntilZero25 8 (k^2) || knownFive k) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem checkedFiveBelowPeriod9 :
    (benchCanonical25 7).all (fun k => !digitsUntilZero25 7 (k^2 / 10^9)) = true := by
  decide +kernel


end Loop5.A016069

namespace Loop5.A016069

theorem digitsUntilZero25_pass (fuel value : Nat) (bound : value < 10^fuel)
    (digits : ∀ i, 10^i ≤ value → value/10^i%10=2 ∨ value/10^i%10=5) :
    digitsUntilZero25 fuel value = true := by
  induction fuel generalizing value with
  | zero =>
    have zero : value = 0 := by omega
    simp [digitsUntilZero25, zero]
  | succ fuel ih =>
    by_cases h : value = 0
    · simp [digitsUntilZero25, h]
    have one : (10 : Nat)^0 ≤ value := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
    have digit : permitted25 (value%10) = true := permitted25_iff.mpr (by
      simpa using digits 0 one)
    have rest : value/10 < 10^fuel := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa only [Nat.pow_succ] using bound)
    have ds : ∀ i, 10^i ≤ value/10 → (value/10)/10^i%10=2 ∨ (value/10)/10^i%10=5 := by
      intro i hi
      have hi' : 10^(i+1) ≤ value := by
        simpa only [Nat.pow_succ] using (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp hi
      simpa only [Nat.div_div_eq_div_mul, Nat.mul_comm 10, ← Nat.pow_succ] using digits (i+1) hi'
    simp [digitsUntilZero25, h, digit, ih _ rest ds]

theorem fiveTailPasses {k cut fuel : Nat} (bound : k^2 < 10^(fuel+cut))
    (units : k%10=5) (two : (Nat.digits 10 (k^2)).toFinset.card = 2) :
    digitsUntilZero25 fuel (k^2/10^cut) = true := by
  have pos : 0 < (10 : Nat)^cut := Nat.pow_pos (by decide)
  refine digitsUntilZero25_pass fuel _ ((Nat.div_lt_iff_lt_mul pos).mpr ?_) ?_
  · simpa only [← Nat.pow_add] using bound
  · intro i hi
    have hi' : 10^(cut+i) ≤ k^2 := by
      simpa only [Nat.mul_comm, ← Nat.pow_add] using (Nat.le_div_iff_mul_le pos).mp hi
    have digit := indexed_square_digits_of_five (digitLength := cut+i+1) units two
      (by simpa using hi') (cut+i) (by omega)
    simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_add] using digit

theorem knownFiveBelowPeriod9 {k : Nat} (bound : k < 10^8)
    (units : k%10=5) (two : (Nat.digits 10 (k^2)).toFinset.card = 2) : knownFive k = true := by
  by_cases small : k < 10000
  · have q : k/10 < 1000 := by omega
    have hk : 10*(k/10)+5 = k := by
      rw [← units, Nat.add_comm]
      exact Nat.mod_add_div _ _
    have tested := List.all_eq_true.mp checkedFiveBelow10000 (k/10) (List.mem_range.mpr q)
    simp only [hk] at tested
    have pass : digitsUntilZero25 8 (k^2) = true := by
      have bb : k^2 < 10^(8+0) := Nat.pow_lt_pow_left small (by decide)
      simpa using fiveTailPasses (cut := 0) (fuel := 8) bb units two
    simpa [pass] using tested
  · have lower : 10^(9-1) ≤ k^2 := Nat.pow_le_pow_left (Nat.le_of_not_gt small) 2
    have suffix := indexed_square_digits_of_five (digitLength := 9) units two lower
    have member : k ∈ benchCanonical25 7 := by
      rw [benchCanonical25_eq]
      have h := canonical25_covers 7 k units suffix
      rwa [Nat.mod_eq_of_lt bound] at h
    have tested := List.all_eq_true.mp checkedFiveBelowPeriod9 k member
    have bb : k^2 < 10^(7+9) := by
      simpa only [← Nat.pow_mul] using Nat.pow_lt_pow_left bound (by decide : 2 ≠ 0)
    have pass := fiveTailPasses (cut := 9) (fuel := 7) bb units two
    change (!digitsUntilZero25 7 (k^2/10^9)) = true at tested
    rw [pass] at tested
    cases tested


end Loop5.A016069

namespace Loop5.A016069

def rejectsIntermediateFive (r : Nat) : Bool :=
  r < 10^8 || !digitsUntilZero25 15 (r^2/10^17)

def checksShortFiveBlock (tree : PackedIndex) : Bool :=
  (tree.values (2^index17Bits)).all (fun r =>
    rejectsIntermediateFive r && rejectsIntermediateFive (10^16-r))

theorem shortFiveBlockSplit (depth : Nat) (tree : PackedIndex) :
    (shards depth tree).all checksShortFiveBlock = checksShortFiveBlock tree := by
  induction depth generalizing tree with
  | zero => simp [shards]
  | succ depth ih => cases tree <;>
      simp [shards, List.all_append, ih, checksShortFiveBlock, PackedIndex.values]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem firstShortFiveBlock : checksShortFiveBlock (packedShard17 0) = true := by
  decide +kernel


end Loop5.A016069

namespace Loop5.A016069

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard1 : checksShortFiveBlock (packedShard17 1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard2 : checksShortFiveBlock (packedShard17 2) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard3 : checksShortFiveBlock (packedShard17 3) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard4 : checksShortFiveBlock (packedShard17 4) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard5 : checksShortFiveBlock (packedShard17 5) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard6 : checksShortFiveBlock (packedShard17 6) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard7 : checksShortFiveBlock (packedShard17 7) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard8 : checksShortFiveBlock (packedShard17 8) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard9 : checksShortFiveBlock (packedShard17 9) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard10 : checksShortFiveBlock (packedShard17 10) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard11 : checksShortFiveBlock (packedShard17 11) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard12 : checksShortFiveBlock (packedShard17 12) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard13 : checksShortFiveBlock (packedShard17 13) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard14 : checksShortFiveBlock (packedShard17 14) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard15 : checksShortFiveBlock (packedShard17 15) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard16 : checksShortFiveBlock (packedShard17 16) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard17 : checksShortFiveBlock (packedShard17 17) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard18 : checksShortFiveBlock (packedShard17 18) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard19 : checksShortFiveBlock (packedShard17 19) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard20 : checksShortFiveBlock (packedShard17 20) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard21 : checksShortFiveBlock (packedShard17 21) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard22 : checksShortFiveBlock (packedShard17 22) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard23 : checksShortFiveBlock (packedShard17 23) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard24 : checksShortFiveBlock (packedShard17 24) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard25 : checksShortFiveBlock (packedShard17 25) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard26 : checksShortFiveBlock (packedShard17 26) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard27 : checksShortFiveBlock (packedShard17 27) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard28 : checksShortFiveBlock (packedShard17 28) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard29 : checksShortFiveBlock (packedShard17 29) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard30 : checksShortFiveBlock (packedShard17 30) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem shortFiveShard31 : checksShortFiveBlock (packedShard17 31) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private theorem verifiedShortAt (i : ℕ) (hi : i<32) :
    checksShortFiveBlock (packedShard17 i) = true := by
  interval_cases i
  · exact firstShortFiveBlock
  · exact shortFiveShard1
  · exact shortFiveShard2
  · exact shortFiveShard3
  · exact shortFiveShard4
  · exact shortFiveShard5
  · exact shortFiveShard6
  · exact shortFiveShard7
  · exact shortFiveShard8
  · exact shortFiveShard9
  · exact shortFiveShard10
  · exact shortFiveShard11
  · exact shortFiveShard12
  · exact shortFiveShard13
  · exact shortFiveShard14
  · exact shortFiveShard15
  · exact shortFiveShard16
  · exact shortFiveShard17
  · exact shortFiveShard18
  · exact shortFiveShard19
  · exact shortFiveShard20
  · exact shortFiveShard21
  · exact shortFiveShard22
  · exact shortFiveShard23
  · exact shortFiveShard24
  · exact shortFiveShard25
  · exact shortFiveShard26
  · exact shortFiveShard27
  · exact shortFiveShard28
  · exact shortFiveShard29
  · exact shortFiveShard30
  · exact shortFiveShard31

set_option maxRecDepth 30000 in
theorem checkedAllShortFive : checksShortFiveBlock index17 = true := by
  rw [← shortFiveBlockSplit 5 index17]
  apply List.all_eq_true.mpr
  intro shard member
  obtain ⟨i, hi, hshard⟩ := List.mem_iff_getElem.mp member
  have len : (shards 5 index17).length = 32 := by decide +kernel
  have hi32 : i<32 := by rwa [len] at hi
  have eq : packedShard17 i = shard := by
    unfold packedShard17
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hshard]
  rw [← eq]
  exact verifiedShortAt i hi32

end Loop5.A016069

namespace Loop5.A016069

theorem knownFiveBelowPeriod17 {k : Nat} (bound : k < 10^16)
    (units : k%10=5) (two : (Nat.digits 10 (k^2)).toFinset.card = 2) :
    k ∈ ([5,15,235] : List Nat) := by
  by_cases small : k < 10^8
  · simpa [knownFive, or_assoc] using knownFiveBelowPeriod9 small units two
  · have smallGe : (10 : Nat)^8 ≤ k := Nat.le_of_not_gt small
    have lower : 10^(17-1) ≤ k^2 := by
      simpa only [← Nat.pow_mul] using Nat.pow_le_pow_left smallGe 2
    have digits := indexed_square_digits_of_five (digitLength := 17) units two lower
    have member : k ∈ benchCanonical25 15 := by
      rw [benchCanonical25_eq]
      have h := canonical25_covers 15 k units digits
      rwa [Nat.mod_eq_of_lt bound] at h
    have both := verifiedCoverage17 k member
    have rejected : rejectsIntermediateFive k = true := by
      rcases List.mem_append.mp both with h | h
      · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedAllShortFive k h)).1
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedAllShortFive r
          (List.mem_reverse.mp hr))).2
    have sq : k^2 < 10^(15+17) := by
      simpa only [← Nat.pow_mul] using Nat.pow_lt_pow_left bound (by decide : 2 ≠ 0)
    have good := fiveTailPasses (cut := 17) (fuel := 15) sq units two
    have bad : (!digitsUntilZero25 15 (k^2/10^17)) = true := by
      simpa only [rejectsIntermediateFive, decide_eq_false_iff_not.mpr small, Bool.false_or] using rejected
    rw [good] at bad
    cases bad


end Loop5.A016069

namespace Loop5.A016069

private theorem sumModThree {digits : List Nat} (allowed : ∀ d ∈ digits, d=2 ∨ d=5) :
    digits.sum ≡ 2 * digits.length [MOD 3] := by
  induction digits with
  | nil => exact Nat.ModEq.refl 0
  | cons d ds ih =>
    have hd : d ≡ 2 [MOD 3] := by
      rcases allowed d (List.mem_cons_self) with rfl | rfl <;> decide
    have hs := ih (fun e he => allowed e (List.mem_cons_of_mem _ he))
    simpa only [List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm] using hd.add hs

private theorem squareModThree (k : Nat) : k^2 % 3 ≠ 2 := by
  have test : ∀ r : Fin 3, r.val^2 % 3 ≠ 2 := by decide +kernel
  have reduced := (show (k % 3) ≡ k [MOD 3] from Nat.mod_mod k 3).pow 2
  change (k%3)^2%3 = k^2%3 at reduced
  intro h
  exact test ⟨k%3, by omega⟩ (reduced.trans h)

theorem digitLengthNotOneModThree {k : Nat} (units : k%10=5)
    (two : (Nat.digits 10 (k^2)).toFinset.card = 2) :
    (Nat.digits 10 (k^2)).length % 3 ≠ 1 := by
  have relation := (Nat.modEq_three_digits_sum (k^2)).trans
    (sumModThree (square_alphabet_of_five units two))
  change k^2%3 = (2*(Nat.digits 10 (k^2)).length)%3 at relation
  intro rem
  apply squareModThree k
  rw [relation, Nat.mul_mod, rem]

end Loop5.A016069

namespace Loop5.A016069

def FiveLengthExcluded (length : Nat) : Prop :=
  ∀ k : Nat, 10^(length-1) ≤ k^2 → k^2 < 10^length → k%10=5 →
    (Nat.digits 10 (k^2)).toFinset.card = 2 → False

theorem classifyFiveWithLongLengths
    (exclude : ∀ length : Nat, 33 ≤ length → length ≤ 54 → length%3 ≠ 1 →
      FiveLengthExcluded length) {k : Nat} (bound : k ≤ 10^27) (units : k%10=5)
    (two : (Nat.digits 10 (k^2)).toFinset.card = 2) : k ∈ ([5,15,235] : List Nat) := by
  by_cases small : k < 10^16
  · exact knownFiveBelowPeriod17 small units two
  have low : (10 : Nat)^32 ≤ k^2 := by
    have hk : (10 : Nat)^16 ≤ k := Nat.le_of_not_gt small
    simpa only [← Nat.pow_mul] using Nat.pow_le_pow_left hk 2
  have klt : k < 10^27 := by
    have h : (10 : Nat)^27 % 10 = 0 := by decide +kernel
    by_contra! hk
    have eq : k = 10^27 := Nat.le_antisymm bound hk
    rw [eq, h] at units
    cases units
  have high : k^2 < 10^54 := by
    simpa only [← Nat.pow_mul] using Nat.pow_lt_pow_left klt (by decide : 2 ≠ 0)
  let length := (Nat.digits 10 (k^2)).length
  have nz : k^2 ≠ 0 := by omega
  have lp : 0 < length := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr nz)
  have lb := Nat.base_pow_length_digits_le 10 (k^2) (by decide) nz
  have lower : 10^(length-1) ≤ k^2 := by
    change 10^length ≤ 10*k^2 at lb
    have split : length-1+1=length := by omega
    rw [← split, Nat.pow_succ] at lb
    omega
  have upper : k^2 < 10^length := Nat.lt_base_pow_length_digits (by decide)
  have minLen : 33 ≤ length := by
    by_contra! short
    have order : (10 : Nat)^length ≤ 10^32 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_le_of_gt upper) (order.trans low)
  have maxLen : length ≤ 54 := by
    by_contra! long
    have order : (10 : Nat)^54 ≤ 10^(length-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_le_of_gt high) (order.trans lower)
  exact (exclude length minLen maxLen (digitLengthNotOneModThree units two) k lower upper units two).elim


end Loop5.A016069

namespace Loop5.A016069

theorem checkHeadsAdd (ok : Nat → Bool) (inner outer start : Nat) :
    checkHeads ok (inner+outer) start = checkHeads (checkHeads ok inner) outer start := by
  induction outer generalizing start with
  | zero => rfl
  | succ outer ih =>
    rw [Nat.add_succ]
    change (checkHeads ok (inner+outer) (10*start+2) && checkHeads ok (inner+outer) (10*start+5)) =
      (checkHeads (checkHeads ok inner) outer (10*start+2) &&
        checkHeads (checkHeads ok inner) outer (10*start+5))
    rw [ih (10*start+2), ih (10*start+5)]

theorem assembleHeadBlocks (q : Nat → Bool)
    (h22222 : q 22222 = true)
    (h22225 : q 22225 = true)
    (h22252 : q 22252 = true)
    (h22255 : q 22255 = true)
    (h22522 : q 22522 = true)
    (h22525 : q 22525 = true)
    (h22552 : q 22552 = true)
    (h22555 : q 22555 = true)
    (h25222 : q 25222 = true)
    (h25225 : q 25225 = true)
    (h25252 : q 25252 = true)
    (h25255 : q 25255 = true)
    (h25522 : q 25522 = true)
    (h25525 : q 25525 = true)
    (h25552 : q 25552 = true)
    (h25555 : q 25555 = true)
    (h52222 : q 52222 = true)
    (h52225 : q 52225 = true)
    (h52252 : q 52252 = true)
    (h52255 : q 52255 = true)
    (h52522 : q 52522 = true)
    (h52525 : q 52525 = true)
    (h52552 : q 52552 = true)
    (h52555 : q 52555 = true)
    (h55222 : q 55222 = true)
    (h55225 : q 55225 = true)
    (h55252 : q 55252 = true)
    (h55255 : q 55255 = true)
    (h55522 : q 55522 = true)
    (h55525 : q 55525 = true)
    (h55552 : q 55552 = true)
    (h55555 : q 55555 = true)
    : checkHeads q 5 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h22222, h22225⟩, Bool.and_eq_true_iff.mpr ⟨h22252, h22255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h22522, h22525⟩, Bool.and_eq_true_iff.mpr ⟨h22552, h22555⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h25222, h25225⟩, Bool.and_eq_true_iff.mpr ⟨h25252, h25255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h25522, h25525⟩, Bool.and_eq_true_iff.mpr ⟨h25552, h25555⟩⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h52222, h52225⟩, Bool.and_eq_true_iff.mpr ⟨h52252, h52255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h52522, h52525⟩, Bool.and_eq_true_iff.mpr ⟨h52552, h52555⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h55222, h55225⟩, Bool.and_eq_true_iff.mpr ⟨h55252, h55255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h55522, h55525⟩, Bool.and_eq_true_iff.mpr ⟨h55552, h55555⟩⟩⟩⟩⟩

end Loop5.A016069

namespace Loop5.A016069

theorem assembleBlocks1 (q : Nat → Bool)
    (h2 : q 2 = true)
    (h5 : q 5 = true)
    : checkHeads q 1 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨h2, h5⟩

theorem assembleBlocks2 (q : Nat → Bool)
    (h22 : q 22 = true)
    (h25 : q 25 = true)
    (h52 : q 52 = true)
    (h55 : q 55 = true)
    : checkHeads q 2 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h22, h25⟩, Bool.and_eq_true_iff.mpr ⟨h52, h55⟩⟩

theorem assembleBlocks3 (q : Nat → Bool)
    (h222 : q 222 = true)
    (h225 : q 225 = true)
    (h252 : q 252 = true)
    (h255 : q 255 = true)
    (h522 : q 522 = true)
    (h525 : q 525 = true)
    (h552 : q 552 = true)
    (h555 : q 555 = true)
    : checkHeads q 3 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h222, h225⟩, Bool.and_eq_true_iff.mpr ⟨h252, h255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h522, h525⟩, Bool.and_eq_true_iff.mpr ⟨h552, h555⟩⟩⟩

theorem assembleBlocks4 (q : Nat → Bool)
    (h2222 : q 2222 = true)
    (h2225 : q 2225 = true)
    (h2252 : q 2252 = true)
    (h2255 : q 2255 = true)
    (h2522 : q 2522 = true)
    (h2525 : q 2525 = true)
    (h2552 : q 2552 = true)
    (h2555 : q 2555 = true)
    (h5222 : q 5222 = true)
    (h5225 : q 5225 = true)
    (h5252 : q 5252 = true)
    (h5255 : q 5255 = true)
    (h5522 : q 5522 = true)
    (h5525 : q 5525 = true)
    (h5552 : q 5552 = true)
    (h5555 : q 5555 = true)
    : checkHeads q 4 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h2222, h2225⟩, Bool.and_eq_true_iff.mpr ⟨h2252, h2255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h2522, h2525⟩, Bool.and_eq_true_iff.mpr ⟨h2552, h2555⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h5222, h5225⟩, Bool.and_eq_true_iff.mpr ⟨h5252, h5255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h5522, h5525⟩, Bool.and_eq_true_iff.mpr ⟨h5552, h5555⟩⟩⟩⟩

theorem assembleBlocks6 (q : Nat → Bool)
    (h222222 : q 222222 = true)
    (h222225 : q 222225 = true)
    (h222252 : q 222252 = true)
    (h222255 : q 222255 = true)
    (h222522 : q 222522 = true)
    (h222525 : q 222525 = true)
    (h222552 : q 222552 = true)
    (h222555 : q 222555 = true)
    (h225222 : q 225222 = true)
    (h225225 : q 225225 = true)
    (h225252 : q 225252 = true)
    (h225255 : q 225255 = true)
    (h225522 : q 225522 = true)
    (h225525 : q 225525 = true)
    (h225552 : q 225552 = true)
    (h225555 : q 225555 = true)
    (h252222 : q 252222 = true)
    (h252225 : q 252225 = true)
    (h252252 : q 252252 = true)
    (h252255 : q 252255 = true)
    (h252522 : q 252522 = true)
    (h252525 : q 252525 = true)
    (h252552 : q 252552 = true)
    (h252555 : q 252555 = true)
    (h255222 : q 255222 = true)
    (h255225 : q 255225 = true)
    (h255252 : q 255252 = true)
    (h255255 : q 255255 = true)
    (h255522 : q 255522 = true)
    (h255525 : q 255525 = true)
    (h255552 : q 255552 = true)
    (h255555 : q 255555 = true)
    (h522222 : q 522222 = true)
    (h522225 : q 522225 = true)
    (h522252 : q 522252 = true)
    (h522255 : q 522255 = true)
    (h522522 : q 522522 = true)
    (h522525 : q 522525 = true)
    (h522552 : q 522552 = true)
    (h522555 : q 522555 = true)
    (h525222 : q 525222 = true)
    (h525225 : q 525225 = true)
    (h525252 : q 525252 = true)
    (h525255 : q 525255 = true)
    (h525522 : q 525522 = true)
    (h525525 : q 525525 = true)
    (h525552 : q 525552 = true)
    (h525555 : q 525555 = true)
    (h552222 : q 552222 = true)
    (h552225 : q 552225 = true)
    (h552252 : q 552252 = true)
    (h552255 : q 552255 = true)
    (h552522 : q 552522 = true)
    (h552525 : q 552525 = true)
    (h552552 : q 552552 = true)
    (h552555 : q 552555 = true)
    (h555222 : q 555222 = true)
    (h555225 : q 555225 = true)
    (h555252 : q 555252 = true)
    (h555255 : q 555255 = true)
    (h555522 : q 555522 = true)
    (h555525 : q 555525 = true)
    (h555552 : q 555552 = true)
    (h555555 : q 555555 = true)
    : checkHeads q 6 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h222222, h222225⟩, Bool.and_eq_true_iff.mpr ⟨h222252, h222255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h222522, h222525⟩, Bool.and_eq_true_iff.mpr ⟨h222552, h222555⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h225222, h225225⟩, Bool.and_eq_true_iff.mpr ⟨h225252, h225255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h225522, h225525⟩, Bool.and_eq_true_iff.mpr ⟨h225552, h225555⟩⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h252222, h252225⟩, Bool.and_eq_true_iff.mpr ⟨h252252, h252255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h252522, h252525⟩, Bool.and_eq_true_iff.mpr ⟨h252552, h252555⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h255222, h255225⟩, Bool.and_eq_true_iff.mpr ⟨h255252, h255255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h255522, h255525⟩, Bool.and_eq_true_iff.mpr ⟨h255552, h255555⟩⟩⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h522222, h522225⟩, Bool.and_eq_true_iff.mpr ⟨h522252, h522255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h522522, h522525⟩, Bool.and_eq_true_iff.mpr ⟨h522552, h522555⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h525222, h525225⟩, Bool.and_eq_true_iff.mpr ⟨h525252, h525255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h525522, h525525⟩, Bool.and_eq_true_iff.mpr ⟨h525552, h525555⟩⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h552222, h552225⟩, Bool.and_eq_true_iff.mpr ⟨h552252, h552255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h552522, h552525⟩, Bool.and_eq_true_iff.mpr ⟨h552552, h552555⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h555222, h555225⟩, Bool.and_eq_true_iff.mpr ⟨h555252, h555255⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h555522, h555525⟩, Bool.and_eq_true_iff.mpr ⟨h555552, h555555⟩⟩⟩⟩⟩⟩

end Loop5.A016069

open Loop5.A016069

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem packedAnchorSecond1024 :
    checkHeads (checkAnchor index17 index17Bits 53 15 17 6) 4 22225 = true := by
  decide +kernel

open Loop5.A016069

abbrev q53 := checkAnchor index17 index17Bits 53 15 17 6

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_22222 : checkHeads q53 4 22222 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_22252 : checkHeads q53 4 22252 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_22255 : checkHeads q53 4 22255 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_22522 : checkHeads q53 4 22522 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_22525 : checkHeads q53 4 22525 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_22552 : checkHeads q53 4 22552 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_22555 : checkHeads q53 4 22555 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25222 : checkHeads q53 4 25222 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25225 : checkHeads q53 4 25225 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25252 : checkHeads q53 4 25252 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25255 : checkHeads q53 4 25255 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25522 : checkHeads q53 4 25522 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25525 : checkHeads q53 4 25525 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25552 : checkHeads q53 4 25552 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_25555 : checkHeads q53 4 25555 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52222 : checkHeads q53 4 52222 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52225 : checkHeads q53 4 52225 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52252 : checkHeads q53 4 52252 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52255 : checkHeads q53 4 52255 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52522 : checkHeads q53 4 52522 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52525 : checkHeads q53 4 52525 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52552 : checkHeads q53 4 52552 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_52555 : checkHeads q53 4 52555 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55222 : checkHeads q53 4 55222 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55225 : checkHeads q53 4 55225 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55252 : checkHeads q53 4 55252 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55255 : checkHeads q53 4 55255 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55522 : checkHeads q53 4 55522 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55525 : checkHeads q53 4 55525 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55552 : checkHeads q53 4 55552 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem anchors53_55555 : checkHeads q53 4 55555 = true := by
  decide +kernel

theorem allAnchors53 : checkHeads q53 9 0 = true := by
  change checkHeads q53 (4+5) 0 = true
  rw [checkHeadsAdd]
  exact assembleHeadBlocks (checkHeads q53 4)
    anchors53_22222
    packedAnchorSecond1024
    anchors53_22252
    anchors53_22255
    anchors53_22522
    anchors53_22525
    anchors53_22552
    anchors53_22555
    anchors53_25222
    anchors53_25225
    anchors53_25252
    anchors53_25255
    anchors53_25522
    anchors53_25525
    anchors53_25552
    anchors53_25555
    anchors53_52222
    anchors53_52225
    anchors53_52252
    anchors53_52255
    anchors53_52522
    anchors53_52525
    anchors53_52552
    anchors53_52555
    anchors53_55222
    anchors53_55225
    anchors53_55252
    anchors53_55255
    anchors53_55522
    anchors53_55525
    anchors53_55552
    anchors53_55555

open Loop5.A016069

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem packedAnchorFirst1024Len54 :
    checkHeads (checkAnchor index17 index17Bits 54 16 17 6) 4 222222 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q33 := checkAnchor index17 index17Bits 33 7 17 3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem checkedLength33 : checkHeads q33 4 0 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q35 := checkAnchor index17 index17Bits 35 8 17 3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem checkedLength35 : checkHeads q35 5 0 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q36 := checkAnchor index17 index17Bits 36 8 17 3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem checkedLength36 : checkHeads q36 5 0 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q38 := checkAnchor index17 index17Bits 38 9 17 4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem checkedLength38 : checkHeads q38 5 0 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q39 := checkAnchor index17 index17Bits 39 9 17 4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem checkedLength39 : checkHeads q39 5 0 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q41 := checkAnchor index17 index17Bits 41 10 17 4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem checkedLength41 : checkHeads q41 6 0 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q42 := checkAnchor index17 index17Bits 42 10 17 4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem checkedLength42 : checkHeads q42 6 0 = true := by
  decide +kernel

open Loop5.A016069

private abbrev q44 := checkAnchor index17 index17Bits 44 11 17 5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block44_2 : checkHeads q44 5 2 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block44_5 : checkHeads q44 5 5 = true := by
  decide +kernel

theorem checkedLength44 : checkHeads q44 6 0 = true := by
  change checkHeads q44 (5+1) 0 = true
  rw [checkHeadsAdd]
  exact assembleBlocks1 (checkHeads q44 5)
    block44_2
    block44_5

open Loop5.A016069

private abbrev q45 := checkAnchor index17 index17Bits 45 11 17 5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block45_2 : checkHeads q45 5 2 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block45_5 : checkHeads q45 5 5 = true := by
  decide +kernel

theorem checkedLength45 : checkHeads q45 6 0 = true := by
  change checkHeads q45 (5+1) 0 = true
  rw [checkHeadsAdd]
  exact assembleBlocks1 (checkHeads q45 5)
    block45_2
    block45_5

open Loop5.A016069

private abbrev q47 := checkAnchor index17 index17Bits 47 12 17 5

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block47_22 : checkHeads q47 5 22 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block47_25 : checkHeads q47 5 25 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block47_52 : checkHeads q47 5 52 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block47_55 : checkHeads q47 5 55 = true := by
  decide +kernel

theorem checkedLength47 : checkHeads q47 7 0 = true := by
  change checkHeads q47 (5+2) 0 = true
  rw [checkHeadsAdd]
  exact assembleBlocks2 (checkHeads q47 5)
    block47_22
    block47_25
    block47_52
    block47_55

open Loop5.A016069

private abbrev q48 := checkAnchor index17 index17Bits 48 13 17 6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_222 : checkHeads q48 4 222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_225 : checkHeads q48 4 225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_252 : checkHeads q48 4 252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_255 : checkHeads q48 4 255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_522 : checkHeads q48 4 522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_525 : checkHeads q48 4 525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_552 : checkHeads q48 4 552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block48_555 : checkHeads q48 4 555 = true := by
  decide +kernel

theorem checkedLength48 : checkHeads q48 7 0 = true := by
  change checkHeads q48 (4+3) 0 = true
  rw [checkHeadsAdd]
  exact assembleBlocks3 (checkHeads q48 4)
    block48_222
    block48_225
    block48_252
    block48_255
    block48_522
    block48_525
    block48_552
    block48_555

open Loop5.A016069

private abbrev q50 := checkAnchor index17 index17Bits 50 14 17 6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2222 : checkHeads q50 4 2222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2225 : checkHeads q50 4 2225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2252 : checkHeads q50 4 2252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2255 : checkHeads q50 4 2255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2522 : checkHeads q50 4 2522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2525 : checkHeads q50 4 2525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2552 : checkHeads q50 4 2552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_2555 : checkHeads q50 4 2555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5222 : checkHeads q50 4 5222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5225 : checkHeads q50 4 5225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5252 : checkHeads q50 4 5252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5255 : checkHeads q50 4 5255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5522 : checkHeads q50 4 5522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5525 : checkHeads q50 4 5525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5552 : checkHeads q50 4 5552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block50_5555 : checkHeads q50 4 5555 = true := by
  decide +kernel

theorem checkedLength50 : checkHeads q50 8 0 = true := by
  change checkHeads q50 (4+4) 0 = true
  rw [checkHeadsAdd]
  exact assembleBlocks4 (checkHeads q50 4)
    block50_2222
    block50_2225
    block50_2252
    block50_2255
    block50_2522
    block50_2525
    block50_2552
    block50_2555
    block50_5222
    block50_5225
    block50_5252
    block50_5255
    block50_5522
    block50_5525
    block50_5552
    block50_5555

open Loop5.A016069

private abbrev q51 := checkAnchor index17 index17Bits 51 14 17 6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2222 : checkHeads q51 4 2222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2225 : checkHeads q51 4 2225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2252 : checkHeads q51 4 2252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2255 : checkHeads q51 4 2255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2522 : checkHeads q51 4 2522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2525 : checkHeads q51 4 2525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2552 : checkHeads q51 4 2552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_2555 : checkHeads q51 4 2555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5222 : checkHeads q51 4 5222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5225 : checkHeads q51 4 5225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5252 : checkHeads q51 4 5252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5255 : checkHeads q51 4 5255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5522 : checkHeads q51 4 5522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5525 : checkHeads q51 4 5525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5552 : checkHeads q51 4 5552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block51_5555 : checkHeads q51 4 5555 = true := by
  decide +kernel

theorem checkedLength51 : checkHeads q51 8 0 = true := by
  change checkHeads q51 (4+4) 0 = true
  rw [checkHeadsAdd]
  exact assembleBlocks4 (checkHeads q51 4)
    block51_2222
    block51_2225
    block51_2252
    block51_2255
    block51_2522
    block51_2525
    block51_2552
    block51_2555
    block51_5222
    block51_5225
    block51_5252
    block51_5255
    block51_5522
    block51_5525
    block51_5552
    block51_5555

open Loop5.A016069

private abbrev q54 := checkAnchor index17 index17Bits 54 16 17 6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_222225 : checkHeads q54 4 222225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_222252 : checkHeads q54 4 222252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_222255 : checkHeads q54 4 222255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_222522 : checkHeads q54 4 222522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_222525 : checkHeads q54 4 222525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_222552 : checkHeads q54 4 222552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_222555 : checkHeads q54 4 222555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225222 : checkHeads q54 4 225222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225225 : checkHeads q54 4 225225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225252 : checkHeads q54 4 225252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225255 : checkHeads q54 4 225255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225522 : checkHeads q54 4 225522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225525 : checkHeads q54 4 225525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225552 : checkHeads q54 4 225552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_225555 : checkHeads q54 4 225555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252222 : checkHeads q54 4 252222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252225 : checkHeads q54 4 252225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252252 : checkHeads q54 4 252252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252255 : checkHeads q54 4 252255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252522 : checkHeads q54 4 252522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252525 : checkHeads q54 4 252525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252552 : checkHeads q54 4 252552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_252555 : checkHeads q54 4 252555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255222 : checkHeads q54 4 255222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255225 : checkHeads q54 4 255225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255252 : checkHeads q54 4 255252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255255 : checkHeads q54 4 255255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255522 : checkHeads q54 4 255522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255525 : checkHeads q54 4 255525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255552 : checkHeads q54 4 255552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_255555 : checkHeads q54 4 255555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522222 : checkHeads q54 4 522222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522225 : checkHeads q54 4 522225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522252 : checkHeads q54 4 522252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522255 : checkHeads q54 4 522255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522522 : checkHeads q54 4 522522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522525 : checkHeads q54 4 522525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522552 : checkHeads q54 4 522552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_522555 : checkHeads q54 4 522555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525222 : checkHeads q54 4 525222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525225 : checkHeads q54 4 525225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525252 : checkHeads q54 4 525252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525255 : checkHeads q54 4 525255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525522 : checkHeads q54 4 525522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525525 : checkHeads q54 4 525525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525552 : checkHeads q54 4 525552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_525555 : checkHeads q54 4 525555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552222 : checkHeads q54 4 552222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552225 : checkHeads q54 4 552225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552252 : checkHeads q54 4 552252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552255 : checkHeads q54 4 552255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552522 : checkHeads q54 4 552522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552525 : checkHeads q54 4 552525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552552 : checkHeads q54 4 552552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_552555 : checkHeads q54 4 552555 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555222 : checkHeads q54 4 555222 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555225 : checkHeads q54 4 555225 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555252 : checkHeads q54 4 555252 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555255 : checkHeads q54 4 555255 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555522 : checkHeads q54 4 555522 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555525 : checkHeads q54 4 555525 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555552 : checkHeads q54 4 555552 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem block54_555555 : checkHeads q54 4 555555 = true := by
  decide +kernel

theorem checkedLength54 : checkHeads q54 10 0 = true := by
  change checkHeads q54 (4+6) 0 = true
  rw [checkHeadsAdd]
  exact assembleBlocks6 (checkHeads q54 4)
    packedAnchorFirst1024Len54
    block54_222225
    block54_222252
    block54_222255
    block54_222522
    block54_222525
    block54_222552
    block54_222555
    block54_225222
    block54_225225
    block54_225252
    block54_225255
    block54_225522
    block54_225525
    block54_225552
    block54_225555
    block54_252222
    block54_252225
    block54_252252
    block54_252255
    block54_252522
    block54_252525
    block54_252552
    block54_252555
    block54_255222
    block54_255225
    block54_255252
    block54_255255
    block54_255522
    block54_255525
    block54_255552
    block54_255555
    block54_522222
    block54_522225
    block54_522252
    block54_522255
    block54_522522
    block54_522525
    block54_522552
    block54_522555
    block54_525222
    block54_525225
    block54_525252
    block54_525255
    block54_525522
    block54_525525
    block54_525552
    block54_525555
    block54_552222
    block54_552225
    block54_552252
    block54_552255
    block54_552522
    block54_552525
    block54_552552
    block54_552555
    block54_555222
    block54_555225
    block54_555252
    block54_555255
    block54_555522
    block54_555525
    block54_555552
    block54_555555

theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1.H2 := by
  intro k bound units two
  apply Loop5.A016069.classifyFiveWithLongLengths _ bound units two
  intro length low high residue
  interval_cases length
  all_goals first
    | exact (residue (by decide)).elim
    | intro root lower upper ends twoDigits
      first
      | exact noAnchoredSquare (length := 33) (width := 7) (tail := 3)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength33
      | exact noAnchoredSquare (length := 35) (width := 8) (tail := 3)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength35
      | exact noAnchoredSquare (length := 36) (width := 8) (tail := 3)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength36
      | exact noAnchoredSquare (length := 38) (width := 9) (tail := 4)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength38
      | exact noAnchoredSquare (length := 39) (width := 9) (tail := 4)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength39
      | exact noAnchoredSquare (length := 41) (width := 10) (tail := 4)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength41
      | exact noAnchoredSquare (length := 42) (width := 10) (tail := 4)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength42
      | exact noAnchoredSquare (length := 44) (width := 11) (tail := 5)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength44
      | exact noAnchoredSquare (length := 45) (width := 11) (tail := 5)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength45
      | exact noAnchoredSquare (length := 47) (width := 12) (tail := 5)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength47
      | exact noAnchoredSquare (length := 48) (width := 13) (tail := 6)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength48
      | exact noAnchoredSquare (length := 50) (width := 14) (tail := 6)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength50
      | exact noAnchoredSquare (length := 51) (width := 14) (tail := 6)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength51
      | exact noAnchoredSquare (length := 53) (width := 15) (tail := 6)
          (by decide) (by decide) (by decide) lower upper ends twoDigits allAnchors53
      | exact noAnchoredSquare (length := 54) (width := 16) (tail := 6)
          (by decide) (by decide) (by decide) lower upper ends twoDigits checkedLength54
