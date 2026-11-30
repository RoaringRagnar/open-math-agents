import Mathlib

/-!
# Largest exception for sums of distinct positive fourth powers

OEIS A046039 records 5,134,240 as the last exception, credited to Charles R. Greathouse IV.
Kevin Buzzard also reports a finite computation followed by induction in Chalkdust (July 2015).
This certificate computes reachable sums through the 48th fourth power and extends a verified
interval by adjoining successive fourth powers. The proof uses no external computation.

Sources: https://oeis.org/A046039 and https://chalkdustmagazine.com/blog/thoughts-on-the-crossnumber/
-/

namespace DistinctFourthPowers

def bits : ℕ → ℕ
  | 0 => 1
  | k + 1 => let old := bits k; old ||| (old <<< ((k + 1) ^ 4))

def RepresentedWith (k n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ a ∈ s, 0 < a ∧ a ≤ k) ∧ (∑ a ∈ s, a ^ 4) = n

def Represented (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧ (∑ a ∈ s, a ^ 4) = n

theorem represented_succ {k n : ℕ} : RepresentedWith (k + 1) n ↔
    RepresentedWith k n ∨ ((k + 1) ^ 4 ≤ n ∧ RepresentedWith k (n - (k + 1) ^ 4)) := by
  constructor
  · rintro ⟨s, bound, hsum⟩
    by_cases h : k + 1 ∈ s
    · have hsplit := Finset.sum_erase_add s (fun a : ℕ => a ^ 4) h
      right
      refine ⟨by omega, s.erase (k + 1), ?_, by omega⟩
      intro a ha
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp ha
      obtain ⟨hpos, hle⟩ := bound a hs
      exact ⟨hpos, by omega⟩
    · left
      refine ⟨s, ?_, hsum⟩
      intro a ha
      obtain ⟨hpos, hle⟩ := bound a ha
      refine ⟨hpos, ?_⟩
      by_contra hgt
      exact h (by rwa [show a = k + 1 by omega] at ha)
  · rintro (⟨s, bound, hsum⟩ | ⟨hle, s, bound, hsum⟩)
    · exact ⟨s, fun a ha => ⟨(bound a ha).1, (bound a ha).2.trans (Nat.le_succ k)⟩, hsum⟩
    · have hfresh : k + 1 ∉ s := by
        intro h
        have := (bound (k + 1) h).2
        omega
      refine ⟨insert (k + 1) s, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | hs
        · exact ⟨by omega, le_rfl⟩
        · obtain ⟨hpos, hle⟩ := bound a hs
          exact ⟨hpos, by omega⟩
      · rw [Finset.sum_insert hfresh, hsum]
        omega

theorem bit_iff_represented (k n : ℕ) : (bits k).testBit n = true ↔ RepresentedWith k n := by
  induction k generalizing n with
  | zero =>
    rw [bits, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨∅, by simp, by simp⟩
    · rintro ⟨s, bound, hsum⟩
      have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun a ha => by obtain ⟨h₁, h₂⟩ := bound a ha; omega)
      simpa [hempty, eq_comm] using hsum
  | succ k ih =>
    rw [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih, ih, represented_succ]

set_option maxHeartbeats 2000000 in
theorem finiteCertificate :
    ((bits 48 >>> 5134241) &&& ((1 <<< 5764801) - 1)) = (1 <<< 5764801) - 1 ∧
    (bits 48).testBit 5134240 = false := by
  decide +kernel

theorem maskBit {width i : ℕ} (hi : i < width) :
    ((1 <<< width) - 1 : ℕ).testBit i = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

theorem baseInterval {n : ℕ} (hl : 5134241 ≤ n) (hu : n < 5134241 + 49 ^ 4) :
    RepresentedWith 48 n := by
  apply (bit_iff_represented 48 n).mp
  have he := congrArg (fun v : ℕ => v.testBit (n - 5134241)) finiteCertificate.1
  have hindex : n - 5134241 < 5764801 := by omega
  have hmask := maskBit hindex
  change ((bits 48 >>> 5134241) &&& ((1 <<< 5764801) - 1)).testBit (n - 5134241) = _ at he
  rw [Nat.testBit_land, Nat.testBit_shiftRight, hmask, Bool.and_true,
    Nat.add_sub_of_le hl] at he
  exact he

theorem fourthStep {k : ℕ} (hk : 6 ≤ k) : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc
    (6 + x + 1) ^ 4 ≤ (6 + x + 1) ^ 4 + (x^4 + 20*x^3 + 138*x^2 + 356*x + 191) :=
      Nat.le_add_right _ _
    _ = 2 * (6 + x) ^ 4 := by ring

theorem allIntervals (j : ℕ) {n : ℕ} (hl : 5134241 ≤ n)
    (hu : n < 5134241 + (49 + j) ^ 4) : RepresentedWith (48 + j) n := by
  induction j generalizing n with
  | zero => exact baseInterval hl hu
  | succ j ih =>
    have hnext : 5134241 + (49 + (j + 1)) ^ 4 ≤ 5134241 + 2 * (49 + j) ^ 4 := by
      simpa [Nat.add_assoc] using Nat.add_le_add_left (fourthStep (k := 49 + j) (by omega)) 5134241
    have hk : 48 + (j + 1) = (48 + j) + 1 := by omega
    have he : (48 + j + 1) ^ 4 = (49 + j) ^ 4 := by
      rw [show 48 + j + 1 = 49 + j by omega]
    rw [hk, represented_succ, he]
    by_cases hfirst : n < 5134241 + (49 + j) ^ 4
    · exact Or.inl (ih hl hfirst)
    · exact Or.inr ⟨by omega, ih (by omega) (by omega)⟩

theorem largestException : IsGreatest {n : ℕ | 0 < n ∧ ¬ Represented n} 5134240 := by
  constructor
  · refine ⟨by decide, ?_⟩
    rintro ⟨s, positive, hsum⟩
    have hb : RepresentedWith 48 5134240 := by
      refine ⟨s, fun a ha => ⟨positive a ha, ?_⟩, hsum⟩
      by_contra hn
      have hlo : 49 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hle : a ^ 4 ≤ ∑ b ∈ s, b ^ 4 := Finset.single_le_sum (fun b _ => Nat.zero_le (b ^ 4)) ha
      omega
    exact Bool.noConfusion (finiteCertificate.2.symm.trans ((bit_iff_represented _ _).mpr hb))
  · intro n hn
    by_contra hlt
    have hpow : n ≤ (49 + n) ^ 4 := by
      calc
        n ≤ 49 + n := by omega
        _ = (49 + n) ^ 1 := by simp
        _ ≤ (49 + n) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    obtain ⟨s, bound, hsum⟩ := allIntervals n (n := n) (by omega) (by omega)
    exact hn.2 ⟨s, fun a ha => (bound a ha).1, hsum⟩

#print axioms largestException

end DistinctFourthPowers
