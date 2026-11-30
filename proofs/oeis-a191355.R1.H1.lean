import OMAReductions.R_oeis_a191355_R1
import Mathlib

namespace OMA.S_oeis_a191355

private theorem block_value {n : ℕ} (hn : 0 < n) (c : ℕ) (xs : List ℕ) :
    Nat.ofDigits 10 ((c :: List.replicate (n - 1) 0) ++ xs) =
      c + 10 ^ n * Nat.ofDigits 10 xs := by
  rw [Nat.ofDigits_append, Nat.ofDigits_cons]
  simp only [Nat.ofDigits_replicate_zero, mul_zero, add_zero, List.length_cons,
    List.length_replicate, Nat.sub_add_cancel (by omega : 1 ≤ n)]

private theorem rootDigits {n : ℕ} (hn : 0 < n) :
    Nat.digits 10 (10 ^ n + 1) = (1 :: List.replicate (n - 1) 0) ++ [1] := by
  have hv := block_value hn 1 [1]
  simp [Nat.ofDigits_singleton] at hv
  rw [Nat.add_comm, ← hv]
  apply Nat.digits_ofDigits 10 (by decide)
  · simp [List.mem_replicate]
    grind
  · simp

private theorem cubeDigits {n : ℕ} (hn : 0 < n) :
    Nat.digits 10 ((10 ^ n + 1) ^ 3) =
      (1 :: List.replicate (n - 1) 0) ++
        ((3 :: List.replicate (n - 1) 0) ++ ((3 :: List.replicate (n - 1) 0) ++ [1])) := by
  have hv : Nat.ofDigits 10 ((1 :: List.replicate (n - 1) 0) ++
        ((3 :: List.replicate (n - 1) 0) ++ ((3 :: List.replicate (n - 1) 0) ++ [1]))) =
      (10 ^ n + 1) ^ 3 := by
    rw [block_value hn, block_value hn, block_value hn, Nat.ofDigits_singleton]
    ring
  rw [← hv]
  apply Nat.digits_ofDigits 10 (by decide)
  · simp [List.mem_replicate]
    grind
  · simp

theorem root_good {n : ℕ} (hn : 0 < n) :
    (IsPal (10 ^ n + 1) ∧ IsPal ((10 ^ n + 1) ^ 3)) ∧ TwoOnes (10 ^ n + 1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold IsPal
    rw [rootDigits hn]
    simp [List.reverse_cons]
  · unfold IsPal
    rw [cubeDigits hn]
    simp [List.reverse_cons, List.append_assoc]
  · unfold TwoOnes
    rw [rootDigits hn]
    simp [List.count_append, List.count_replicate, List.mem_replicate]
    grind

theorem root_eq_pow {k : ℕ} (hp : IsPal k) (ht : TwoOnes k) :
    ∃ n : ℕ, 0 < n ∧ k = 10 ^ n + 1 := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp [TwoOnes] at ht
  have hd : Nat.digits 10 k ≠ [] := by
    intro hnil
    apply hk
    simpa [hnil] using (Nat.ofDigits_digits 10 k).symm
  unfold IsPal at hp
  unfold TwoOnes at ht
  generalize he : Nat.digits 10 k = ds at hd hp ht
  have hlast : ds.getLast hd ≠ 0 := by
    subst ds
    exact Nat.getLast_digit_ne_zero 10 hk
  have hlastOne : ds.getLast hd = 1 :=
    (ht.2 _ (List.getLast_mem hd)).resolve_left hlast
  have hsplit : ds.dropLast ++ [1] = ds := by simpa [hlastOne] using List.dropLast_concat_getLast hd
  have hshape : ds = 1 :: (ds.dropLast.reverse) := by
    calc
      ds = ds.reverse := hp.symm
      _ = (ds.dropLast ++ [1]).reverse := congrArg List.reverse hsplit.symm
      _ = 1 :: ds.dropLast.reverse := by simp
  cases hmid : ds.dropLast with
  | nil =>
    have hsmall : ds = [1] := by simpa [hmid] using hsplit.symm
    simp [hsmall] at ht
  | cons d mid =>
    have hd1 : d = 1 := by
      have hs : d :: (mid ++ [1]) = 1 :: ds.dropLast.reverse := by
        simpa only [hmid, List.cons_append] using hsplit.trans hshape
      exact (List.cons.inj hs).1
    have hdigits : ds = (1 :: mid) ++ [1] := by
      simpa [hmid, hd1] using hsplit.symm
    have hmcount : mid.count 1 = 0 := by
      have hc := ht.1
      rw [hdigits] at hc
      simp [List.count_append] at hc
      omega
    have hmzeros : mid = List.replicate mid.length 0 := by
      apply List.eq_replicate_length.mpr
      intro d hm
      have hmem : d ∈ ds := by simp [hdigits, hm]
      exact (ht.2 d hmem).resolve_right (fun hd => (List.count_eq_zero.mp hmcount) (hd ▸ hm))
    refine ⟨mid.length + 1, by omega, ?_⟩
    have hroot := Nat.ofDigits_digits 10 k
    rw [he, hdigits, hmzeros] at hroot
    have hv := block_value (n := mid.length + 1) (by omega : 0 < mid.length + 1) 1 [1]
    simp [Nat.ofDigits_singleton] at hv
    rw [List.cons_append] at hroot
    rw [hroot, Nat.add_comm] at hv
    exact hv

private def good (k : ℕ) : Prop := IsPal k ∧ IsPal (k ^ 3)

local instance : DecidablePred good := fun k =>
  inferInstanceAs (Decidable ((Nat.digits 10 k).reverse = Nat.digits 10 k ∧
    (Nat.digits 10 (k ^ 3)).reverse = Nat.digits 10 (k ^ 3)))

private def rootAt (n : ℕ) : ℕ := 10 ^ (n + 1) + 1

private theorem rootAt_mono : StrictMono rootAt := by
  intro i j hij
  apply Nat.add_lt_add_right
  exact Nat.pow_lt_pow_right (by decide : 1 < 10) (Nat.add_lt_add_right hij 1)

private theorem good_infinite : (Set.ofPred good).Infinite := by
  apply (Set.infinite_range_of_injective rootAt_mono.injective).mono
  rintro k ⟨n, rfl⟩
  exact (root_good (n := n + 1) (by omega)).1

private def rank (n : ℕ) : ℕ := Nat.count good (rootAt n) + 1

private theorem rank_mono : StrictMono rank := by
  intro i j hij
  apply Nat.add_lt_add_right
  exact Nat.count_strict_mono (p := good)
    (root_good (n := i + 1) (by omega)).1 (rootAt_mono hij)

private def qualifying (i : ℕ) : Prop := 1 ≤ i ∧ TwoOnes (A069748 i)

private theorem qualifying_rank (n : ℕ) : qualifying (rank n) := by
  have h := root_good (n := n + 1) (by omega)
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  change TwoOnes (Nat.nth good (Nat.count good (rootAt n)))
  unfold rootAt
  rw [Nat.nth_count (p := good) h.1]
  exact h.2

private theorem qualifying_range {i : ℕ} (hi : qualifying i) : i ∈ Set.range rank := by
  have hp : good (A069748 i) := Nat.nth_mem_of_infinite good_infinite _
  obtain ⟨n, hn, hroot⟩ := root_eq_pow hp.1 hi.2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcount : Nat.count good (A069748 i) = i - 1 :=
    Nat.count_nth_of_infinite good_infinite _
  refine ⟨m, ?_⟩
  change Nat.count good (10 ^ (m + 1) + 1) + 1 = i
  rw [← hroot, hcount, Nat.sub_add_cancel hi.1]

/-- The sequence index equals one plus the number of earlier palindromic cube roots. -/
theorem a_eq_count (n : ℕ) :
    a (n + 1) = Nat.count good (10 ^ (n + 1) + 1) + 1 := by
  have hinf : (Set.ofPred qualifying).Infinite :=
    (Set.infinite_range_of_injective rank_mono.injective).mono
      (by rintro i ⟨k, rfl⟩; exact qualifying_rank k)
  have h := Nat.nth_comp_of_strictMono (p := qualifying) (n := n) rank_mono
    (fun _ hi => qualifying_range hi) (fun hf => (hinf hf).elim)
  have heq : (fun i ↦ qualifying (rank i)) = (fun _ ↦ True) := by
    funext i
    exact propext ⟨fun _ => trivial, fun _ => qualifying_rank i⟩
  rw [heq, Nat.nth_true] at h
  exact h.symm

theorem a_one : a 1 = 5 := by
  rw [show 1 = 0 + 1 by rfl, a_eq_count]
  decide +kernel

/-- A successive index gap counts the palindromic cube roots in its rank interval. -/
theorem a_gap (n : ℕ) :
    a (n + 2) - a (n + 1) =
      ((Finset.Ico (10 ^ (n + 1) + 1) (10 ^ (n + 2) + 1)).filter good).card := by
  let lower := rootAt n
  let upper := rootAt (n + 1)
  have hle : lower ≤ upper := (rootAt_mono (Nat.lt_succ_self n)).le
  rw [show n + 2 = (n + 1) + 1 by rfl, a_eq_count, a_eq_count]
  change Nat.count good upper + 1 - (Nat.count good lower + 1) =
    ((Finset.Ico lower upper).filter good).card
  rw [Nat.add_sub_add_right, Nat.count_eq_card_filter_range good upper,
    Nat.count_eq_card_filter_range good lower]
  have hsplit : (Finset.range upper).filter good =
      (Finset.range lower).filter good ∪ (Finset.Ico lower upper).filter good := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨hku, hg⟩
      by_cases hkl : k < lower
      · exact Or.inl ⟨hkl, hg⟩
      · exact Or.inr ⟨⟨by omega, hku⟩, hg⟩
    · rintro (⟨hkl, hg⟩ | ⟨⟨_, hku⟩, hg⟩)
      · exact ⟨hkl.trans_le hle, hg⟩
      · exact ⟨hku, hg⟩
  have hdisj : Disjoint ((Finset.range lower).filter good) ((Finset.Ico lower upper).filter good) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  exact Nat.add_sub_cancel_left _ _

private theorem not_pal_pow_ten {n : ℕ} (hn : 0 < n) : ¬IsPal (10 ^ n) := by
  have hd := Nat.digits_base_pow_mul (b := 10) (k := n) (m := 1) (by decide) (by decide)
  have hd' : Nat.digits 10 (10 ^ n) = List.replicate n 0 ++ [1] := by
    simpa using hd
  intro hp
  unfold IsPal at hp
  rw [hd'] at hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [List.reverse_append, List.replicate_succ] at hp

/-- Number of palindromic cube roots with decimal digit span `n`. -/
def countBySpan (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ n) (10 ^ (n + 1))).filter good).card

/-- The gap can be counted by the roots with the corresponding decimal length. -/
theorem a_gap_place (n : ℕ) :
    a (n + 2) - a (n + 1) =
      countBySpan (n + 1) := by
  rw [a_gap, countBySpan]
  change ((Finset.Ico (10 ^ (n + 1) + 1) (10 ^ (n + 2) + 1)).filter good).card =
    ((Finset.Ico (10 ^ (n + 1)) (10 ^ (n + 2))).filter good).card
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hk⟩
    have hne : k ≠ 10 ^ (n + 2) := by
      rintro rfl
      exact not_pal_pow_ten (by omega : 0 < n + 2) hk.1
    exact ⟨⟨by omega, by omega⟩, hk⟩
  · rintro ⟨⟨hlo, hhi⟩, hk⟩
    have hne : k ≠ 10 ^ (n + 1) := by
      rintro rfl
      exact not_pal_pow_ten (by omega : 0 < n + 1) hk.1
    exact ⟨⟨by omega, by omega⟩, hk⟩

end OMA.S_oeis_a191355

namespace A191355

def lengthCount (n : ℕ) : ℕ := 1 + n / 2 - (if n % 3 = 0 then 1 else 0)

end A191355

namespace OMA.S_oeis_a191355

def leading (k : ℕ) : ℕ := (Nat.digits 10 k).getLastD 0

private theorem leading_bounds {k : ℕ} (hk : k ≠ 0) :
    0 < leading k ∧ leading k < 10 ∧
      leading k * 10 ^ Nat.log 10 k ≤ k ∧
        k < (leading k + 1) * 10 ^ Nat.log 10 k := by
  let ds := Nat.digits 10 k
  have hd : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk
  let last := ds.getLast hd
  have hl : leading k = last := by
    unfold leading
    change ds.getLastD 0 = ds.getLast hd
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hd]
    rfl
  have hsplit : ds.dropLast ++ [last] = ds := List.dropLast_concat_getLast hd
  have hlen : ds.dropLast.length = Nat.log 10 k := by
    rw [List.length_dropLast, Nat.length_digits 10 k (by decide) hk]
    omega
  have heval : Nat.ofDigits 10 ds.dropLast + 10 ^ Nat.log 10 k * last = k := by
    have h := Nat.ofDigits_digits 10 k
    change Nat.ofDigits 10 ds = k at h
    rw [← hsplit, Nat.ofDigits_append, Nat.ofDigits_singleton, hlen] at h
    exact h
  have hsmall : Nat.ofDigits 10 ds.dropLast < 10 ^ Nat.log 10 k := by
    rw [← hlen]
    exact Nat.ofDigits_lt_base_pow_length (by decide) fun d hm =>
      Nat.digits_lt_base (by decide) (show d ∈ ds from List.dropLast_subset ds hm)
  rw [hl]
  refine ⟨Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hk), ?_, ?_, ?_⟩
  · exact Nat.digits_lt_base (by decide) (List.getLast_mem hd)
  · calc
      last * 10 ^ Nat.log 10 k ≤ Nat.ofDigits 10 ds.dropLast + 10 ^ Nat.log 10 k * last := by
        rw [Nat.mul_comm last]
        exact Nat.le_add_left _ _
      _ = k := heval
  · calc
      k = Nat.ofDigits 10 ds.dropLast + 10 ^ Nat.log 10 k * last := heval.symm
      _ < 10 ^ Nat.log 10 k + 10 ^ Nat.log 10 k * last := Nat.add_lt_add_right hsmall _
      _ = (last + 1) * 10 ^ Nat.log 10 k := by ring

theorem leading_eq_mod {k : ℕ} (hk : k ≠ 0) (hp : IsPal k) :
    leading k = k % 10 := by
  let ds := Nat.digits 10 k
  have hd : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk
  let last := ds.getLast hd
  have hsplit : ds.dropLast ++ [last] = ds := List.dropLast_concat_getLast hd
  have hrev : ds.reverse = last :: ds.dropLast.reverse := by
    rw [← hsplit, List.reverse_append]
    simp
  have hfirst : ds.head! = k % 10 := Nat.head!_digits (by decide)
  have hp' : ds.reverse = ds := hp
  unfold leading
  change ds.getLastD 0 = k % 10
  have hhead : ds.reverse.head! = last := by
    rw [hrev]
    rfl
  rw [hp', hfirst] at hhead
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hd]
  exact hhead.symm

private theorem pow_scale {e f : ℕ} (he : 3 * e ≤ f) (hf : f ≤ 3 * e + 2) :
    ∃ s ∈ ({1, 10, 100} : Finset ℕ), 10 ^ f = s * (10 ^ e) ^ 3 := by
  have hc : f = 3 * e ∨ f = 3 * e + 1 ∨ f = 3 * e + 2 := by omega
  rcases hc with rfl | rfl | rfl
  · refine ⟨1, by decide, ?_⟩
    rw [Nat.mul_comm 3 e, pow_mul, one_mul]
  · refine ⟨10, by decide, ?_⟩
    rw [Nat.mul_comm 3 e, pow_add, pow_mul]
    ring
  · refine ⟨100, by decide, ?_⟩
    rw [Nat.mul_comm 3 e, pow_add, pow_mul]
    ring

private theorem leading_scale_cases (d s : ℕ)
    (hd0 : 0 < d) (hd1 : d < 10) (hs : s ∈ ({1, 10, 100} : Finset ℕ))
    (h1 : d ^ 3 < (d ^ 3 % 10 + 1) * s)
    (h2 : d ^ 3 % 10 * s < (d + 1) ^ 3) :
    (d = 1 ∨ d = 2) ∧ s = 1 ∨ (d = 7 ∨ d = 9) ∧ s = 100 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> interval_cases d <;> norm_num at *

theorem leading_cases {k : ℕ} (hk : k ≠ 0) (hr : IsPal k) (hc : IsPal (k ^ 3)) :
    ((leading k = 1 ∨ leading k = 2) ∧ Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k) ∨
      ((leading k = 7 ∨ leading k = 9) ∧ Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k + 2) := by
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero _ hk
  let e := Nat.log 10 k
  let f := Nat.log 10 (k ^ 3)
  have he : 3 * e ≤ f := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 10) hk3).2
    rw [Nat.mul_comm 3 e, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 10 hk) 3
  have hf : f < 3 * e + 3 := by
    apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) hk3).2
    rw [show 3 * e + 3 = (e + 1) * 3 by omega, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 10) k) (by decide)
  obtain ⟨s, hs, hsf⟩ := pow_scale he (show f ≤ 3 * e + 2 by omega)
  obtain ⟨h0, h10, hkl, hkh⟩ := leading_bounds hk
  obtain ⟨_, _, hcl, hch⟩ := leading_bounds hk3
  have hlast : leading (k ^ 3) = leading k ^ 3 % 10 := by
    rw [leading_eq_mod hk3 hc, leading_eq_mod hk hr, Nat.pow_mod]
  change leading (k ^ 3) * 10 ^ f ≤ k ^ 3 at hcl
  change k ^ 3 < (leading (k ^ 3) + 1) * 10 ^ f at hch
  rw [hlast, hsf, ← Nat.mul_assoc] at hcl hch
  have hlo : (leading k * 10 ^ e) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hkl 3
  have hhi : k ^ 3 < ((leading k + 1) * 10 ^ e) ^ 3 := Nat.pow_lt_pow_left hkh (by decide)
  rw [mul_pow] at hlo hhi
  have h1 := Nat.lt_of_mul_lt_mul_right (hlo.trans_lt hch)
  have h2 := Nat.lt_of_mul_lt_mul_right (hcl.trans_lt hhi)
  rcases leading_scale_cases (leading k) s h0 h10 hs h1 h2 with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  · refine Or.inl ⟨hd, (Nat.pow_right_inj (by decide : 1 < 10)).mp ?_⟩
    change 10 ^ f = 10 ^ (3 * e)
    rw [Nat.mul_comm 3 e, pow_mul]
    simpa only [one_mul] using hsf
  · refine Or.inr ⟨hd, (Nat.pow_right_inj (by decide : 1 < 10)).mp ?_⟩
    change 10 ^ f = 10 ^ (3 * e + 2)
    rw [Nat.mul_comm 3 e, pow_add, pow_mul, hsf]
    ring

end OMA.S_oeis_a191355

namespace A191355

private def addPair (x y : ℤ × ℤ) : ℤ × ℤ := (x.1+y.1,x.2+y.2)

private def support : List (ℤ × ℤ) := [(0,0),(1,0),(-1,1),(0,1)]

private def forms : List (ℤ × ℤ) :=
  support.flatMap fun x => support.flatMap fun y => support.map fun z => addPair (addPair x y) z

private def eval (a span : ℤ) (p : ℤ × ℤ) : ℤ := p.1*a + p.2*span

/-- Count the ordered triples of support positions with the indicated sum. -/
def cubeHits (a span k : ℤ) : ℕ :=
  let digits := [0,a,span-a,span]
  (digits.flatMap fun x => digits.flatMap fun y => digits.map fun z => x+y+z).count k

private theorem eval_hits (a span k : ℤ) : cubeHits a span k = (forms.map (eval a span)).count k := by
  have hsupport : ([0,a,span-a,span] : List ℤ) = support.map (eval a span) := by
    simp [support,eval]
    ring
  have hadd (p q : ℤ × ℤ) : eval a span (addPair p q) = eval a span p + eval a span q := by
    simp [eval,addPair]
    ring
  unfold cubeHits forms
  rw [hsupport]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,hadd]


private theorem count_transfer {α β γ : Type} [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]
    (l : List α) (f : α → β) (g : α → γ) (x : α)
    (same : ∀ y ∈ l, f y = f x ↔ g y = g x) :
    (l.map f).count (f x) = (l.map g).count (g x) := by
  simp only [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro y hy
  simpa only [Function.comp_apply,beq_iff_eq] using same y hy

private def distinctForms : List (ℤ × ℤ) := [(0,0), (1,0), (2,0), (3,0), (-1,1), (-2,2), (-3,3), (0,1), (1,1), (2,1), (-1,2), (-2,3), (0,2), (1,2), (-1,3), (0,3)]

private theorem distinctForms_mem (x : ℤ × ℤ) : x ∈ distinctForms ↔ x ∈ forms := by
  have h : forms.dedup = distinctForms := by decide +kernel
  rw [← h]
  simp

set_option maxHeartbeats 12000000 in
private theorem genericDistinct {a span : ℤ} (ha : 0 < a) (hspan : 2*a < span)
    (h4 : span ≠ 4*a) (h3 : span ≠ 3*a) (h5 : 2*span ≠ 5*a)
    {p q : ℤ × ℤ} (hp : p ∈ forms) (hq : q ∈ forms)
    (he : eval a span p = eval a span q) : p = q := by
  rw [← distinctForms_mem] at hp hq
  simp only [distinctForms, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eval] at he ⊢ <;> omega

private theorem scaled_eval {a span p q : ℤ} (h : q*a = p*span) (x : ℤ × ℤ) :
    q * eval a span x = span * eval p q x := by
  unfold eval
  linear_combination x.1 * h

private theorem ratioCounts {a span p q : ℤ} (hs : 0 < span) (hq : 0 < q)
    (h : q*a = p*span) (x : ℤ × ℤ) :
    (forms.map (eval a span)).count (eval a span x) =
    (forms.map (eval p q)).count (eval p q x) := by
  apply count_transfer
  intro y _
  constructor
  · intro he
    apply (mul_left_cancel₀ hs.ne')
    rw [← scaled_eval h, ← scaled_eval h, he]
  · intro he
    apply (mul_left_cancel₀ hq.ne')
    rw [scaled_eval h, scaled_eval h, he]

private theorem genericBound (p : ℤ × ℤ) (hp : p ∈ forms) : forms.count p < 10 := by
  have h : ∀ q ∈ forms, forms.count q < 10 := by decide +kernel
  exact h p hp

private theorem bound14 (k : ℤ) : (forms.map (eval 1 4)).count k < 10 := by
  by_cases hk : k ∈ forms.map (eval 1 4)
  · have closed : ∀ j ∈ forms.map (eval 1 4), (forms.map (eval 1 4)).count j < 10 := by
      decide +kernel
    exact closed k hk
  · rw [List.count_eq_zero_of_not_mem hk]
    decide

private theorem bound25 (k : ℤ) : (forms.map (eval 2 5)).count k < 10 := by
  by_cases hk : k ∈ forms.map (eval 2 5)
  · have closed : ∀ j ∈ forms.map (eval 2 5), (forms.map (eval 2 5)).count j < 10 := by
      decide +kernel
    exact closed k hk
  · rw [List.count_eq_zero_of_not_mem hk]
    decide

theorem fourOnes_noCarry_iff {a span : ℤ} (ha : 0 < a) (hs : 2*a < span) :
    (∀ k, cubeHits a span k < 10) ↔ span ≠ 3*a := by
  have hspan : 0 < span := by omega
  constructor
  · intro hall h
    have hc := hall (eval a span (1,1))
    rw [eval_hits, ratioCounts hspan (by decide : (0:ℤ)<3) (by omega : 3*a=1*span)] at hc
    have bad : (forms.map (eval 1 3)).count (eval 1 3 (1,1)) = 12 := by decide +kernel
    omega
  · intro hc k
    rw [eval_hits]
    by_cases hk : k ∈ forms.map (eval a span)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
      by_cases h4 : span = 4*a
      · rw [ratioCounts hspan (by decide : (0:ℤ)<4) (by omega : 4*a=1*span)]
        exact bound14 _
      by_cases h5 : 2*span = 5*a
      · rw [ratioCounts hspan (by decide : (0:ℤ)<5) (by omega : 5*a=2*span)]
        exact bound25 _
      have hcount : (forms.map (eval a span)).count (eval a span p) = forms.count p := by
        apply count_transfer forms (eval a span) id p
        intro q hq
        exact ⟨genericDistinct ha hs h4 hc h5 hq hp,fun h => congrArg (eval a span) h⟩
      rw [hcount]
      exact genericBound p hp
    · rw [List.count_eq_zero_of_not_mem hk]
      decide

end A191355

namespace A191355

private theorem edgeValue (m : List ℕ) (d : ℕ) :
    Nat.ofDigits 10 (d :: (m ++ [d])) =
      d + 10 * (Nat.ofDigits 10 m + 10 ^ m.length * d) := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton]

private theorem edgeValueSplit (m : List ℕ) (d : ℕ) :
    Nat.ofDigits 10 (d :: (m ++ [d])) =
      Nat.ofDigits 10 (d :: m) + 10 ^ (m.length + 1) * d := by
  rw [← List.cons_append, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_cons]

/-- A palindromic list of nonnegative raw coefficients whose value has palindromic digits
of the same length already consists of the actual digits. -/
theorem eq_digits_of_palindrome {raw digits : List ℕ}
    (hr : raw.Palindrome) (hd : digits.Palindrome)
    (hlen : raw.length = digits.length) (hvalue : Nat.ofDigits 10 raw = Nat.ofDigits 10 digits)
    (hbound : ∀ d ∈ digits, d < 10) : raw = digits := by
  induction hr generalizing digits with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | singleton r =>
    cases hd with
    | nil => simp at hlen
    | singleton d =>
      simpa only [Nat.ofDigits_singleton, List.cons.injEq, and_true] using hvalue
    | cons_concat d inner =>
      simp at hlen
  | @cons_concat r m hm ih =>
    cases hd with
    | nil => simp at hlen
    | singleton d => simp at hlen
    | @cons_concat d l hl =>
      have hlen' : m.length = l.length := by simpa using hlen
      have hbound' : ∀ e ∈ l, e < 10 := by
        intro e he
        apply hbound e
        simp [he]
      have hd10 : d < 10 := hbound d (by simp)
      have hmod : r % 10 = d := by
        have h := congrArg (· % 10) hvalue
        rw [edgeValue, edgeValue] at h
        simpa [Nat.mod_eq_of_lt hd10] using h
      have hup : Nat.ofDigits 10 (d :: (l ++ [d])) < 10 ^ (l.length + 1) * (d + 1) := by
        rw [edgeValueSplit, Nat.mul_add, Nat.mul_one]
        have hv : Nat.ofDigits 10 (d :: l) < 10 ^ (l.length + 1) := by
          exact Nat.ofDigits_lt_base_pow_length (by decide) (by
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hd10
            · exact hbound' e he)
        omega
      have heq : r = d := by
        have hlow : d ≤ r := hmod ▸ Nat.mod_le r 10
        by_contra! hneq
        have hmul : 10 ^ (l.length + 1) * (d + 1) ≤ 10 ^ (l.length + 1) * r :=
          Nat.mul_le_mul_left _ (by omega)
        have hv : 10 ^ (l.length + 1) * r ≤ Nat.ofDigits 10 (r :: (m ++ [r])) := by
          rw [edgeValueSplit, hlen']
          exact Nat.le_add_left _ _
        exact (hmul.trans (hv.trans_eq hvalue)).not_gt hup
      subst r
      have hinner : Nat.ofDigits 10 m = Nat.ofDigits 10 l := by
        rw [edgeValue, edgeValue, hlen'] at hvalue
        omega
      rw [ih hl hlen' hinner hbound']

end A191355

open Polynomial

namespace OMA.S_oeis_a191355

private theorem coeff_digit_list (ds : List ℕ) (i : ℕ) :
    (Nat.ofDigits (X : ℕ[X]) ds).coeff i = ds[i]?.getD 0 := by
  induction ds generalizing i with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    cases i with
    | zero => simp [Nat.ofDigits, Polynomial.coeff_add]
    | succ n => simp [Nat.ofDigits, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih]

private theorem eval_digit_list (ds : List ℕ) :
    (Nat.ofDigits (X : ℕ[X]) ds).eval 10 = Nat.ofDigits 10 ds := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih => simp [Nat.ofDigits, ih]

/-- The polynomial of the decimal digits of the root, with units at degree zero. -/
noncomputable def digitPolynomial (k : ℕ) : ℕ[X] := Nat.ofDigits X (Nat.digits 10 k)

theorem digitPolynomial_degree {k : ℕ} (hk : k ≠ 0) :
    (digitPolynomial k).natDegree = Nat.log 10 k := by
  have hlen := Nat.length_digits 10 k (by decide) hk
  have hidx : Nat.log 10 k < (Nat.digits 10 k).length := by omega
  have hnon : (Nat.digits 10 k)[Nat.log 10 k] ≠ 0 := by
    have he : Nat.log 10 k = (Nat.digits 10 k).length - 1 := by omega
    have hlast : (Nat.digits 10 k)[Nat.log 10 k]? =
        some ((Nat.digits 10 k).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hk)) := by
      rw [he, ← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast]
    rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hlast
    rw [hlast]
    exact Nat.getLast_digit_ne_zero 10 hk
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    unfold digitPolynomial
    rw [coeff_digit_list, List.getElem?_eq_none (by omega), Option.getD_none]
  · apply le_natDegree_of_ne_zero
    unfold digitPolynomial
    rw [coeff_digit_list, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact hnon

theorem digitPolynomial_reverse {k : ℕ} (hk : k ≠ 0) (hp : IsPal k) :
    (digitPolynomial k).reverse = digitPolynomial k := by
  ext i
  rw [coeff_reverse, digitPolynomial_degree hk]
  by_cases hi : i ≤ Nat.log 10 k
  · rw [revAt_le hi]
    unfold digitPolynomial
    rw [coeff_digit_list, coeff_digit_list]
    have hlen := Nat.length_digits 10 k (by decide) hk
    rw [List.getElem?_eq_getElem (by omega : Nat.log 10 k - i < (Nat.digits 10 k).length),
      List.getElem?_eq_getElem (by omega : i < (Nat.digits 10 k).length)]
    have he := congrArg (fun ds : List ℕ => ds[i]?) hp
    rw [List.getElem?_reverse (by omega),
      show (Nat.digits 10 k).length - 1 - i = Nat.log 10 k - i by omega] at he
    simp only [List.getElem?_eq_getElem (show i < (Nat.digits 10 k).length by omega),
      List.getElem?_eq_getElem (show Nat.log 10 k - i < (Nat.digits 10 k).length by omega),
      Option.some.injEq] at he
    simpa only [Option.getD_some] using he
  · rw [revAt_eq_self_of_lt (by omega)]

private def rawDigits (p : ℕ[X]) : List ℕ :=
  List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)

private theorem poly_rawDigits (p : ℕ[X]) :
    Nat.ofDigits (X : ℕ[X]) (rawDigits p) = p := by
  ext i
  rw [coeff_digit_list]
  by_cases hi : i < p.natDegree + 1
  · simp only [rawDigits, List.getElem?_ofFn, dif_pos hi, Option.getD_some]
  · rw [show (rawDigits p)[i]? = none by simp only [rawDigits, List.getElem?_ofFn, dif_neg hi],
      Option.getD_none, coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem rawDigits_palindrome {p : ℕ[X]} (hp : p.reverse = p) :
    (rawDigits p).Palindrome := by
  apply List.Palindrome.of_reverse_eq
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i ≤ p.natDegree := by simpa [rawDigits, Nat.lt_succ_iff] using h2
    simp only [List.getElem_reverse, rawDigits, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]
    have hc := congrArg (fun q : ℕ[X] => q.coeff i) hp
    rwa [coeff_reverse, revAt_le hi] at hc

/-- Without a change in decimal length, a palindromic cube has no carries. -/
theorem cube_coeff_lt_ten {k : ℕ} (hk : k ≠ 0) (hp : IsPal k) (hc : IsPal (k ^ 3))
    (hlen : Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k) (i : ℕ) :
    ((digitPolynomial k) ^ 3).coeff i < 10 := by
  let p := (digitPolynomial k) ^ 3
  have hpr : p.reverse = p := by
    simp [p, pow_succ, digitPolynomial_reverse hk hp]
  have hplen : (rawDigits p).length = (Nat.digits 10 (k ^ 3)).length := by
    simp [rawDigits, p, Polynomial.natDegree_pow, digitPolynomial_degree hk,
      Nat.length_digits 10 (k ^ 3) (by decide) (pow_ne_zero _ hk), hlen]
  have hval : Nat.ofDigits 10 (rawDigits p) = Nat.ofDigits 10 (Nat.digits 10 (k ^ 3)) := by
    rw [← eval_digit_list, poly_rawDigits, Nat.ofDigits_digits]
    simp [p, digitPolynomial, eval_digit_list, Nat.ofDigits_digits]
  have hraw := A191355.eq_digits_of_palindrome (rawDigits_palindrome hpr)
    (List.Palindrome.of_reverse_eq hc) hplen hval (fun _ h => Nat.digits_lt_base (by decide) h)
  by_cases hi : i < p.natDegree + 1
  · have hm : p.coeff i ∈ rawDigits p := by
      apply List.mem_ofFn.mpr
      exact ⟨⟨i, hi⟩, rfl⟩
    rw [hraw] at hm
    exact Nat.digits_lt_base (by decide) hm
  · change p.coeff i < 10
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    decide

private theorem single_mul_coeff (p q : ℕ[X]) (i j : ℕ) :
    p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [coeff_mul]
  have hm : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun v : ℕ × ℕ => p.coeff v.1 * q.coeff v.2)
    (fun _ _ => Nat.zero_le _) hm

private theorem pair_mul_coeff (p q : ℕ[X]) {i j u v : ℕ}
    (hi : i + j = u + v) (hne : (i, j) ≠ (u, v)) :
    p.coeff i * q.coeff j + p.coeff u * q.coeff v ≤ (p * q).coeff (i + j) := by
  rw [coeff_mul]
  have hsub : ({(i, j), (u, v)} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal (i + j) := by
    simp [Finset.insert_subset_iff, Finset.HasAntidiagonal.mem_antidiagonal, hi]
  simpa only [Finset.sum_pair hne] using
    (Finset.sum_le_sum_of_subset (f := fun w : ℕ × ℕ => p.coeff w.1 * q.coeff w.2) hsub)

private theorem triple_coeff_bound (p : ℕ[X]) (i j k : ℕ) :
    p.coeff i * p.coeff j * p.coeff k ≤ (p ^ 3).coeff (i + j + k) := by
  rw [pow_succ, pow_two]
  exact (Nat.mul_le_mul_right _ (single_mul_coeff p p i j)).trans
    (single_mul_coeff (p * p) p (i + j) k)

private theorem same_coeff_twice_bound (p : ℕ[X]) {i j : ℕ} (hne : i ≠ j) :
    3 * p.coeff i * p.coeff j ^ 2 ≤ (p ^ 3).coeff (i + j + j) := by
  have hmix : 2 * p.coeff i * p.coeff j ≤ (p * p).coeff (i + j) := by
    have hh := pair_mul_coeff p p (Nat.add_comm i j) (show (i, j) ≠ (j, i) by simp [hne])
    convert hh using 1
    ring
  have hpair : (p * p).coeff (i + j) * p.coeff j + (p * p).coeff (j + j) * p.coeff i ≤
      ((p * p) * p).coeff (i + j + j) :=
    pair_mul_coeff (p * p) p (by omega) (by simp [hne.symm])
  have hdouble : p.coeff j * p.coeff j ≤ (p * p).coeff (j + j) := single_mul_coeff p p j j
  rw [pow_succ p 2, pow_two p]
  calc
    3 * p.coeff i * p.coeff j ^ 2 =
      (2 * p.coeff i * p.coeff j) * p.coeff j + (p.coeff j * p.coeff j) * p.coeff i := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.mul_le_mul_right _ hmix) (Nat.mul_le_mul_right _ hdouble)).trans hpair

/-- In the equal-length case, all root digits are at most two. -/
theorem cube_digit_lt_three {k : ℕ} (hk : k ≠ 0) (hp : IsPal k) (hc : IsPal (k ^ 3))
    (hlen : Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k) {d : ℕ} (hd : d ∈ Nat.digits 10 k) :
    d < 3 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hcoeff : (digitPolynomial k).coeff i = (Nat.digits 10 k)[i] := by
    simp [digitPolynomial, coeff_digit_list, List.getElem?_eq_getElem hi]
  have hlo := triple_coeff_bound (digitPolynomial k) i i i
  have hhi := cube_coeff_lt_ten hk hp hc hlen (i + i + i)
  by_contra! hbad
  have hb := Nat.pow_le_pow_left hbad 3
  rw [hcoeff] at hlo
  have hm : (Nat.digits 10 k)[i] ^ 3 ≤ ((digitPolynomial k) ^ 3).coeff (i + i + i) := by
    rw [pow_succ _ 2, pow_two]
    exact hlo
  have h27 : 27 ≤ ((digitPolynomial k) ^ 3).coeff (i + i + i) := hb.trans hm
  omega

private theorem middle_two_bound {p : ℕ[X]} {i span : ℕ} (hs : span = i + i)
    (hi : 0 < i) (hc : p.coeff i = 2) (h0 : 0 < p.coeff 0) (hspan : 0 < p.coeff span) :
    12 ≤ (p ^ 3).coeff (i + i + i) := by
  have hm : p.coeff i * p.coeff span + p.coeff span * p.coeff i ≤ (p * p).coeff (i + span) :=
    pair_mul_coeff p p (Nat.add_comm i span) (by simp; omega)
  have h4 : 4 ≤ (p * p).coeff (i + span) := by
    rw [hc] at hm
    omega
  have hdouble : 4 ≤ (p * p).coeff (i + i) := by
    simpa [hc] using single_mul_coeff p p i i
  have hsum : (p * p).coeff (i + i) * p.coeff i + (p * p).coeff (i + span) * p.coeff 0 ≤
      ((p * p) * p).coeff (i + i + i) :=
    pair_mul_coeff (p * p) p (by omega) (by simp; omega)
  rw [pow_succ p 2, pow_two p]
  exact (Nat.add_le_add (Nat.mul_le_mul hdouble (show 2 ≤ p.coeff i by omega))
    (Nat.mul_le_mul h4 (show 1 ≤ p.coeff 0 by omega))).trans hsum

/-- Every multidigit root in the equal-length case is binary. -/
theorem cube_digits_binary {k : ℕ} (hk : k ≠ 0) (hp : IsPal k) (hc : IsPal (k ^ 3))
    (hspan : 0 < Nat.log 10 k) (hlen : Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k)
    {d : ℕ} (hd : d ∈ Nat.digits 10 k) : d = 0 ∨ d = 1 := by
  have h3 := cube_digit_lt_three hk hp hc hlen hd
  by_contra! hbad
  have hd2 : d = 2 := by omega
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  let p := digitPolynomial k
  let span := Nat.log 10 k
  have hlen' := Nat.length_digits 10 k (by decide) hk
  have his : i ≤ span := by omega
  have hi2 : p.coeff i = 2 := by
    simpa [p, digitPolynomial, coeff_digit_list, List.getElem?_eq_getElem hi] using hd2
  have hrev := digitPolynomial_reverse hk hp
  have hsym : p.coeff (span - i) = p.coeff i := by
    have he := congrArg (fun q : ℕ[X] => q.coeff i) hrev
    rwa [coeff_reverse, digitPolynomial_degree hk, revAt_le his] at he
  by_cases he : span - i = i
  · have hp0 : p ≠ 0 := by
      intro hz
      simp [hz] at hi2
    have hlpos : 0 < p.leadingCoeff := Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp0)
    have hzero : p.coeff 0 = p.leadingCoeff := by
      rw [← coeff_zero_reverse, hrev]
    have hlead : p.coeff span = p.leadingCoeff := by
      rw [leadingCoeff, digitPolynomial_degree hk]
    have hb := middle_two_bound (show span = i + i by omega) (by omega) hi2
      (hzero ▸ hlpos) (hlead ▸ hlpos)
    have hup := cube_coeff_lt_ten hk hp hc hlen (i + i + i)
    exact (show 12 ≤ ((digitPolynomial k) ^ 3).coeff (i + i + i) from hb).not_gt (by omega)
  · have hb := same_coeff_twice_bound p he
    rw [hsym, hi2] at hb
    have hup := cube_coeff_lt_ten hk hp hc hlen (span - i + i + i)
    exact (show 24 ≤ ((digitPolynomial k) ^ 3).coeff (span - i + i + i) from hb).not_gt (by omega)

@[simp] theorem eval_digitPolynomial (k : ℕ) : (digitPolynomial k).eval 10 = k := by
  rw [digitPolynomial, eval_digit_list, Nat.ofDigits_digits]

private theorem digits_eval_of_small_coeff {p : ℕ[X]} (hp : p ≠ 0)
    (hbound : ∀ i, p.coeff i < 10) : Nat.digits 10 (p.eval 10) = rawDigits p := by
  have hval : Nat.ofDigits 10 (rawDigits p) = p.eval 10 := by
    rw [← eval_digit_list, poly_rawDigits]
  rw [← hval]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact hbound i
  · intro hn
    have hlen : (rawDigits p).length = p.natDegree + 1 := by simp [rawDigits]
    have hl : (rawDigits p).getLast? = some (p.coeff p.natDegree) := by
      rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel]
      simp only [rawDigits, List.getElem?_ofFn, dif_pos (Nat.lt_succ_self _)]
    rw [List.getLast?_eq_some_getLast hn, Option.some.injEq] at hl
    rw [hl, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hp

theorem digitPolynomial_eval_of_small_coeff {p : ℕ[X]} (hp : p ≠ 0)
    (hbound : ∀ i, p.coeff i < 10) : digitPolynomial (p.eval 10) = p := by
  rw [digitPolynomial, digits_eval_of_small_coeff hp hbound, poly_rawDigits]

theorem isPal_eval_of_small_coeff {p : ℕ[X]} (hp : p ≠ 0) (hrev : p.reverse = p)
    (hbound : ∀ i, p.coeff i < 10) : IsPal (p.eval 10) := by
  unfold IsPal
  rw [digits_eval_of_small_coeff hp hbound]
  exact (rawDigits_palindrome hrev).reverse_eq

theorem cube_pal_of_coeff_lt_ten {k : ℕ} (hk : k ≠ 0) (hp : IsPal k)
    (hbound : ∀ i, ((digitPolynomial k) ^ 3).coeff i < 10) :
    IsPal (k ^ 3) ∧ Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k := by
  let p := (digitPolynomial k) ^ 3
  have hpr : p.reverse = p := by
    simp [p, pow_succ, digitPolynomial_reverse hk hp]
  have evalp : p.eval 10 = k ^ 3 := by simp [p]
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at evalp
    exact (pow_ne_zero 3 hk) evalp.symm
  refine ⟨?_, ?_⟩
  · rw [← evalp]
    exact isPal_eval_of_small_coeff hp0 hpr hbound
  · rw [← evalp]
    have hn : p.eval 10 ≠ 0 := by rw [evalp]; exact pow_ne_zero 3 hk
    have he := digitPolynomial_degree hn
    rw [digitPolynomial_eval_of_small_coeff hp0 hbound] at he
    rw [← he]
    simp [p, Polynomial.natDegree_pow, digitPolynomial_degree hk]

theorem digitPolynomial_coeff_binary {k : ℕ} (hk : k ≠ 0) (hp : IsPal k) (hc : IsPal (k ^ 3))
    (hspan : 0 < Nat.log 10 k) (hlen : Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k) (i : ℕ) :
    (digitPolynomial k).coeff i ≤ 1 := by
  rw [digitPolynomial, coeff_digit_list]
  by_cases hi : i < (Nat.digits 10 k).length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    rcases cube_digits_binary hk hp hc hspan hlen (List.getElem_mem hi) with h | h
    · simp [h]
    · simp [h]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    decide

private theorem bounded_mul_sum (p q : ℕ[X]) {exponent : ℕ} (indices : Finset ℕ)
    (weight : ℕ → ℕ) (hin : ∀ j ∈ indices, j ≤ exponent)
    (hweight : ∀ j ∈ indices, weight j ≤ p.coeff (exponent - j) * q.coeff j) :
    ∑ j ∈ indices, weight j ≤ (p * q).coeff exponent := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    ∑ j ∈ indices, weight j ≤ ∑ j ∈ indices, q.coeff j * p.coeff (exponent - j) :=
      Finset.sum_le_sum fun j hj => by simpa [Nat.mul_comm] using hweight j hj
    _ ≤ _ := Finset.sum_le_sum_of_subset fun j hj => Finset.mem_range.mpr (by
      have := hin j hj
      omega)

private theorem reflected_pairs_bound (p : ℕ[X]) {span a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbs : b < span) (hsum : a + b = span)
    (hc : 0 < c) (hcs : c < span) (hca : c ≠ a) (hcb : c ≠ b)
    (hp0 : 0 < p.coeff 0) (hps : 0 < p.coeff span)
    (hpa : 0 < p.coeff a) (hpb : 0 < p.coeff b) (hpc : 0 < p.coeff c) :
    12 ≤ (p ^ 3).coeff (span + c) := by
  let indices : Finset ℕ := {span, b, a, 0}
  have hcard : indices.card = 4 := by
    unfold indices
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hcn : c ∉ indices := by
    simp [indices, hca, hcb, hc.ne', hcs.ne]
  have hpos : ∀ j ∈ indices, 0 < p.coeff j := by
    intro j hj
    simp only [indices, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hps
    · exact hpb
    · exact hpa
    · exact hp0
  have hmirror : ∀ j ∈ indices, j ≤ span ∧ span - j ∈ indices := by
    intro j hj
    simp only [indices, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, Or.inr (Or.inr (Or.inr (by omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
  have hfour : 4 ≤ (p * p).coeff span := by
    have hbound := bounded_mul_sum p p indices (fun _ => 1) (fun j hj => (hmirror j hj).1)
      (fun j hj => Nat.mul_pos (hpos _ (hmirror j hj).2) (hpos j hj))
    simpa [Finset.sum_const, hcard] using hbound
  have htwo : ∀ j ∈ indices, 2 ≤ (p * p).coeff (span + c - j) := by
    intro j hj
    obtain ⟨hjspan, hjm⟩ := hmirror j hj
    have hne : span - j ≠ c := fun he => hcn (he ▸ hjm)
    have hpj := hpos _ hjm
    have hpair := pair_mul_coeff p p (Nat.add_comm (span - j) c)
      (show (span - j, c) ≠ (c, span - j) by simp [hne])
    rw [show span - j + c = span + c - j by omega] at hpair
    exact (Nat.add_le_add (Nat.mul_pos hpj hpc) (Nat.mul_pos hpc hpj)).trans hpair
  rw [pow_succ p 2, pow_two p]
  have hbound := bounded_mul_sum (p * p) p (insert c indices)
    (fun j => if j = c then 4 else 2) (exponent := span + c)
    (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · omega
      · have := (hmirror j hj).1
        omega)
    (by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | hj
      · subst j
        simpa using
          (Nat.mul_le_mul hfour (show 1 ≤ p.coeff c from hpc))
      · rw [if_neg (show j ≠ c from fun h => hcn (h ▸ hj))]
        exact (by simpa using Nat.mul_le_mul (htwo j hj) (hpos j hj)))
  rw [Finset.sum_insert hcn, if_pos rfl] at hbound
  have hconst : (∑ j ∈ indices, if j = c then 4 else 2) = 8 := by
    calc
      _ = ∑ _j ∈ indices, (2 : ℕ) := Finset.sum_congr rfl (fun j hj =>
        if_neg (fun h : j = c => hcn (h ▸ hj)))
      _ = 8 := by simp [Finset.sum_const, hcard]
  rw [hconst] at hbound
  exact hbound

/-- A palindromic polynomial with a carry-free cube has at most four nonzero coefficients. -/
theorem carry_free_support_card {p : ℕ[X]} (hrev : p.reverse = p)
    (hcarry : ∀ i, (p ^ 3).coeff i < 10) : p.support.card ≤ 4 := by
  by_contra! hlarge
  let span := p.natDegree
  have hdeg : ∀ i ∈ p.support, i ≤ span :=
    fun _ hi => le_natDegree_of_ne_zero (mem_support_iff.mp hi)
  have hpos : ∀ i ∈ p.support, 0 < p.coeff i :=
    fun _ hi => Nat.pos_of_ne_zero (mem_support_iff.mp hi)
  have hsym : ∀ i ∈ p.support, span - i ∈ p.support := by
    intro i hi
    have hc := congrArg (fun f : ℕ[X] => f.coeff i) hrev
    rw [coeff_reverse, revAt_le (hdeg i hi)] at hc
    exact mem_support_iff.mpr (by simpa only [hc] using mem_support_iff.mp hi)
  obtain ⟨x, hx, hex⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, span, span / 2} : Finset ℕ).card < p.support.card from
      lt_of_le_of_lt Finset.card_le_three (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hex
  have hxd := hdeg x hx
  have hxn : span - x ≠ x := by omega
  let a := min x (span - x)
  let b := max x (span - x)
  have ha : a ∈ p.support := by
    rcases le_total x (span - x) with h | h
    · simpa [a, min_eq_left h] using hx
    · simpa [a, min_eq_right h] using hsym x hx
  have hb : b ∈ p.support := by
    rcases le_total x (span - x) with h | h
    · simpa [b, max_eq_right h] using hsym x hx
    · simpa [b, max_eq_left h] using hx
  have hab : a + b = span := by
    dsimp [a, b]
    omega
  have hal : 0 < a := by dsimp [a]; omega
  have hbm : b < span := by dsimp [b]; omega
  have hab' : a < b := by dsimp [a, b]; omega
  obtain ⟨c, hc, hnc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, span, a, b} : Finset ℕ).card < p.support.card from
      lt_of_le_of_lt
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_three)) hlarge)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnc
  have hcd := hdeg c hc
  have hp : p ≠ 0 := by
    intro he
    simp [he] at hx
  have hps : 0 < p.coeff span := Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp)
  have hp0 : 0 < p.coeff 0 := by
    rw [← hrev, coeff_zero_reverse]
    exact hps
  have hlower := reflected_pairs_bound p hal hab' hbm hab (by omega) (by omega)
    hnc.2.2.1 hnc.2.2.2 hp0 hps (hpos a ha) (hpos b hb) (hpos c hc)
  have hupper := hcarry (span + c)
  omega

theorem carry_free_root_support_card {k : ℕ} (hk : k ≠ 0) (hp : IsPal k)
    (hc : IsPal (k ^ 3)) (hlen : Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k) :
    (digitPolynomial k).support.card ≤ 4 :=
  carry_free_support_card (digitPolynomial_reverse hk hp) (cube_coeff_lt_ten hk hp hc hlen)

end OMA.S_oeis_a191355

open Polynomial

namespace A191355

/-- The polynomial with one summand for each supplied support position. -/
noncomputable def positionPolynomial (xs : List ℕ) : ℕ[X] :=
  (xs.map fun i => X ^ i).sum

private theorem positionPolynomial_append (xs ys : List ℕ) :
    positionPolynomial (xs ++ ys) = positionPolynomial xs + positionPolynomial ys := by
  simp [positionPolynomial, List.sum_append]

theorem coeff_positionPolynomial (xs : List ℕ) (i : ℕ) :
    (positionPolynomial xs).coeff i = xs.count i := by
  induction xs with
  | nil => simp [positionPolynomial]
  | cons a xs ih =>
    change ((X : ℕ[X]) ^ a + positionPolynomial xs).coeff i = (a :: xs).count i
    rw [coeff_add, coeff_X_pow, ih, List.count_cons]
    by_cases h : i = a
    · subst a
      simp [Nat.add_comm]
    · simp [h, Ne.symm h]

private theorem positionPolynomial_shift (xs : List ℕ) (a : ℕ) :
    positionPolynomial (xs.map fun x => a + x) = X ^ a * positionPolynomial xs := by
  induction xs with
  | nil => simp [positionPolynomial]
  | cons b xs ih =>
    change (X : ℕ[X]) ^ (a + b) + positionPolynomial (xs.map fun x => a + x) =
      X ^ a * (X ^ b + positionPolynomial xs)
    rw [pow_add, ih, mul_add]

private theorem positionPolynomial_flatMap (xs ys : List ℕ) :
    positionPolynomial (xs.flatMap fun x => ys.map fun y => x + y) =
      positionPolynomial xs * positionPolynomial ys := by
  induction xs with
  | nil => simp [positionPolynomial]
  | cons a xs ih =>
    rw [List.flatMap_cons, positionPolynomial_append, positionPolynomial_shift, ih]
    change _ = ((X : ℕ[X]) ^ a + positionPolynomial xs) * positionPolynomial ys
    rw [add_mul]

private def tripleSums {α : Type} [Add α] (xs : List α) : List α :=
  xs.flatMap fun x => xs.flatMap fun y => xs.map fun z => x + y + z

private theorem map_tripleSums {α β : Type} [Add α] [Add β] (xs : List α)
    (f : α → β) (h : ∀ x y, f (x + y) = f x + f y) :
    (tripleSums xs).map f = tripleSums (xs.map f) := by
  simp only [tripleSums, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, h]

private theorem coeff_positionCube (xs : List ℕ) (i : ℕ) :
    ((positionPolynomial xs) ^ 3).coeff i = (tripleSums xs).count i := by
  let pairs := xs.flatMap fun x => xs.map fun y => x + y
  have htriple : tripleSums xs = pairs.flatMap fun x => xs.map fun y => x + y := by
    simp only [pairs, tripleSums, List.flatMap_assoc, List.flatMap_map]
  rw [htriple, ← coeff_positionPolynomial, positionPolynomial_flatMap]
  unfold pairs
  rw [positionPolynomial_flatMap, pow_succ (positionPolynomial xs) 2, pow_two]

private theorem count_tripleScaled (xs : List ℕ) {scale : ℕ} (hs : 0 < scale)
    (hxs : ∀ i, (tripleSums xs).count i < 10) (i : ℕ) :
    (tripleSums (xs.map fun x => scale * x)).count i < 10 := by
  rw [← map_tripleSums xs _ (fun x y => Nat.mul_add scale x y)]
  by_cases hi : i ∈ (tripleSums xs).map (fun x => scale * x)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [List.count_map_of_injective _ _ (fun x y h => Nat.eq_of_mul_eq_mul_left hs h)]
    exact hxs _
  · rw [List.count_eq_zero_of_not_mem hi]
    decide

private theorem baseThreeHits (i : ℕ) : (tripleSums [0, 1, 2]).count i < 10 := by
  by_cases hi : i ∈ tripleSums ([0, 1, 2] : List ℕ)
  · have h : ∀ j ∈ tripleSums ([0, 1, 2] : List ℕ), (tripleSums [0, 1, 2]).count j < 10 := by
      decide +kernel
    exact h i hi
  · rw [List.count_eq_zero_of_not_mem hi]
    decide

theorem two_position_cube_small {span : ℕ} (hs : 0 < span) (i : ℕ) :
    ((positionPolynomial [0, span]) ^ 3).coeff i < 10 := by
  have hbase (j : ℕ) : (tripleSums [0, 1]).count j < 10 := by
    have hle := List.count_le_length (a := j) (l := tripleSums ([0, 1] : List ℕ))
    have hlen : (tripleSums ([0, 1] : List ℕ)).length = 8 := by decide
    omega
  rw [coeff_positionCube]
  simpa using count_tripleScaled [0, 1] hs hbase i

theorem three_position_cube_small {a : ℕ} (ha : 0 < a) (i : ℕ) :
    ((positionPolynomial [0, a, 2 * a]) ^ 3).coeff i < 10 := by
  rw [coeff_positionCube]
  simpa [Nat.mul_comm a 2] using count_tripleScaled [0, 1, 2] ha baseThreeHits i

theorem four_position_cube_small_iff {a span : ℕ} (ha : 0 < a) (hspan : 2 * a < span) :
    (∀ i, ((positionPolynomial [0, a, span - a, span]) ^ 3).coeff i < 10) ↔ span ≠ 3 * a := by
  let xs : List ℕ := [0, a, span - a, span]
  have hcast : xs.map Int.ofNat = ([0, (a : ℤ), (span : ℤ) - a, (span : ℤ)] : List ℤ) := by
    simp [xs, Int.ofNat_sub (show a ≤ span by omega)]
  have hlist (i : ℤ) : cubeHits a span i = ((tripleSums xs).map Int.ofNat).count i := by
    rw [map_tripleSums xs Int.ofNat (fun x y => (Nat.cast_add x y : ((x + y : ℕ) : ℤ) = (x : ℤ) + (y : ℤ))), hcast]
    rfl
  have hcount (i : ℕ) : cubeHits a span (Int.ofNat i) = ((positionPolynomial xs) ^ 3).coeff i := by
    rw [hlist, coeff_positionCube, List.count_map_of_injective _ _
      (fun x y h => Int.ofNat.inj h)]
  have hfour := fourOnes_noCarry_iff (show (0 : ℤ) < a by omega)
    (show 2 * (a : ℤ) < span by omega)
  constructor
  · intro hsmall he
    apply hfour.mp _ (by exact_mod_cast he)
    intro i
    by_cases hi : i ∈ (tripleSums xs).map Int.ofNat
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      rw [hcount]
      exact hsmall j
    · rw [hlist, List.count_eq_zero_of_not_mem hi]
      decide
  · intro hsmall i
    rw [← hcount]
    exact hfour.mpr (by exact_mod_cast hsmall) i

end A191355

namespace A191355

/-- A reflection-invariant digit support of size at most four contains the endpoints
and either no interior positions, the center, or one reflected pair. -/
theorem symmetric_support_shapes {s : Finset ℕ} {span : ℕ} (hspan : 0 < span)
    (hzero : 0 ∈ s) (hend : span ∈ s)
    (hbounded : ∀ i ∈ s, i ≤ span) (hreflect : ∀ i ∈ s, span - i ∈ s)
    (hsize : s.card ≤ 4) :
    s = {0, span} ∨
      (∃ a : ℕ, 0 < a ∧ span = 2 * a ∧ s = {0, a, span}) ∨
      (∃ a : ℕ, 0 < a ∧ 2 * a < span ∧ s = {0, a, span - a, span}) := by
  by_cases hex : ∃ i ∈ s, 0 < i ∧ i < span ∧ span - i ≠ i
  · obtain ⟨i, hi, hilo, hihi, hine⟩ := hex
    let a := min i (span - i)
    let b := max i (span - i)
    have ha : a ∈ s := by
      rcases le_total i (span - i) with h | h
      · simpa [a, min_eq_left h] using hi
      · simpa [a, min_eq_right h] using hreflect i hi
    have hb : b ∈ s := by
      rcases le_total i (span - i) with h | h
      · simpa [b, max_eq_right h] using hreflect i hi
      · simpa [b, max_eq_left h] using hi
    have ha0 : 0 < a := by dsimp [a]; omega
    have hab : a < b := by dsimp [a, b]; omega
    have hbs : b < span := by dsimp [b]; omega
    have hsum : a + b = span := by dsimp [a, b]; omega
    have hsub : ({0, a, b, span} : Finset ℕ) ⊆ s :=
      Finset.insert_subset_iff.2 ⟨hzero,
        Finset.insert_subset_iff.2 ⟨ha, Finset.insert_subset_iff.2 ⟨hb, Finset.singleton_subset_iff.2 hend⟩⟩⟩
    have hcard : ({0, a, b, span} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have heq := Finset.eq_of_subset_of_card_le hsub (hcard ▸ hsize)
    refine Or.inr (Or.inr ⟨a, ha0, by omega, ?_⟩)
    rw [show span - a = b by omega]
    exact heq.symm
  · have hall (i : ℕ) (hi : i ∈ s) (hilo : 0 < i) (hihi : i < span) : span - i = i := by
      by_contra hne
      exact hex ⟨i, hi, hilo, hihi, hne⟩
    by_cases hmid : ∃ i ∈ s, 0 < i ∧ i < span
    · obtain ⟨a, ha, ha0, has⟩ := hmid
      have hsa := hall a ha ha0 has
      refine Or.inr (Or.inl ⟨a, ha0, by omega, ?_⟩)
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        have his := hbounded i hi
        rcases eq_or_lt_of_le (Nat.zero_le i) with h | hilo
        · exact Or.inl h.symm
        rcases eq_or_lt_of_le his with h | hihi
        · exact Or.inr (Or.inr h)
        have he := hall i hi hilo hihi
        exact Or.inr (Or.inl (by omega))
      · rintro (rfl | rfl | rfl)
        · exact hzero
        · exact ha
        · exact hend
    · refine Or.inl ?_
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hi
        have his := hbounded i hi
        by_contra hne
        push Not at hne
        exact hmid ⟨i, hi, by omega, by omega⟩
      · rintro (rfl | rfl)
        · exact hzero
        · exact hend

end A191355

open Polynomial A191355

namespace OMA.S_oeis_a191355

/-- The three possible supports for a carry-free multidigit palindromic cube root. -/
inductive RootPositions (span : ℕ) : List ℕ → Prop
  | two : RootPositions span [0, span]
  | three (a : ℕ) (ha : 0 < a) (hs : span = 2 * a) : RootPositions span [0, a, span]
  | four (a : ℕ) (ha : 0 < a) (hs : 2 * a < span) (hgood : span ≠ 3 * a) :
      RootPositions span [0, a, span - a, span]

private theorem position_eq_of_support {p : ℕ[X]} {xs : List ℕ} (hnd : xs.Nodup)
    (hcoeff : ∀ i, p.coeff i ≤ 1) (hs : p.support = xs.toFinset) :
    p = positionPolynomial xs := by
  ext i
  rw [coeff_positionPolynomial, hnd.count]
  by_cases hi : i ∈ xs
  · have hm : i ∈ p.support := by simpa [hs] using hi
    have hn := mem_support_iff.mp hm
    simp only [if_pos hi]
    have := hcoeff i
    omega
  · have hm : i ∉ p.support := by simpa [hs] using hi
    simp [hi, not_ne_iff.mp (mt mem_support_iff.mpr hm)]

private theorem root_support_forms {k span : ℕ} (hk : k ≠ 0) (hspan : 0 < span)
    (hdeg : Nat.log 10 k = span) (hr : IsPal k) (hc : IsPal (k ^ 3))
    (hlen : Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k) :
    ∃ xs, RootPositions span xs ∧ digitPolynomial k = positionPolynomial xs := by
  let p := digitPolynomial k
  have hp : p ≠ 0 := by
    intro hz
    have he := eval_digitPolynomial k
    change p.eval 10 = k at he
    rw [hz, eval_zero] at he
    exact hk he.symm
  have hd : p.natDegree = span := (digitPolynomial_degree hk).trans hdeg
  have hrev : p.reverse = p := digitPolynomial_reverse hk hr
  have hzero : 0 ∈ p.support := by
    apply mem_support_iff.mpr
    rw [← hrev, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hp
  have hend : span ∈ p.support := by
    apply mem_support_iff.mpr
    rw [← hd, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hp
  have hbounded (i : ℕ) (hi : i ∈ p.support) : i ≤ span :=
    hd ▸ le_natDegree_of_ne_zero (mem_support_iff.mp hi)
  have hreflect (i : ℕ) (hi : i ∈ p.support) : span - i ∈ p.support := by
    have he := congrArg (fun q : ℕ[X] => q.coeff i) hrev
    rw [coeff_reverse, hd, revAt_le (hbounded i hi)] at he
    exact mem_support_iff.mpr (he.symm ▸ mem_support_iff.mp hi)
  have hsmall := digitPolynomial_coeff_binary hk hr hc (hdeg.symm ▸ hspan) hlen
  rcases symmetric_support_shapes hspan hzero hend hbounded hreflect
      (carry_free_root_support_card hk hr hc hlen) with h | ⟨a, ha, hs, h⟩ | ⟨a, ha, hs, h⟩
  · refine ⟨[0, span], RootPositions.two, position_eq_of_support ?_ hsmall ?_⟩
    · simp [hspan.ne]
    · simpa using h
  · refine ⟨[0, a, span], RootPositions.three a ha hs, position_eq_of_support ?_ hsmall ?_⟩
    · simp [show 0 ≠ a by omega, hspan.ne, show a ≠ span by omega]
    · simpa using h
  · have he : digitPolynomial k = positionPolynomial [0, a, span - a, span] := by
      refine position_eq_of_support ?_ hsmall ?_
      · simp [show 0 ≠ a by omega, show 0 ≠ span - a by omega, hspan.ne,
          show a ≠ span - a by omega, show a ≠ span by omega, show span - a ≠ span by omega]
      · simpa using h
    have hex := (four_position_cube_small_iff ha hs).mp (he ▸ cube_coeff_lt_ten hk hr hc hlen)
    exact ⟨_, RootPositions.four a ha hs hex, he⟩

private theorem family_eval_good (span : ℕ) (hs : 0 < span) (xs : List ℕ)
    (hf : RootPositions span xs) :
    let k := (positionPolynomial xs).eval 10
    k ≠ 0 ∧ Nat.log 10 k = span ∧ IsPal k ∧ IsPal (k ^ 3) ∧
      Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k := by
  have hnd : xs.Nodup := by
    cases hf with
    | two => simp [hs.ne]
    | three a ha h =>
      simp [show 0 ≠ a by omega, hs.ne, show a ≠ span by omega]
    | four a ha h _ =>
      simp [show 0 ≠ a by omega, show 0 ≠ span - a by omega, hs.ne,
        show a ≠ span - a by omega, show a ≠ span by omega, show span - a ≠ span by omega]
  have hend : span ∈ xs := by cases hf <;> simp
  have hmax : ∀ i ∈ xs, i ≤ span := by
    intro i hi
    cases hf <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
  have hsym : ∀ i ≤ span, span - i ∈ xs ↔ i ∈ xs := by
    intro i hi
    cases hf <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
  let p := positionPolynomial xs
  have hp : p ≠ 0 := by
    intro hz
    have he : p.coeff span = 1 := by
      change (positionPolynomial xs).coeff span = 1
      rw [coeff_positionPolynomial, hnd.count, if_pos hend]
    simp [hz] at he
  have hdeg : p.natDegree = span := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      change (positionPolynomial xs).coeff i = 0
      rw [coeff_positionPolynomial, List.count_eq_zero]
      exact fun h => hi.not_ge (hmax i h)
    · apply le_natDegree_of_ne_zero
      change (positionPolynomial xs).coeff span ≠ 0
      rw [coeff_positionPolynomial, hnd.count, if_pos hend]
      decide
  have hrev : p.reverse = p := by
    ext i
    rw [coeff_reverse, hdeg]
    by_cases hi : i ≤ span
    · rw [revAt_le hi]
      change (positionPolynomial xs).coeff (span - i) = (positionPolynomial xs).coeff i
      simp only [coeff_positionPolynomial, hnd.count, hsym i hi]
    · rw [revAt_eq_self_of_lt (by omega)]
  have hb : ∀ i, p.coeff i < 10 := by
    intro i
    change (positionPolynomial xs).coeff i < 10
    rw [coeff_positionPolynomial, hnd.count]
    split <;> decide
  have hcube : ∀ i, (p ^ 3).coeff i < 10 := by
    intro i
    cases hf with
    | two => exact two_position_cube_small hs i
    | three a ha h => simpa [h, p] using three_position_cube_small ha i
    | four a ha h hg => exact (four_position_cube_small_iff ha h).mpr hg i
  let k := p.eval 10
  change k ≠ 0 ∧ Nat.log 10 k = span ∧ IsPal k ∧ IsPal (k ^ 3) ∧
    Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k
  have he : digitPolynomial k = p := digitPolynomial_eval_of_small_coeff hp hb
  have hk : k ≠ 0 := by
    intro hz
    rw [hz] at he
    have hzero : digitPolynomial 0 = 0 := by simp [digitPolynomial, Nat.ofDigits]
    exact hp (he.symm.trans hzero)
  have hr := isPal_eval_of_small_coeff hp hrev hb
  refine ⟨hk, ?_, hr, cube_pal_of_coeff_lt_ten hk hr (he.symm ▸ hcube)⟩
  rw [← digitPolynomial_degree hk, he, hdeg]

/-- Exact classification of the palindromic cubes whose decimal length permits no carries. -/
theorem equal_length_roots_iff {k span : ℕ} (hspan : 0 < span) :
    (k ≠ 0 ∧ Nat.log 10 k = span ∧ IsPal k ∧ IsPal (k ^ 3) ∧
      Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k) ↔
      ∃ xs, RootPositions span xs ∧ (positionPolynomial xs).eval 10 = k := by
  constructor
  · rintro ⟨hk, hd, hr, hc, hlen⟩
    obtain ⟨xs, hxs, he⟩ := root_support_forms hk hspan hd hr hc hlen
    exact ⟨xs, hxs, by rw [← he, eval_digitPolynomial]⟩
  · rintro ⟨xs, hxs, rfl⟩
    exact family_eval_good span hspan xs hxs

end OMA.S_oeis_a191355

open Polynomial A191355

namespace OMA.S_oeis_a191355

/-- The first interior position, with zero representing the support with endpoints only. -/
private def familyIndices (span : ℕ) : Finset ℕ :=
  (Finset.range (span / 2 + 1)).filter fun i => span ≠ 3 * i

private def positionsAt (span i : ℕ) : List ℕ :=
  if i = 0 then [0, span] else if span = 2 * i then [0, i, span] else [0, i, span - i, span]

private theorem mem_familyIndices {span i : ℕ} :
    i ∈ familyIndices span ↔ 2 * i ≤ span ∧ span ≠ 3 * i := by
  simp only [familyIndices, Finset.mem_filter, Finset.mem_range]
  omega

private theorem familyAt {span i : ℕ} (hi : i ∈ familyIndices span) :
    RootPositions span (positionsAt span i) := by
  obtain ⟨hle, hne⟩ := mem_familyIndices.mp hi
  unfold positionsAt
  split
  · exact RootPositions.two
  · rename_i hz
    split
    · rename_i h
      exact RootPositions.three i (Nat.pos_of_ne_zero hz) h
    · rename_i h
      exact RootPositions.four i (Nat.pos_of_ne_zero hz) (by omega) hne

private theorem family_index {span : ℕ} (hs : 0 < span) {xs : List ℕ}
    (h : RootPositions span xs) : ∃ i ∈ familyIndices span, positionsAt span i = xs := by
  cases h with
  | two => exact ⟨0, mem_familyIndices.mpr ⟨by omega, by omega⟩, by simp [positionsAt]⟩
  | three a ha h =>
    exact ⟨a, mem_familyIndices.mpr ⟨by omega, by omega⟩,
      by simp [positionsAt, ha.ne', h]⟩
  | four a ha h hne =>
    exact ⟨a, mem_familyIndices.mpr ⟨by omega, hne⟩,
      by simp [positionsAt, ha.ne', show span ≠ 2 * a by omega]⟩

private theorem family_pairwise {span i : ℕ} (hs : 0 < span) (hi : i ∈ familyIndices span) :
    (positionsAt span i).Pairwise (· < ·) := by
  have h := familyAt hi
  generalize hx : positionsAt span i = xs at h ⊢
  cases h <;> simp [List.pairwise_cons] <;> omega

private theorem positionsAt_injective (span : ℕ) : Function.Injective (positionsAt span) := by
  have hfirst (i : ℕ) (hi : i ≠ 0) : (positionsAt span i)[1]? = some i := by
    unfold positionsAt
    rw [if_neg hi]
    split <;> rfl
  have hlen (i : ℕ) (hi : i ≠ 0) : 2 < (positionsAt span i).length := by
    unfold positionsAt
    rw [if_neg hi]
    split <;> simp
  have hzero : (positionsAt span 0).length = 2 := rfl
  intro i j h
  by_cases hi : i = 0
  · subst i
    by_contra hj
    have he := congrArg List.length h
    rw [hzero] at he
    have := hlen j (Ne.symm hj)
    omega
  · by_cases hj : j = 0
    · subst j
      have he := congrArg List.length h
      rw [hzero] at he
      have := hlen i hi
      omega
    · have he := congrArg (fun xs : List ℕ => xs[1]?) h
      rw [hfirst i hi, hfirst j hj, Option.some.injEq] at he
      exact he

private noncomputable def familyValue (span i : ℕ) : ℕ :=
  (positionPolynomial (positionsAt span i)).eval 10

private theorem familyValue_injOn (span : ℕ) (hs : 0 < span) :
    Set.InjOn (familyValue span) (familyIndices span : Set ℕ) := by
  intro i hi j hj he
  have hp (x : ℕ) (hx : x ∈ familyIndices span) :
      digitPolynomial (familyValue span x) = positionPolynomial (positionsAt span x) := by
    apply digitPolynomial_eval_of_small_coeff
    · intro hz
      have hn := ((equal_length_roots_iff hs).mpr ⟨_, familyAt hx, rfl⟩).1
      exact hn (by
        rw [hz, eval_zero])
    · intro e
      have hn : (positionsAt span x).Nodup :=
        (family_pairwise hs hx).imp fun h => h.ne
      simp only [coeff_positionPolynomial, hn.count]
      split <;> decide
  have heq := (hp i hi).symm.trans ((congrArg digitPolynomial he).trans (hp j hj))
  apply positionsAt_injective span
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    ((family_pairwise hs hi).imp fun h => h.le)
    ((family_pairwise hs hj).imp fun h => h.le)
  apply List.perm_iff_count.mpr
  intro n
  simpa only [coeff_positionPolynomial] using congrArg (fun p : ℕ[X] => p.coeff n) heq

/-- The palindromic roots at this span for which the cube has the raw polynomial length. -/
noncomputable def equalLengthRoots (span : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter fun k =>
    IsPal k ∧ IsPal (k ^ 3) ∧ Nat.log 10 (k ^ 3) = 3 * Nat.log 10 k

private theorem roots_eq_image {span : ℕ} (hs : 0 < span) :
    equalLengthRoots span = (familyIndices span).image (familyValue span) := by
  classical
  ext k
  rw [equalLengthRoots, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  have hlog := Nat.log_eq_iff (b := 10) (m := span) (n := k) (Or.inl hs.ne')
  constructor
  · rintro ⟨hrange, hr, hc, hlen⟩
    have hk : k ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (10 : ℕ) ^ span) hrange.1).ne'
    obtain ⟨xs, hf, he⟩ := (equal_length_roots_iff hs).mp ⟨hk, hlog.mpr hrange, hr, hc, hlen⟩
    obtain ⟨i, hi, rfl⟩ := family_index hs hf
    exact ⟨i, hi, he⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨_, hd, hr, hc, hlen⟩ := (equal_length_roots_iff hs).mpr ⟨_, familyAt hi, rfl⟩
    exact ⟨hlog.mp hd, hr, hc, hlen⟩

private theorem card_familyIndices (span : ℕ) : (familyIndices span).card = lengthCount span := by
  unfold familyIndices lengthCount
  by_cases h : span % 3 = 0
  · have he : ((Finset.range (span / 2 + 1)).filter fun i => span ≠ 3 * i) =
        (Finset.range (span / 2 + 1)).erase (span / 3) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      omega
    rw [he, Finset.card_erase_of_mem (by exact Finset.mem_range.mpr (by omega)),
      Finset.card_range, if_pos h]
    omega
  · have he : ((Finset.range (span / 2 + 1)).filter fun i => span ≠ 3 * i) =
        Finset.range (span / 2 + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [he, Finset.card_range, if_neg h]
    omega

theorem card_equalLengthRoots {span : ℕ} (hs : 0 < span) :
    (equalLengthRoots span).card = lengthCount span := by
  rw [roots_eq_image hs, Finset.card_image_of_injOn (familyValue_injOn span hs), card_familyIndices]

end OMA.S_oeis_a191355

open A191355

namespace OMA.S_oeis_a191355

private noncomputable def palCubeRoots (span : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter fun k =>
    IsPal k ∧ IsPal (k ^ 3)

private theorem countBySpan_eq_card (span : ℕ) : countBySpan span = (palCubeRoots span).card := by
  classical
  rw [countBySpan, palCubeRoots]
  congr 1
  ext k
  simp only [Finset.mem_filter]
  rfl

private theorem equalLengthRoots_subset (span : ℕ) : equalLengthRoots span ⊆ palCubeRoots span := by
  classical
  intro k hk
  simp only [equalLengthRoots, palCubeRoots, Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.1, hk.2.2.1⟩

/-- The successive gaps are the carry-free count plus the two overflow families. -/
theorem overflow_accounting : by
    classical
    exact a 1 = 5 ∧
      ∀ span : ℕ, 1 ≤ span →
        a (span + 1) = a span + (1 + span / 2 - (if span % 3 = 0 then 1 else 0)) +
          ((Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter
            (fun k => IsPal k ∧ IsPal (k ^ 3) ∧ (k % 10 = 7 ∨ k % 10 = 9))).card := by
  classical
  refine ⟨a_one, ?_⟩
  intro span hs
  let overflow := (Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter
    (fun k => IsPal k ∧ IsPal (k ^ 3) ∧ (k % 10 = 7 ∨ k % 10 = 9))
  have partition : palCubeRoots span = equalLengthRoots span ∪ overflow := by
    ext k
    simp only [palCubeRoots, equalLengthRoots, overflow, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hin, hp, hc⟩
      have hk : k ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (10 : ℕ) ^ span)
        (Finset.mem_Ico.mp hin).1).ne'
      rcases leading_cases hk hp hc with h | ⟨hd, _⟩
      · exact Or.inl ⟨hin, hp, hc, h.2⟩
      · exact Or.inr ⟨hin, hp, hc, by simpa only [leading_eq_mod hk hp] using hd⟩
    · rintro (⟨hin, hp, hc, _⟩ | ⟨hin, hp, hc, _⟩)
      · exact ⟨hin, hp, hc⟩
      · exact ⟨hin, hp, hc⟩
  have hdisjoint : Disjoint (equalLengthRoots span) overflow := by
    rw [Finset.disjoint_left]
    intro k hlen hov
    simp only [equalLengthRoots, Finset.mem_filter] at hlen
    simp only [overflow, Finset.mem_filter] at hov
    obtain ⟨hin, hp, hc, hl⟩ := hlen
    have hk : k ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (10 : ℕ) ^ span)
      (Finset.mem_Ico.mp hin).1).ne'
    have hd := leading_eq_mod hk hp
    have he := hov.2.2.2
    rcases leading_cases hk hp hc with h | h <;> omega
  have hsum : countBySpan span = lengthCount span + overflow.card := by
    rw [countBySpan_eq_card, partition, Finset.card_union_of_disjoint hdisjoint,
      card_equalLengthRoots hs]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : span ≠ 0)
  have hgap := a_gap_place n
  have hmono : a (n + 1) ≤ a (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by rfl, a_eq_count, a_eq_count]
    gcongr <;> omega
  rw [show n.succ = n + 1 by rfl] at hsum ⊢
  change a (n + 2) = a (n + 1) + lengthCount (n + 1) + overflow.card
  rw [add_assoc, ← hsum, ← hgap]
  exact (Nat.add_sub_cancel' hmono).symm

end OMA.S_oeis_a191355

theorem OMA.solution : OMA.R_oeis_a191355_R1.H1 :=
  OMA.S_oeis_a191355.overflow_accounting
