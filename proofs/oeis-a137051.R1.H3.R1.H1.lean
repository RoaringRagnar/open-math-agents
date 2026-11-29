import OMAReductions.R_oeis_a137051_R1_H3_R1

/-!
# Classifying the exceptional digit sets
Seven trailing positions force the small digit set and four digits on the
other side. A leading-digit tree through six places proves the only positive integer
sharing the digits 1,4,5,8 with its square is 1. This forces the fifth digit.
-/
namespace SquarePalette
open OMA.S_oeis_a137051

private def atPos (k n : ℕ) := n/10^k%10
private def allowed (d : ℕ) : Bool := [1,4,5,8,9].contains d
private def ok (k r : ℕ) : Bool := allowed (atPos k (r^2)) && allowed (atPos k (r^4))
private def roots : ℕ → List ℕ
  | 0 => [0]
  | k+1 => (roots k).flatMap fun a =>
      ((List.range 10).map (fun d => a+10^k*d)).filter (ok k)

private lemma stable (k depth n e : ℕ) (h : k<depth) :
    atPos k ((n%10^depth)^e) = atPos k (n^e) := by
  have eq := ((Nat.mod_modEq n (10^depth)).pow e).of_dvd (Nat.pow_dvd_pow 10 (by omega : k+1≤depth))
  change _ % (10^(k+1)) = _ % (10^(k+1)) at eq
  rw [pow_succ] at eq
  simpa only [atPos,Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v/10^k) eq

private lemma cover (k r : ℕ) (h : ∀ i<k, ok i r=true) : r%10^k ∈ roots k := by
  induction k with
  | zero => simp [roots,Nat.mod_one]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨r%10^k,ih (fun i hi => h i (by omega)),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply List.mem_map.mpr
      exact ⟨(r/10^k)%10,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by rw [pow_succ,Nat.mod_mul]⟩
    · simpa only [ok,stable k (k+1) r 2 (by omega),stable k (k+1) r 4 (by omega)] using h k (by omega)

private lemma atPos_mem (k n : ℕ) (hn : 10^k ≤ n) : atPos k n ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by simp at hn; omega)]
    simp [atPos]
  | succ k ih =>
    have hdiv : 10^k ≤ n/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr (by simpa [pow_succ] using hn)
    have pos : 0<10^(k+1) := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega)]
    apply List.mem_cons_of_mem
    simpa only [atPos,Nat.div_div_eq_div_mul,pow_succ'] using ih (n/10) hdiv

private def low (k n : ℕ) := ((List.range k).map (fun i => atPos i n)).toFinset

private lemma low_subset (k n : ℕ) (hn : 10^k≤n) : low k n ⊆ (Nat.digits 10 n).toFinset := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  apply List.mem_toFinset.mpr
  exact atPos_mem i n (le_trans (Nat.pow_le_pow_right (by decide) (by have := List.mem_range.mp hi; omega)) hn)

private lemma low_mod (k r e : ℕ) : low k ((r%10^k)^e)=low k (r^e) := by
  unfold low
  congr 1
  exact List.map_congr_left (fun i hi => stable i k r e (List.mem_range.mp hi))

private lemma root_mem (k r : ℕ) (hr : 10^k≤r^2) (hs : 10^k≤r^4)
    (a : UsesDigits (r^2)) (b : UsesDigits (r^4)) : r%10^k ∈ roots k := by
  apply cover
  intro i hi
  have le := Nat.pow_le_pow_right (n:=10) (by decide) (Nat.le_of_lt hi)
  have a' := a _ (atPos_mem i _ (le.trans hr))
  have b' := b _ (atPos_mem i _ (le.trans hs))
  simpa [ok,allowed,Finset.mem_insert,Finset.mem_singleton] using And.intro a' b'

private def clean (n : ℕ) := (Nat.digits 10 n).all allowed
private lemma clean_of {n : ℕ} (h : UsesDigits n) : clean n=true := by
  apply List.all_eq_true.mpr
  intro d hd
  simpa [allowed,Finset.mem_insert,Finset.mem_singleton] using h d hd

end SquarePalette
namespace SquarePalette
open OMA.S_oeis_a137051

private def usingOnly (D : Finset ℕ) (n : ℕ) : Prop := (Nat.digits 10 n).toFinset ⊆ D
instance (D : Finset ℕ) (n : ℕ) : Decidable (usingOnly D n) :=
  inferInstanceAs (Decidable ((Nat.digits 10 n).toFinset ⊆ D))

private lemma div_clean (D : Finset ℕ) (n k : ℕ) (h : usingOnly D n) : usingOnly D (n/10^k) := by
  induction k generalizing n with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    apply ih
    by_cases hn : n=0
    · simpa [hn] using h
    · intro d hd
      apply h
      exact List.mem_toFinset.mpr (by rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) hn]; exact List.mem_cons_of_mem _ (List.mem_toFinset.mp hd))

private def smallPal : Finset ℕ := {1,4,5}
private def fourPal : Finset ℕ := {1,4,5,8}

end SquarePalette

namespace SquarePalette

private def prefixes : ℕ → List ℕ
  | 0 => [1,4,5,8]
  | j+1 => ((prefixes j).flatMap (fun u => [1,4,5,8].map (fun d => 10*u+d))).filter fun A =>
      let m := 10^(j+2)
      (List.range' (A^2/m) (((A+1)^2-1)/m+1-A^2/m)).any (fun q => decide (usingOnly fourPal q))

private lemma unit_clean {n : ℕ} (hn : 0 < n) (h : usingOnly fourPal n) : n%10 ∈ [1,4,5,8] := by
  have H : n%10 ∈ Nat.digits 10 n := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega)]; exact List.mem_cons_self
  simpa [fourPal] using h (List.mem_toFinset.mpr H)

private lemma prefix_mem (n s j : ℕ) (ha : usingOnly fourPal n) (hb : usingOnly fourPal (n^2))
    (hl : 10^j≤n/10^s) (hu : n/10^s<10^(j+1)) : n/10^s ∈ prefixes j := by
  let A := n/10^s
  have hA := div_clean fourPal n s ha
  have Apos : 0<A := lt_of_lt_of_le (by positivity : 0<10^j) hl
  have dOk : A%10 ∈ [1,4,5,8] := by
    have H : A%10 ∈ Nat.digits 10 A := by
      rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega)]; exact List.mem_cons_self
    simpa [fourPal] using hA (List.mem_toFinset.mpr H)
  induction j generalizing s with
  | zero =>
    change n/10^s ∈ [1,4,5,8]
    simpa [A,Nat.mod_eq_of_lt (by simpa using hu : n/10^s<10)] using dOk
  | succ j ih =>
    have split : n/10^(s+1)=A/10 := by simp [A,pow_succ,Nat.div_div_eq_div_mul]
    have low : 10^j≤n/10^(s+1) := by rw [split]; apply (Nat.le_div_iff_mul_le (by decide)).2; simpa [pow_succ] using hl
    have high : n/10^(s+1)<10^(j+1) := by rw [split]; apply (Nat.div_lt_iff_lt_mul (by decide)).2; simpa [pow_succ] using hu
    have cprev := div_clean fourPal n (s+1) ha
    have pprev : 0 < n/10^(s+1) := lt_of_lt_of_le (by positivity : 0 < 10^j) low
    have prev := ih (s+1) low high cprev pprev (unit_clean pprev cprev)
    apply List.mem_filter.mpr
    constructor
    · refine List.mem_flatMap.mpr ⟨_,prev,List.mem_map.mpr ⟨A%10,dOk,?_⟩⟩
      rw [split]; change 10*(A/10)+A%10=A; omega
    · apply List.any_eq_true.mpr
      let p := 10^s
      let m := 10^(j+2)
      let z := n^2/(p^2)/m
      have pp : 0<p := by dsimp [p]; positivity
      have pp2 : 0<p^2 := by positivity
      have l : A*p≤n := Nat.div_mul_le_self _ _
      have u : n<(A+1)*p := (Nat.div_lt_iff_lt_mul pp).1 (Nat.lt_succ_self A)
      have l2 : A^2≤n^2/p^2 := (Nat.le_div_iff_mul_le pp2).2 (by simpa [mul_pow] using Nat.pow_le_pow_left l 2)
      have u2 : n^2/p^2<(A+1)^2 := (Nat.div_lt_iff_lt_mul pp2).2 (by simpa [mul_pow] using Nat.pow_lt_pow_left u (by decide : 2≠0))
      have zl : A^2/m ≤ z := Nat.div_le_div_right l2
      have zu : z ≤ ((A+1)^2-1)/m := Nat.div_le_div_right (by omega)
      refine ⟨z,?_,?_⟩
      · change z ∈ List.range' (A^2/m) (((A+1)^2-1)/m+1-A^2/m)
        apply List.mem_range'.mpr
        refine ⟨z-A^2/m,by omega,by omega⟩
      · have e : p^2*m=10^(s*2+(j+2)) := by rw [pow_add,pow_mul]
        apply decide_eq_true
        simpa only [z,Nat.div_div_eq_div_mul,e] using div_clean fourPal (n^2) (s*2+(j+2)) hb

/-- Among positive integers, only 1 shares the digit alphabet {1,4,5,8} with its square. -/
theorem no_nine (n : ℕ) (hn : 0<n) (ha : usingOnly fourPal n) (hb : usingOnly fourPal (n^2)) : n=1 := by
  let e := Nat.log 10 n
  have lo : 10^e≤n := Nat.pow_log_le_self 10 (by omega)
  have hi : n<10^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases h : e<5
  · have p := prefix_mem n 0 e ha hb (by simpa using lo) (by simpa using hi)
    simp only [pow_zero,Nat.div_one] at p
    have cert : ∀ k ∈ List.range 5, ∀ x ∈ prefixes k, usingOnly fourPal (x^2) → x=1 := by decide
    exact cert e (List.mem_range.mpr h) n p hb
  · let s := e-5
    have he : e=5+s := by dsimp [s]; omega
    have h0 : 0<10^s := by positivity
    have hlo : 10^5≤n/10^s := (Nat.le_div_iff_mul_le h0).2 (by rwa [← pow_add,← he])
    have hhi : n/10^s<10^6 := (Nat.div_lt_iff_lt_mul h0).2 (by rw [← pow_add,show 6+s=e+1 by omega]; exact hi)
    have hp := prefix_mem n s 5 ha hb hlo hhi
    rw [show prefixes 5=[] by decide] at hp
    contradiction
end SquarePalette


namespace SquarePalette
open OMA.S_oeis_a137051

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma all_small_check : ∀ r ∈ List.range 100 ++ roots 4,
    r≠0 → clean (r^2)=true → clean (r^4)=true → r=1 ∨ r=3 ∨ r=21 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma mixed_table : ∀ r ∈ roots 7, (low 7 (r^2)).card ≤ 3 →
    smallPal ⊆ low 7 (r^2) ∧ fourPal ⊆ low 7 (r^4) := by decide

private lemma short_roots (r : ℕ) (hr : 0<r) (ha : UsesDigits (r^2)) (hb : UsesDigits (r^4))
    (h : r<10000) : r=1 ∨ r=3 ∨ r=21 := by
  apply all_small_check r _ (by omega) (clean_of ha) (clean_of hb)
  by_cases h' : r<100
  · exact List.mem_append_left _ (List.mem_range.mpr h')
  · have h100 : 100≤r := by omega
    have h2 := Nat.pow_le_pow_left h100 2
    have h4 := Nat.pow_le_pow_left h100 4
    have hm := root_mem 4 r (by norm_num at *; omega) (by norm_num at *; omega) ha hb
    exact List.mem_append_right _ (by simpa [Nat.mod_eq_of_lt h] using hm)

private lemma large_powers (r : ℕ) (h : 10000≤r) : 10^7≤r^2 ∧ 10^7≤r^4 :=
  ⟨(by decide : 10^7≤10000^2).trans (Nat.pow_le_pow_left h 2),
   (by decide : 10^7≤10000^4).trans (Nat.pow_le_pow_left h 4)⟩

/-- If the square uses at most three digits, the fourth power must use all
five allowed digits, apart from the three known roots. -/
theorem mixed_four (r : ℕ) (hr : 0<r) (ha : UsesDigits (r^2)) (hb : UsesDigits (r^4))
    (hc : (Nat.digits 10 (r^2)).toFinset.card≤3) (hd : (Nat.digits 10 (r^4)).toFinset.card≤4) :
    r=1 ∨ r=3 ∨ r=21 := by
  by_cases h : r<10000
  · exact short_roots r hr ha hb h
  · have h10000 : 10000≤r := by omega
    obtain ⟨h2,h4⟩ := large_powers r h10000
    have e := mixed_table _ (root_mem 7 r h2 h4 ha hb)
    rw [low_mod,low_mod] at e
    obtain ⟨e2,e4⟩ := e ((Finset.card_le_card (low_subset _ _ h2)).trans hc)
    have eq2 := Finset.eq_of_subset_of_card_le (e2.trans (low_subset _ _ h2)) (hc.trans (by decide : 3 ≤ smallPal.card))
    have eq4 := Finset.eq_of_subset_of_card_le (e4.trans (low_subset _ _ h4)) (hd.trans (by decide : 4 ≤ fourPal.card))
    have hD : usingOnly fourPal (r^2) := by
      unfold usingOnly
      rw [← eq2]
      decide
    have hD4 : usingOnly fourPal ((r^2)^2) := by
      unfold usingOnly
      rw [show (r^2)^2=r^4 by ring,eq4]
    have lone := no_nine (r^2) (by omega) hD hD4
    omega
end SquarePalette
namespace SquarePalette
open OMA.S_oeis_a137051

theorem exact_palettes : OMA.R_oeis_a137051_R1_H3_R1.H1 := by
  intro r hr ha hb hc
  by_cases hd : (Nat.digits 10 (r^4)).toFinset.card≤4
  · rcases mixed_four r hr ha hb hc hd with h|h|h <;> simp [h]
  · have hall : (Nat.digits 10 (r^4)).toFinset ⊆ ({1,4,5,8,9}:Finset ℕ) :=
      fun d h => hb d (List.mem_toFinset.mp h)
    have hcard : ({1,4,5,8,9}:Finset ℕ).card=5 := by decide
    have eq4 := Finset.eq_of_subset_of_card_le hall (by rw [hcard]; omega)
    by_cases h : r<10000
    · rcases short_roots r hr ha hb h with e|e|e <;> simp [e]
    · have h10000 : 10000≤r := by omega
      obtain ⟨h2,h4⟩ := large_powers r h10000
      have e := mixed_table _ (root_mem 7 r h2 h4 ha hb)
      rw [low_mod,low_mod] at e
      obtain ⟨e2,_⟩ := e ((Finset.card_le_card (low_subset _ _ h2)).trans hc)
      have eq2 := Finset.eq_of_subset_of_card_le (e2.trans (low_subset _ _ h2)) (hc.trans (by decide : 3 ≤ smallPal.card))
      exact Or.inr (Or.inr (Or.inr ⟨h10000,eq2.symm,eq4⟩))
end SquarePalette

namespace SquarePalette
open OMA.S_oeis_a137051

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma reverse_table : ∀ r ∈ roots 7, (low 7 (r^4)).card ≤ 3 →
    fourPal ⊆ low 7 (r^2) ∧ ({1,4,8}:Finset ℕ) ⊆ low 7 (r^4) := by decide

/-- If the fourth power is the one with at most three distinct digits, its
square root cannot use just four of the allowed digits, apart from short roots. -/
theorem reverse_mixed (r : ℕ) (hr : 0<r) (ha : UsesDigits (r^2)) (hb : UsesDigits (r^4))
    (hc : (Nat.digits 10 (r^2)).toFinset.card≤4) (hd : (Nat.digits 10 (r^4)).toFinset.card≤3) :
    r=1 ∨ r=3 ∨ r=21 := by
  by_cases h : r<10000
  · exact short_roots r hr ha hb h
  · have h10000 : 10000≤r := by omega
    obtain ⟨h2,h4⟩ := large_powers r h10000
    have e := reverse_table _ (root_mem 7 r h2 h4 ha hb)
    rw [low_mod,low_mod] at e
    obtain ⟨e2,e4⟩ := e ((Finset.card_le_card (low_subset _ _ h4)).trans hd)
    have eq2 := Finset.eq_of_subset_of_card_le (e2.trans (low_subset _ _ h2)) (hc.trans (by decide : 4 ≤ fourPal.card))
    have eq4 := Finset.eq_of_subset_of_card_le (e4.trans (low_subset _ _ h4)) (hd.trans (by decide : 3 ≤ ({1,4,8}:Finset ℕ).card))
    have hD : usingOnly fourPal (r^2) := by unfold usingOnly; rw [eq2]
    have hD4 : usingOnly fourPal ((r^2)^2) := by
      unfold usingOnly
      rw [show (r^2)^2=r^4 by ring,← eq4]; decide
    have lone := no_nine (r^2) (by omega) hD hD4
    omega
end SquarePalette

namespace SquarePalette
open OMA.S_oeis_a137051

/-- Count each digit once for each power in which it occurs. Any additional
root requires at least eight digits counted in this way. -/
theorem eight_digits (r : ℕ) (hr : 0<r) (ha : UsesDigits (r^2)) (hb : UsesDigits (r^4)) :
    r=1 ∨ r=3 ∨ r=21 ∨ 8≤(Nat.digits 10 (r^2)).toFinset.card+(Nat.digits 10 (r^4)).toFinset.card := by
  by_cases hc : (Nat.digits 10 (r^2)).toFinset.card≤3
  · rcases exact_palettes r hr ha hb hc with h|h|h|⟨_,h2,h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_)); rw [h2,h4]; decide
  · by_cases hd : 3 ≤ (Nat.digits 10 (r^4)).toFinset.card
    · by_cases h : 8≤(Nat.digits 10 (r^2)).toFinset.card+(Nat.digits 10 (r^4)).toFinset.card
      · exact Or.inr (Or.inr (Or.inr h))
      · rcases reverse_mixed r hr ha hb (by omega) (by omega) with h|h|h <;> simp [h]
    · by_cases h : r<10000
      · rcases short_roots r hr ha hb h with h|h|h <;> simp [h]
      · have h10000 : 10000≤r := by omega
        obtain ⟨h2,h4⟩ := large_powers r h10000
        have e := reverse_table _ (root_mem 7 r h2 h4 ha hb)
        rw [low_mod,low_mod] at e
        obtain ⟨_,e4⟩ := e ((Finset.card_le_card (low_subset _ _ h4)).trans (by omega))
        have g := Finset.card_le_card (e4.trans (low_subset _ _ h4))
        rw [show ({1,4,8}:Finset ℕ).card=3 by decide] at g
        omega
end SquarePalette

theorem OMA.solution : OMA.R_oeis_a137051_R1_H3_R1.H1 := SquarePalette.exact_palettes
