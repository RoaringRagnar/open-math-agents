import OMAReductions.R_oeis_a064537_R1

/-!
# Sieve for the limiting block-swap permutation
Compress ordinary pairs of swaps, then count surviving scalars by lifting
each class modulo 3^t to its three classes modulo 3^(t+1). Exactly two
lifts survive. The final bound transfers this count to original labels.
-/

namespace SwapOrbit
open OMA.S_oeis_a064537
open OMA.R_oeis_a064537_R1 (H1)

private def label (k d : ℕ) := B (k-1) (k+d)
private def f (n : ℕ) := if n%3=1 then 5*(n/3) else 5*(n/3)+3

private lemma next_row (k x : ℕ) (h : 0 < k) : B k x = B (k-1) (P k x) := by
  cases k with
  | zero => omega
  | succ k => rfl

private lemma normal (k d : ℕ) (hk : 4 ≤ k) (hd : 3 ≤ d) (hdk : d ≤ k) :
    label (k+2) (d-3) = label k d := by
  have p1 : P (k+1) (k+2+(d-3)) = 2*k+d := by unfold P; split_ifs <;> omega
  have p2 : P k (2*k+d) = k+d := by unfold P; split_ifs <;> omega
  unfold label
  rw [show k+2-1=k+1 by omega, B, p1, next_row k _ (by omega), p2]

private lemma reset (k d : ℕ) (hk : 4 ≤ k) (hd : 0 < d) (hd' : d ≤ 2) :
    label (k+3) (k+d-4) = label k d := by
  have p1 : P (k+2) (k+3+(k+d-4)) = 3*k+d+1 := by unfold P; split_ifs <;> omega
  have p2 : P (k+1) (3*k+d+1) = 2*k+d := by unfold P; split_ifs <;> omega
  have p3 : P k (2*k+d) = k+d := by unfold P; split_ifs <;> omega
  unfold label
  rw [show k+3-1=k+2 by omega, B, p1, B, p2, next_row k _ (by omega), p3]

private lemma at_three (k : ℕ) (hk : 4 ≤ k) :
    a (k+2) = label k 3 := by
  have h := normal k 3 hk (by omega) (by omega)
  have p : P (k+2) (k+2)=k+2 := by unfold P; split_ifs <;> omega
  simpa [a,label,B,p] using h

private lemma compress (k d : ℕ) (hk : 4 ≤ k) (hpos : 0 < d) (hd : d ≤ k) :
    ∃ K D : ℕ, 4 ≤ K ∧ 0 < D ∧ D ≤ 3 ∧ 3*K+2*D=3*k+2*d ∧ label K D=label k d := by
  induction d using Nat.strong_induction_on generalizing k with
  | h d ih =>
    by_cases low : d ≤ 3
    · exact ⟨k,d,hk,hpos,low,rfl,rfl⟩
    · obtain ⟨K,D,hK,hD,hD',hscale,hl⟩ := ih (d-3) (by omega) (k+2) (by omega) (by omega) (by omega)
      exact ⟨K,D,hK,hD,hD',by omega,hl.trans (normal k d hk (by omega) hd)⟩

private lemma follow (j k d : ℕ) (hk : 4 ≤ k) (hd : 0 < d) (hdk : d ≤ k)
    (hstop : f^[j] (3*k+2*d) % 3 = 0) :
    ∃ i : ℕ, 0 < i ∧ a i=label k d := by
  induction j generalizing k d with
  | zero =>
    obtain ⟨K,D,hK,hD,hD',hscale,hl⟩ := compress k d hk hd hdk
    simp only [Function.iterate_zero_apply] at hstop
    have e : D=3 := by omega
    subst D
    exact ⟨K+2,by omega,(at_three K hK).trans hl⟩
  | succ j ih =>
    obtain ⟨K,D,hK,hD,hD',hscale,hl⟩ := compress k d hk hd hdk
    by_cases e : D=3
    · subst D
      exact ⟨K+2,by omega,(at_three K hK).trans hl⟩
    have hnext : f (3*K+2*D)=3*(K+3)+2*(K+D-4) := by
      unfold f; split_ifs <;> omega
    rw [← hscale, Function.iterate_succ_apply, hnext] at hstop
    obtain ⟨i,hi,he⟩ := ih (K+3) (K+D-4) (by omega) (by omega) (by omega) hstop
    exact ⟨i,hi,he.trans ((reset K D hK hD (by omega)).trans hl)⟩

end SwapOrbit


namespace SwapOrbit
private def live : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, n => live t n && decide (f^[t] n % 3 ≠ 0)

private lemma live_iff (t n : ℕ) : live t n = true ↔ ∀ j < t, f^[j] n % 3 ≠ 0 := by
  induction t with
  | zero => simp [live]
  | succ t ih =>
    rw [live,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨less,atT⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact less j hj
      · exact atT
    · intro all
      exact ⟨fun j hj => all j (by omega),all t (by omega)⟩

private lemma first_shift (n z : ℕ) : f (n+3*z) = f n +5*z := by
  unfold f
  rw [show (n+3*z)%3=n%3 by omega, show (n+3*z)/3=n/3+z by omega]
  split_ifs <;> omega

private lemma iter_shift (t n z : ℕ) : f^[t] (n+3^t*z) = f^[t] n + 5^t*z := by
  induction t generalizing n z with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      show 3^(t+1)*z=3*(3^t*z) by ring,first_shift,
      show 5*(3^t*z)=3^t*(5*z) by ring,ih]
    ring

private lemma live_shift (t n z : ℕ) : live t (n+3^t*z) = live t n := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    simp only [live]
    rw [show 3^(t+1)*z=3^t*(3*z) by ring, ih (3*z), iter_shift]
    rw [show (f^[t] n + 5^t*(3*z)) % 3 = f^[t] n % 3 by
      rw [show 5^t*(3*z)=3*(5^t*z) by ring]; omega]

private lemma live_mod (t n : ℕ) : live t (n%3^t) = live t n := by
  have h := live_shift t (n%3^t) (n/3^t)
  rw [Nat.mod_add_div] at h
  exact h.symm

private lemma digit_count (r c : ℕ) (hc : c%3 ≠ 0) :
    (if r%3=0 then 0 else 1) + (if (r+c)%3=0 then 0 else 1) +
    (if (r+2*c)%3=0 then 0 else 1) = (2 : ℕ) := by
  rw [Nat.add_mod r c, Nat.add_mod r (2*c), Nat.mul_mod 2 c]
  have hr : r%3≤2 := by omega
  have hs : c%3≤2 := by omega
  interval_cases r%3 <;> interval_cases c%3 <;> norm_num at *

private lemma three_lifts (t n : ℕ) :
    (live (t+1) n).toNat + (live (t+1) (n+3^t)).toNat +
      (live (t+1) (n+2*3^t)).toNat = 2*(live t n).toNat := by
  have s1 : n+3^t=n+3^t*1 := by omega
  have s2 : n+2*3^t=n+3^t*2 := by ring
  simp only [live,s1,s2,live_shift,iter_shift,Nat.mul_one]
  have hc : 5^t%3 ≠ 0 := by
    exact fun h => (by norm_num : ¬ 3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  cases ha : live t n with
  | false => simp
  | true =>
    simpa [Bool.toNat, Bool.cond_decide, Nat.mul_comm 2, Nat.add_assoc] using digit_count (f^[t] n) (5^t) hc

private lemma live_count (t : ℕ) : (∑ n ∈ Finset.range (3^t), (live t n).toNat)=2^t := by
  induction t with
  | zero => simp [live]
  | succ t ih =>
    rw [show 3^(t+1)=3^t+3^t+3^t by ring, Finset.sum_range_add,Finset.sum_range_add]
    simp only [← Finset.sum_add_distrib]
    calc
      _ = ∑ n ∈ Finset.range (3^t), 2*(live t n).toNat := by
        apply Finset.sum_congr rfl
        intro n _
        simpa [Nat.add_comm (3^t) n,show 3^t+3^t+n=n+2*3^t by ring] using three_lifts t n
      _ = _ := by rw [← Finset.mul_sum,ih]; ring

end SwapOrbit

private theorem SwapOrbit.sieve : OMA.R_oeis_a064537_R1.H1 := by
  classical
  intro t
  let E := (Finset.range (3^t)).filter fun n => SwapOrbit.live t n = true
  have hE (n : ℕ) : n%3^t ∈ E ↔ ∀ j < t, SwapOrbit.f^[j] n % 3 ≠ 0 := by
    have hlt := Nat.mod_lt n (show 0 < 3^t by positivity)
    simp only [E,Finset.mem_filter, Finset.mem_range, hlt,true_and]
    rw [SwapOrbit.live_mod,SwapOrbit.live_iff]
  refine ⟨E,Finset.filter_subset _ _,?_,hE,?_⟩
  · change ((Finset.range (3^t)).filter _).card = _
    rw [Finset.card_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) (SwapOrbit.live_count t)
    intro n _
    cases SwapOrbit.live t n <;> decide
  · intro k d hk hd hdk hout
    have h := mt (hE (3*k+2*d)).2 hout
    push Not at h
    obtain ⟨j,_,hj⟩ := h
    exact SwapOrbit.follow j k d hk hd hdk hj

namespace SwapOrbit
open OMA.S_oeis_a064537
open OMA.R_oeis_a064537_R1 (untouched)

/-- At most twice 2^t labels in [12,3^t) are missing from the limiting
sequence. In particular its range has natural density one. -/
theorem omitted_bound (t : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 12 ≤ n ∧ n < 3^t ∧ ∀ i : ℕ, 0 < i → a i ≠ n) :
    S.card ≤ 2*2^t := by
  classical
  obtain ⟨E,_,hcard,_,cover⟩ := sieve t
  let g := fun n : ℕ => 2*n+1-(n+2)/3
  let T := E ∪ E.image (fun x => x+3^t)
  have hmap : Set.MapsTo g S T := by
    intro n hn
    obtain ⟨h12,hnlt,miss⟩ := hS n hn
    let s := (n+2)/3
    let d := n-2*s-1
    have hs : 4 ≤ s := by dsimp [s]; omega
    have h1 : 3*(s-1) < n := by dsimp [s]; omega
    have h2 : n ≤ 3*s := by dsimp [s]; omega
    have hd : 0 < d := by dsimp [d]; omega
    have hdu : d ≤ s+1 := by dsimp [d]; omega
    have hg : g n=3*(s+1)+2*d := by change 2*n+1-s=_; dsimp [d]; omega
    have hE : (g n)%3^t ∈ E := by
      by_contra! hm
      rw [hg] at hm
      obtain ⟨i,hi,eq⟩ := cover (s+1) d (by omega) hd hdu hm
      have swap : P s (s+1+d)=n := by unfold P; dsimp [d]; split_ifs <;> omega
      have he : B s (s+1+d)=n := by
        rw [next_row s _ (by omega),swap,untouched _ _ h1]
      exact miss i hi (eq.trans (by simpa using he))
    have hbound : g n < 2*3^t := by dsimp [g]; omega
    have hp : 0 < 3^t := by positivity
    change g n ∈ E ∪ E.image (fun x => x+3^t)
    by_cases hlow : g n < 3^t
    · exact Finset.mem_union_left _ (by simpa only [Nat.mod_eq_of_lt hlow] using hE)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(g n)%3^t,hE,?_⟩
      have hone : g n / 3^t=1 := by
        have hupper := (Nat.div_lt_iff_lt_mul hp).2 hbound
        have hlower := Nat.div_pos (by omega : 3^t ≤ g n) hp
        omega
      simpa only [hone,Nat.mul_one] using Nat.mod_add_div (g n) (3^t)
  have hinj : (S : Set ℕ).InjOn g := by
    intro x hx y hy eq
    dsimp [g] at eq
    omega
  have hsmall := Finset.card_le_card_of_injOn g hmap hinj
  have hunion := Finset.card_union_le E (E.image (fun x => x+3^t))
  have himg := Finset.card_image_le (s:=E) (f:=fun x => x+3^t)
  dsimp [T] at hsmall
  omega
end SwapOrbit

theorem OMA.solution : OMA.R_oeis_a064537_R1.H1 := SwapOrbit.sieve
