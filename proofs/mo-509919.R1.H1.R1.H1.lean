import OMAReductions.R_mo_509919_R1_H1_R1

namespace DivisorPrefix

private lemma sq_mod_three (x : ℕ) : x^2 % 3 = if 3 ∣ x then 0 else 1 := by
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have h := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases (x % 3) <;> decide

private lemma sq_mod_two (x : ℕ) : x^2 % 2 = x % 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 2)
  interval_cases (x % 2) <;> decide

private lemma sq_mod_four_of_odd (x : ℕ) (h : x % 2 = 1) : x^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have hb := Nat.mod_lt x (by decide : 0 < 4)
  have hm : x % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  interval_cases (x % 4) <;> simp_all

theorem no_two {n a : ℕ} (ha : 1 < a) (hd : a ∣ n) (hs : n = 1 + a^2) : False := by
  rw [hs] at hd
  have h := (Nat.dvd_add_iff_left (dvd_pow_self a (by decide : 2 ≠ 0))).mpr hd
  exact ha.ne' (Nat.dvd_one.mp h)

theorem no_three {n a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hd : a ∣ n) (he : b ∣ n)
    (hprefix : ∀ d, d ∣ n → 0 < d → d < b → d = 1 ∨ d = a)
    (hs : n = 1 + a^2 + b^2) : False := by
  have ha3 := sq_mod_three a
  have hb3 := sq_mod_three b
  by_cases hna : 3 ∣ n
  · have h : 3 = a ∨ 3 = b := by
      by_cases hlt : 3 < b
      · exact Or.inl ((hprefix 3 hna (by decide) hlt).resolve_left (by decide))
      · exact Or.inr (by omega)
    have hn3 := Nat.dvd_iff_mod_eq_zero.mp hna
    have hsum := congrArg (· % 3) hs
    rw [Nat.add_mod (1 + a^2) (b^2), Nat.add_mod 1 (a^2), ha3, hb3] at hsum
    rcases h with rfl | rfl
    · simp only [dvd_refl, if_true] at hsum
      split at hsum <;> omega
    · simp only [dvd_refl, if_true] at hsum
      split at hsum <;> omega
  · have ha' : ¬ 3 ∣ a := fun h => hna (h.trans hd)
    have hb' : ¬ 3 ∣ b := fun h => hna (h.trans he)
    have hsum := congrArg (· % 3) hs
    rw [Nat.add_mod (1 + a^2) (b^2), Nat.add_mod 1 (a^2), ha3, hb3] at hsum
    simp only [ha', hb', if_false] at hsum
    exact hna (Nat.dvd_iff_mod_eq_zero.mpr (by omega))

private lemma no_four_divisor_of_sum {n x : ℕ} (hx : x % 2 = 1) (hn : 4 ∣ n)
    (hs : n = 21 + x^2) : False := by
  have hn4 := Nat.dvd_iff_mod_eq_zero.mp hn
  have hf := congrArg (fun d : ℕ => d % 4) hs
  change n % 4 = (21 + x ^ 2) % 4 at hf
  rw [Nat.add_mod, sq_mod_four_of_odd x hx, hn4] at hf
  norm_num at hf

theorem four_even_second {n a b : ℕ} (ha : 2 < a) (hab : a < b)
    (h2 : 2 ∣ n) (hd : a ∣ n) (he : b ∣ n)
    (hp : ∀ d, d ∣ n → 0 < d → d < b → d = 1 ∨ d = 2 ∨ d = a)
    (hs : n = 5 + a^2 + b^2) : n = 130 := by
  have hn2 := Nat.dvd_iff_mod_eq_zero.mp h2
  have hsum := congrArg (fun d : ℕ => d % 2) hs
  change n % 2 = (5 + a^2 + b^2) % 2 at hsum
  rw [Nat.add_mod (5 + a^2), Nat.add_mod 5 (a^2), sq_mod_two, sq_mod_two, hn2] at hsum
  have ham := Nat.mod_lt a (by decide : 0 < 2)
  have hbm := Nat.mod_lt b (by decide : 0 < 2)
  by_cases hEven : 2 ∣ a
  · obtain ⟨c, hc⟩ := hEven
    have hcn : c ∣ n := (dvd_mul_left c 2).trans (hc ▸ hd)
    have hcases := hp c hcn (by omega) (by omega)
    have ha4 : a = 4 := by omega
    have hb1 : b % 2 = 1 := by
      rw [ha4] at hsum
      omega
    exact False.elim (no_four_divisor_of_sum hb1 (ha4 ▸ hd) (by simpa [ha4] using hs))
  · have ha1 : a % 2 = 1 := by
      rw [Nat.dvd_iff_mod_eq_zero] at hEven
      omega
    have hb0 : b % 2 = 0 := by
      rw [ha1] at hsum
      omega
    obtain ⟨c, hc⟩ := Nat.dvd_iff_mod_eq_zero.mpr hb0
    have hcn : c ∣ n := (dvd_mul_left c 2).trans (hc ▸ he)
    rcases hp c hcn (by omega) (by omega) with h | h | h
    · omega
    · have hb4 : b = 4 := by omega
      exact False.elim (no_four_divisor_of_sum ha1 (hb4 ▸ he) (by simpa [hb4, Nat.add_comm (5 + a ^ 2), Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs))
    · have hb2 : b = 2*a := by omega
      have hwrite : n = 5 + a*(5*a) := by rw [hs,hb2]; ring
      have ha5 : a ∣ 5 := by
        rw [hwrite] at hd
        exact (Nat.dvd_add_iff_left (dvd_mul_right a (5*a))).mpr hd
      have haeq : a = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ha5 |>.resolve_left (by omega)
      rw [hs,hb2,haeq]
      decide

private lemma even_of_four {n a b c : ℕ} (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n)
    (hs : n = 1 + a^2 + b^2 + c^2) : 2 ∣ n := by
  by_contra hn
  have odd (d : ℕ) (hd : d ∣ n) : d % 2 = 1 := by
    have hb := Nat.mod_lt d (by decide : 0 < 2)
    by_contra h
    exact hn ((Nat.dvd_iff_mod_eq_zero.mpr (by omega)).trans hd)
  have h := congrArg (fun d : ℕ => d % 2) hs
  change n % 2 = (1 + a^2 + b^2 + c^2) % 2 at h
  rw [Nat.add_mod (1 + a^2 + b^2), Nat.add_mod (1 + a^2),
      Nat.add_mod 1, sq_mod_two, sq_mod_two, sq_mod_two,
      odd a ha, odd b hb, odd c hc] at h
  exact hn (Nat.dvd_iff_mod_eq_zero.mpr (by omega))

theorem classify_prefix {n : ℕ} (hn : 0 < n) (L : List ℕ) (hlen : L.length ≤ 4)
    (hs : L.Pairwise (· < ·))
    (hd : ∀ d ∈ L, d ∣ n)
    (hp : ∀ d x, d ∣ n → 0 < d → x ∈ L → d < x → d ∈ L)
    (hw : n = (L.map fun d => d^2).sum) : n = 1 ∨ n = 130 := by
  cases L with
  | nil => simp at hw; omega
  | cons u tail =>
    have hu : u = 1 := by
      by_contra hne
      have hlt : 1 < u := by
        have hpos := Nat.pos_of_dvd_of_pos (hd u (by simp)) hn
        omega
      rcases List.mem_cons.mp (hp 1 u (one_dvd n) (by decide) (by simp) hlt) with he | he
      · exact hne he.symm
      · exact (List.pairwise_cons.mp hs).1 1 he |>.not_ge hlt.le
    subst u
    rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    · left
      simpa using hw
    · exfalso
      exact no_two ((List.pairwise_cons.mp hs).1 a (by simp)) (hd a (by simp))
        (by simpa [add_comm] using hw)
    · exfalso
      have ha : 1 < a := (List.pairwise_cons.mp hs).1 a (by simp)
      have hab : a < b := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 b (by simp)
      refine no_three ha hab (hd a (by simp)) (hd b (by simp)) ?_ ?_
      · intro d hdn hpos hlt
        have hm := hp d b hdn hpos (by simp) hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      · simpa [add_assoc, add_comm, add_left_comm] using hw
    · have ha : 1 < a := (List.pairwise_cons.mp hs).1 a (by simp)
      have hab : a < b := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 b (by simp)
      have hac : a < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
      have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).1 c (by simp)
      have hw' : n = 1 + a^2 + b^2 + c^2 := by
        simpa [add_assoc, add_comm, add_left_comm] using hw
      have h2 := even_of_four (hd a (by simp)) (hd b (by simp)) (hd c (by simp)) hw'
      have ha2 : a = 2 := by
        by_contra hne
        have hm := hp 2 a h2 (by decide) (by simp) (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      subst a
      right
      refine four_even_second hab hbc h2 (hd b (by simp)) (hd c (by simp)) ?_ ?_
      · intro d hdn hpos hlt
        have hm := hp d c hdn hpos (by simp) hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      · simpa using hw'
    · simp at hlen
      omega

private theorem twice_small_le (n : ℕ) (hn : 0 < n) :
    2 * (n.divisors.filter (fun d => d^2 < n)).card ≤ n.divisors.card := by
  let small := n.divisors.filter (fun d => d^2 < n)
  let large := n.divisors.filter (fun d => n < d^2)
  have inj : (small : Set ℕ).InjOn (fun d => n / d) := by
    intro a ha b hb he
    have ha' := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
    have hb' := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1
    simpa only [Nat.div_div_self ha' hn.ne', Nat.div_div_self hb' hn.ne']
      using congrArg (fun x : ℕ => n / x) he
  have maps : Set.MapsTo (fun d => n / d) (small : Set ℕ) (large : Set ℕ) := by
    intro d hd
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hmem
    have hprod := Nat.mul_div_cancel' hdvd
    have hz := Nat.pos_of_dvd_of_pos hdvd hn
    have hd' : d < n / d := by
      by_contra! h
      have hle := Nat.mul_le_mul_left d h
      rw [hprod, ← pow_two] at hle
      exact hlt.not_ge hle
    have hc := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdvd) hn
    have hineq := Nat.mul_lt_mul_of_pos_right hd' hc
    rw [hprod, ← pow_two] at hineq
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn.ne'⟩, hineq⟩
  have hcard := Finset.card_le_card_of_injOn _ maps inj
  have hdis : Disjoint small large := Finset.disjoint_left.mpr (by
    intro d hs hl
    exact (Finset.mem_filter.mp hs).2.not_ge (Finset.mem_filter.mp hl).2.le)
  have hsub : small ∪ large ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd <;> exact (Finset.mem_filter.mp hd).1
  have hlim := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hlim
  change 2*small.card ≤ n.divisors.card
  omega

private theorem square_lt_sum_of_mem {L : List ℕ} (hlen : 2 ≤ L.length)
    (hp : ∀ d ∈ L, 0 < d) {x : ℕ} (hx : x ∈ L) :
    x^2 < (L.map fun d => d^2).sum := by
  rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
  · simp at hlen
  · simp at hlen
  have ha := pow_pos (hp a (by simp)) 2
  have hb := pow_pos (hp b (by simp)) 2
  simp only [List.mem_cons] at hx
  simp only [List.map_cons, List.sum_cons]
  rcases hx with rfl | rfl | hx
  · omega
  · omega
  · have hm : x^2 ∈ L.map (fun d => d^2) := List.mem_map.mpr ⟨x,hx,rfl⟩
    have hs := List.le_sum_of_mem hm
    omega

theorem twice_prefix_len_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n.divisors.card) (h2 : 2 ≤ k)
    (hw : n = (((n.divisors.sort (· ≤ ·)).take k).map fun d => d^2).sum) :
    2 * k ≤ n.divisors.card := by
  let L := (n.divisors.sort (· ≤ ·)).take k
  have hlen : L.length = k := by simp [L, min_eq_left hk]
  have hnd : L.Nodup := (Finset.sort_nodup _ _).take
  have hmem : ∀ d ∈ L, d ∈ n.divisors := by
    intro d hd
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hd)
  have hsub : L.toFinset ⊆ n.divisors.filter (fun d => d^2 < n) := by
    intro d hd
    have hm := List.mem_toFinset.mp hd
    refine Finset.mem_filter.mpr ⟨hmem d hm, ?_⟩
    rw [hw]
    exact square_lt_sum_of_mem (hlen ▸ h2) (fun x hx =>
      Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (hmem x hx)) hn) hm
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, hlen] at hcard
  exact (Nat.mul_le_mul_left 2 hcard).trans (twice_small_le n hn)

theorem divisor_count_le_two_pow (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ 2^n.primeFactorsList.length := by
  have aux (L : List ℕ) (h : ∀ p ∈ L, Nat.Prime p) : L.prod.divisors.card ≤ 2^L.length := by
    induction L with
    | nil => simp
    | cons p L ih =>
      have hp := h p (by simp)
      have hL : ∀ q ∈ L, Nat.Prime q := fun q hq => h q (by simp [hq])
      have hpos : 0 < L.prod := List.prod_pos (fun q hq => (hL q hq).pos)
      have sub : (p*L.prod).divisors ⊆ (p.divisors.product L.prod.divisors).image
          (fun v => v.1*v.2) := by
        intro d hd
        obtain ⟨a,b,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
        exact Finset.mem_image.mpr ⟨(a,b),
          Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hp.ne_zero⟩,
            Nat.mem_divisors.mpr ⟨hb,hpos.ne'⟩⟩, he.symm⟩
      simp only [List.prod_cons, List.length_cons, pow_succ']
      calc
        (p*L.prod).divisors.card ≤ ((p.divisors.product L.prod.divisors).image
            (fun v => v.1*v.2)).card := Finset.card_le_card sub
        _ ≤ p.divisors.card * L.prod.divisors.card := by
          simpa using Finset.card_image_le (s := p.divisors.product L.prod.divisors)
            (f := fun v => v.1*v.2)
        _ ≤ 2*2^L.length := by
          have hp2 : p.divisors.card = 2 := by simp [hp.divisors, Ne.symm hp.ne_one]
          rw [hp2]
          exact Nat.mul_le_mul_left 2 (ih hL)
  convert aux n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) using 1
  rw [Nat.prod_primeFactorsList hn]

theorem small_multiplicity {n k : ℕ} (hr : n.primeFactorsList.length ≤ 3)
    (hk : k ≤ n.divisors.card)
    (hw : n = (((n.divisors.sort (· ≤ ·)).take k).map fun d => d^2).sum) :
    n = 0 ∨ n = 1 ∨ n = 130 := by
  by_cases hn : n = 0
  · exact Or.inl hn
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hk4 : k ≤ 4 := by
    by_cases h : 2 ≤ k
    · have he := twice_prefix_len_le hn' hk h hw
      have hb := (divisor_count_le_two_pow n hn).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
      omega
    · omega
  let full := n.divisors.sort (· ≤ ·)
  let L := full.take k
  let tail := full.drop k
  have hall : full.Pairwise (· < ·) := by
    exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hsplit : (L ++ tail).Pairwise (· < ·) := by simpa [L,tail] using hall
  have hmem : ∀ d ∈ L, d ∣ n := fun d hm =>
    Nat.dvd_of_mem_divisors ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
  have hprefix (d x : ℕ) (hd : d ∣ n) (_ : 0 < d) (hx : x ∈ L) (hlt : d < x) : d ∈ L := by
    have hd' : d ∈ L ++ tail := by
      simpa [L,tail,full] using (Nat.mem_divisors.mpr ⟨hd,hn⟩ : d ∈ n.divisors)
    rcases List.mem_append.mp hd' with h | h
    · exact h
    · exact False.elim ((List.pairwise_append.mp hsplit).2.2 x hx d h |>.not_ge hlt.le)
  have hL : L.length ≤ 4 := (by simpa [L,full,min_eq_left hk] using hk4)
  exact Or.inr (classify_prefix hn' L hL hall.take hmem hprefix hw)

end DivisorPrefix

open OMA.S_mo_509919

/-- The non-unit positive value in the classification is attained. -/
theorem DivisorPrefix.example_130 :
    (130 : ℕ).primeFactorsList.length = 3 ∧
    4 ≤ (130 : ℕ).divisors.card ∧
    130 = sumSqSmallestDivisors 4 130 := by
  constructor
  · have hp : List.Perm ([2,5,13] : List ℕ) (130 : ℕ).primeFactorsList := by
      apply Nat.primeFactorsList_unique (by decide)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    exact hp.length_eq.symm
  · apply Div509.mem_of_cutoff (D := 10)
    · decide +kernel
    · have ha : (Nat.divisors 130).filter (· ≤ 10) = {1,2,5,10} := by decide +kernel
      rw [ha]
      decide +kernel

theorem OMA.solution : OMA.R_mo_509919_R1_H1_R1.H1 := by
  intro n k hr hk hw
  exact DivisorPrefix.small_multiplicity hr hk hw
