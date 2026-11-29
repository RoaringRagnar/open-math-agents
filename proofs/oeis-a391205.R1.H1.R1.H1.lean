import OMAReductions.R_oeis_a391205_R1_H1_R1
namespace SevenBlocks

private def hit (x : ℕ) : Prop := x % 100 % 10 = 7 ∨ x % 100 / 10 = 7
private instance (x : ℕ) : Decidable (hit x) := by unfold hit; infer_instance

private lemma transfer {x y : ℕ} (h : x ≡ y [MOD 100]) (hy : hit y) : hit x := by
  unfold hit at *
  rw [show x % 100 = y % 100 from h]
  exact hy

private lemma hit_mem (n i : ℕ) (h : hit (n / 10 ^ i)) : 7 ∈ Nat.digits 10 n := by
  rcases h with hu | ht
  · apply OMA.R_oeis_a391205_R1.mem7 i
    omega
  · apply OMA.R_oeis_a391205_R1.mem7 (i+1)
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega

private lemma expansion (B t k : ℕ) : ∃ u : ℕ, (1+B*t)^k =
    1 + B * (k*t + B * (k.choose 2*t^2 + B * (k.choose 3*t^3 + B*u))) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u+(k.choose 3*t^3+B*u)*t, ?_⟩
    rw [pow_succ, hu, Nat.choose_succ_succ k 2, Nat.choose_succ_succ k 1, Nat.choose_one_right]
    ring

private lemma peel (B a x : ℕ) (ha : a < B) : (a+B*x)/B = x := by
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < B), Nat.div_eq_of_lt ha, zero_add]

private lemma top {B a x : ℕ} (hb : 100 ∣ B) (h : hit a) : hit (a+B*x) := by
  apply transfer _ h
  obtain ⟨c,rfl⟩ := hb
  simp [Nat.ModEq, Nat.mul_assoc]

private lemma linear_cert : ∀ u : Fin 100, u.val % 10 ≠ 0 →
    u.val ∉ ({2,4,28,32,65,66} : Finset ℕ) →
    ∃ k : Fin 15, hit (k.val*u.val) := by decide

private lemma cubic_cert : ∀ u : Fin 100, u.val ∈ ({2,4,28,32,65,66} : Finset ℕ) →
    ∃ k : Fin 14, hit (k.val.choose 2*u.val^2) ∨ hit (k.val.choose 3*u.val^3) := by decide

private lemma obstruction (t j : ℕ) (hj : 2 ≤ j) (ht : t % 10 ≠ 0)
    (miss : ∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((1+10^j*t)^k)) :
    t % 100 ∈ ({2,4,28,32,65,66} : Finset ℕ) ∧ 10^j ≤ 78*t^2 := by
  let B := 10^j
  have big : 1 < B := by
    dsimp [B]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have db : 100 ∣ B := by
    exact (by norm_num : 100 ∣ 10^2).trans (pow_dvd_pow 10 hj)
  let u : Fin 100 := ⟨t%100, by omega⟩
  have res : t ≡ u.val [MOD 100] := by simp [u, Nat.ModEq]
  have exceptional : u.val ∈ ({2,4,28,32,65,66} : Finset ℕ) := by
    by_contra h
    obtain ⟨k,hk⟩ := linear_cert u (by dsimp [u]; omega) h
    obtain ⟨z,hz⟩ := expansion B t k.val
    apply miss k.val (by omega)
    apply hit_mem _ j
    change hit ((1+B*t)^k.val / B)
    rw [hz, peel B 1 _ big]
    exact top db (transfer (res.mul_left _) hk)
  refine ⟨exceptional, ?_⟩
  by_contra! small
  obtain ⟨k,hk⟩ := cubic_cert u exceptional
  obtain ⟨z,hz⟩ := expansion B t k.val
  have lim : k.val ≤ 13 := by omega
  have c2 : k.val.choose 2 ≤ 78 := by
    exact (Nat.choose_le_choose 2 lim).trans (by decide)
  have tp : 0 < t := by omega
  have hlarge : 78*t^2 < B := small
  have h1 : k.val*t < B := by
    calc
      k.val*t ≤ 13*t := Nat.mul_le_mul_right _ lim
      _ ≤ 78*t^2 := by nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ t by omega), Nat.mul_le_mul_right t (show 1 ≤ t by omega)]
      _ < B := hlarge
  have h2 : k.val.choose 2*t^2 < B := lt_of_le_of_lt (Nat.mul_le_mul_right _ c2) hlarge
  apply miss k.val (by omega)
  rcases hk with hit2 | hit3
  · apply hit_mem _ (j+j)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    change hit (((1+B*t)^k.val / B) / B)
    rw [hz, peel B 1 _ big, peel B _ _ h1]
    exact top db (transfer ((res.pow 2).mul_left _) hit2)
  · apply hit_mem _ (j+j+j)
    simp only [pow_add, ← Nat.div_div_eq_div_mul]
    change hit ((((1+B*t)^k.val / B) / B) / B)
    rw [hz, peel B 1 _ big, peel B _ _ h1, peel B _ _ h2]
    exact top db (transfer ((res.pow 3).mul_left _) hit3)

end SevenBlocks

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R1.H1 := SevenBlocks.obstruction
