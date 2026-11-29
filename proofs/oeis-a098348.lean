import OMAStatements.S_oeis_a098348

open Finset OMA.S_oeis_a098348

namespace HookProof

private theorem choose_moment (r b : ℕ) :
    (∑ l ∈ range (r + b + 1), (r + b).choose l * l.choose b) =
      (r + b).choose b * 2 ^ r := by
  rw [show r + b + 1 = b + (r + 1) by omega, sum_range_add]
  have low : (∑ l ∈ range b, (r + b).choose l * l.choose b) = 0 := by
    apply sum_eq_zero
    intro l hl
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hl)]
  rw [low, zero_add, ← Nat.sum_range_choose, mul_sum]
  apply sum_congr rfl
  intro l _
  simpa using (Nat.choose_mul (n := r+b) (k := b+l) (s := b) (by omega))

/-- The first column accounts for factorizations of a pure prime power. -/
private theorem slots_zero (r : ℕ) :
    (∑ l ∈ range (r+1), (l+1).choose 0 * r.choose l) = 2^r := by
  simp [Nat.sum_range_choose]

private theorem slots_succ (r b : ℕ) :
    (∑ l ∈ range (r+(b+1)+1), (l+1).choose (b+1) * (r+(b+1)).choose l) =
    2^r * ((r+b+2).choose (b+1) + (r+b+1).choose b) := by
  have split (l : ℕ) : (l+1).choose (b+1) * (r+(b+1)).choose l =
      l.choose b * (r+(b+1)).choose l + l.choose (b+1) * (r+(b+1)).choose l := by
    rw [Nat.choose_succ_succ, add_mul]
  simp_rw [split]
  rw [sum_add_distrib]
  have a := choose_moment (r+1) b
  have h := choose_moment r (b+1)
  rw [show r+1+b = r+(b+1) by omega] at a
  simp_rw [mul_comm ((r+(b+1)).choose _) _] at a h
  rw [a,h, Nat.choose_succ_succ (r+b+1) b, pow_succ]
  rw [show r+(b+1) = r+b+1 by omega]
  ring



private theorem binomial_convolution (r i : ℕ) :
    (∑ j ∈ range (r+1), r.choose j * (i+1).choose (j+1)) =
      (r+i+1).choose i := by
  let f := fun j => r.choose j * (i+1).choose (j+1)
  have change_range : (∑ j ∈ range (r+1), f j) = ∑ j ∈ range (i+1), f j := by
    rcases le_total r i with hi | hr
    · apply sum_subset (range_mono (by omega))
      intro j _ outside
      simp only [mem_range] at outside
      simp [f,Nat.choose_eq_zero_of_lt (show r < j by omega)]
    · symm
      apply sum_subset (range_mono (by omega))
      intro j _ outside
      simp only [mem_range] at outside
      simp [f,Nat.choose_eq_zero_of_lt (show i+1 < j+1 by omega)]
  rw [show r+i+1 = r+(i+1) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply change_range.trans
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ i := by simpa using hj
  dsimp [f]
  rw [← Nat.choose_symm (n:=i+1) (k:=j+1) (by omega)]
  congr 2; omega


private theorem onto_eq (m b : ℕ) : ontoWays m b = b.factorial * Nat.stirlingSecond m b := by
  induction m generalizing b with
  | zero => cases b <;> simp [ontoWays]
  | succ m ih =>
    cases b with
    | zero => simp [ontoWays]
    | succ b =>
      simp only [ontoWays, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

private theorem adjacent (m i : ℕ) : ontoWays m i + ontoWays m (i+1) =
    i.factorial * Nat.stirlingSecond (m+1) (i+1) := by
  rw [onto_eq, onto_eq, Nat.factorial_succ, Nat.stirlingSecond_succ_succ]
  ring

private def previous (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => f i

private def weight (r i : ℕ) := (r+i+1).choose i

private theorem slots (r b : ℕ) :
    (∑ l ∈ range (r+b+1), (l+1).choose b * (r+b).choose l) =
    2^r * (weight r b + previous (weight r) b) := by
  cases b with
  | zero => simpa [weight,previous] using slots_zero r
  | succ b => simpa [weight,previous, Nat.add_assoc] using slots_succ r b

private theorem hook_transform (r m : ℕ) : hookCount r m =
    2^r * ∑ i ∈ range (m+1), (i.factorial * Nat.stirlingSecond (m+1) (i+1)) * weight r i := by
  have boundary : ontoWays m (m+1) = 0 := by
    simp [onto_eq, Nat.stirlingSecond_eq_zero_of_lt]
  have slide : (∑ b ∈ range (m+1), ontoWays m b * previous (weight r) b) =
      ∑ i ∈ range (m+1), ontoWays m (i+1) * weight r i := by
    rw [sum_range_succ' (fun b => ontoWays m b * previous (weight r) b),
      sum_range_succ (fun i => ontoWays m (i+1) * weight r i)]
    simp [previous,boundary]
  unfold hookCount
  simp_rw [slots, Nat.mul_left_comm (ontoWays m _) (2^r), ← mul_sum, mul_add]
  rw [sum_add_distrib, slide, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← add_mul, adjacent]

end HookProof

open HookProof

theorem OMA.solution : type_of% @OMA.S_oeis_a098348.main := by
  intro r m
  let w := fun i => i.factorial * Nat.stirlingSecond (m+1) (i+1)
  have expand (j : ℕ) (hj : j ∈ range (r+1)) :
      2^(r-j) * r.choose j * (2^j * ∑ i ∈ range (m+1),
        (i+1).choose (j+1) * i.factorial * Nat.stirlingSecond (m+1) (i+1)) =
      ∑ i ∈ range (m+1), (2^r * w i) * (r.choose j * (i+1).choose (j+1)) := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    have split : 2^(r-j) * 2^j = 2^r := by
      rw [← pow_add, Nat.sub_add_cancel (by simpa using hj)]
    dsimp [w]
    rw [← split]
    ring
  rw [hook_transform]
  rw [sum_congr rfl expand, sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, binomial_convolution]
  dsimp [weight,w]
  ring
