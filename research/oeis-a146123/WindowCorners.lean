import OMAStatements.S_oeis_a146123

namespace A146123Research
open OMA.S_oeis_a146123

/-- Contribution of a coordinate to a length-k interval. -/
private def w (r k i : ℕ) : ℤ := if r ≤ i ∧ i < r+k then 1 else 0

/-- Integer-valued window sum, with no truncated subtraction. -/
def windowSum {n : ℕ} (x : Fin n → Fin n → ℕ) (k r c : ℕ) : ℤ :=
  ∑ p : Fin n × Fin n, w r k p.1 * w c k p.2 * x p.1 p.2

lemma blockSums_iff {n k s : ℕ} (x : Fin n → Fin n → ℕ) :
    BlockSums k s x ↔ ∀ r c, r+k ≤ n → c+k ≤ n → windowSum x k r c = s := by
  unfold BlockSums windowSum
  have h (r c : ℕ) :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
        r ≤ p.1.val ∧ p.1.val < r+k ∧ c ≤ p.2.val ∧ p.2.val < c+k), x p.1 p.2 : ℕ) =
      ∑ p : Fin n × Fin n, if (r ≤ p.1.val ∧ p.1.val < r+k) ∧
          (c ≤ p.2.val ∧ p.2.val < c+k) then x p.1 p.2 else 0 := by
    simp [Finset.sum_filter, and_assoc]
  have g (r c : ℕ) :
      (∑ p : Fin n × Fin n, w r k p.1 * w c k p.2 * (x p.1 p.2 : ℤ)) =
      ((∑ p : Fin n × Fin n, if (r ≤ p.1.val ∧ p.1.val < r+k) ∧
        (c ≤ p.2.val ∧ p.2.val < c+k) then x p.1 p.2 else 0 : ℕ) : ℤ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro p _
    unfold w
    split_ifs <;> simp_all
  simp_rw [h, g, Nat.cast_inj]

private lemma shift (r k i : ℕ) :
    w (r+1) k i - w r k i =
      (if i=r+k then 1 else 0) - (if i=r then 1 else 0) := by
  unfold w
  split_ifs <;> omega

private def cell {n} (x : Fin n → Fin n → ℕ) (u v : Fin n) (p : Fin n × Fin n) : ℤ :=
  if p=(u,v) then x p.1 p.2 else 0

private lemma cell_sum {n} (x : Fin n → Fin n → ℕ) (u v : Fin n) :
    ∑ p, cell x u v p = x u v := by simp [cell]

/-- Taking one finite difference in each direction leaves just the four corner entries. -/
theorem mixed_difference {n k r c : ℕ} (x : Fin n → Fin n → ℕ)
    (hr : r+k < n) (hc : c+k < n) :
    windowSum x k (r+1) (c+1) - windowSum x k (r+1) c -
      windowSum x k r (c+1) + windowSum x k r c =
    (x ⟨r+k,hr⟩ ⟨c+k,hc⟩ : ℤ) - x ⟨r+k,hr⟩ ⟨c,by omega⟩ -
      x ⟨r,by omega⟩ ⟨c+k,hc⟩ + x ⟨r,by omega⟩ ⟨c,by omega⟩ := by
  conv_rhs => simp only [← cell_sum (x := x)]
  simp only [windowSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = (w (r+1) k p.1 - w r k p.1) * (w (c+1) k p.2 - w c k p.2) * x p.1 p.2 := by ring
    _ = _ := by
      rw [shift, shift]
      simp only [cell, Prod.ext_iff, Fin.ext_iff]
      split_ifs <;> simp_all

/-- The boundary windows and the four-corner identities characterize all window sums. -/
theorem boundary_iff {n k s : ℕ} (x : Fin n → Fin n → ℕ) (hk : k ≤ n) :
    BlockSums k s x ↔
      (∀ r, r+k ≤ n → windowSum x k r 0 = s) ∧
      (∀ c, c+k ≤ n → windowSum x k 0 c = s) ∧
      (∀ r c (hr : r+k < n) (hc : c+k < n),
        x ⟨r+k,hr⟩ ⟨c+k,hc⟩ + x ⟨r,by omega⟩ ⟨c,by omega⟩ =
        x ⟨r+k,hr⟩ ⟨c,by omega⟩ + x ⟨r,by omega⟩ ⟨c+k,hc⟩) := by
  rw [blockSums_iff]
  constructor
  · intro h
    refine ⟨fun r hr => h r 0 hr (by omega), fun c hc => h 0 c (by omega) hc, ?_⟩
    intro r c hr hc
    have e := mixed_difference x hr hc
    rw [h (r+1) (c+1) (by omega) (by omega), h (r+1) c (by omega) (by omega),
      h r (c+1) (by omega) (by omega), h r c (by omega) (by omega)] at e
    omega
  · rintro ⟨row, col, corners⟩ r
    induction r with
    | zero => exact fun c _ hc => col c hc
    | succ r ih =>
      intro c
      induction c with
      | zero => exact fun hr _ => row _ hr
      | succ c jc =>
        intro hr hc
        have e := mixed_difference (k := k) (r := r) (c := c) x (by omega) (by omega)
        have t := corners r c (by omega) (by omega)
        have p := ih (c+1) (by omega) hc
        have q := ih c (by omega) (by omega)
        have z := jc hr (by omega)
        omega

#print axioms mixed_difference
#print axioms boundary_iff
end A146123Research
