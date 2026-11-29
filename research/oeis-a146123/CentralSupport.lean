import OMAReductions.R_oeis_a146123_R1

namespace A146123Research
open OMA.S_oeis_a146123

/-- Occupied interior rows; the first and last three rows are fixed boundaries. -/
def middleRows {n : ℕ} (s : Finset (Fin n × Fin n)) :=
  (s.filter fun p => 3 ≤ p.1.val ∧ p.1.val < n-3).image Prod.fst

def middleCols {n : ℕ} (s : Finset (Fin n × Fin n)) :=
  (s.filter fun p => 3 ≤ p.2.val ∧ p.2.val < n-3).image Prod.snd

private abbrev cornerWindow {n : ℕ} (s : Finset (Fin n × Fin n)) (r c : ℕ) :=
  s.filter fun p => (r ≤ p.1.val ∧ p.1.val < r+(n-3)) ∧
    (c ≤ p.2.val ∧ p.2.val < c+(n-3))

/-- Removing empty middle lines leaves at most eight occupied middle rows and
columns combined, even before checking the local neighbor condition. -/
theorem support_bound {n : ℕ} (hn : 6 ≤ n) (s : Finset (Fin n × Fin n))
    (hw : ∀ r ∈ ({0,3} : Finset ℕ), ∀ c ∈ ({0,3} : Finset ℕ),
      (cornerWindow s r c).card = 4) :
    (middleRows s).card + (middleCols s).card ≤ 8 := by
  let mid (i : Fin n) := 3 ≤ i.val ∧ i.val < n-3
  let inside (r : ℕ) (i : Fin n) := r ≤ i.val ∧ i.val < r+(n-3)
  let a := fun (p : Fin n × Fin n) => if mid p.1 then 1 else 0
  let b := fun (p : Fin n × Fin n) => if mid p.2 then 1 else 0
  let m (r c : ℕ) := fun (p : Fin n × Fin n) =>
    if inside r p.1 ∧ inside c p.2 then 1 else 0
  have rows : (middleRows s).card ≤ ∑ p ∈ s, a p := by
    unfold middleRows
    simp only [a,Finset.sum_boole, Nat.cast_id]
    exact Finset.card_image_le
  have cols : (middleCols s).card ≤ ∑ p ∈ s, b p := by
    unfold middleCols
    simp only [b,Finset.sum_boole, Nat.cast_id]
    exact Finset.card_image_le
  have total (r c : ℕ) (hr : r=0 ∨ r=3) (hc : c=0 ∨ c=3) :
      ∑ p ∈ s, m r c p = 4 := by
    change (∑ p ∈ s, if inside r p.1 ∧ inside c p.2 then 1 else 0) = 4
    rw [Finset.sum_boole]
    exact hw r (by simpa using hr) c (by simpa using hc)
  have point (p : Fin n × Fin n) : a p + b p + (a p + b p) ≤
      (m 0 0 p + m 0 3 p) + (m 3 0 p + m 3 3 p) := by
    have hi := p.1.isLt
    have hj := p.2.isLt
    dsimp [a,b,m,mid,inside]
    split_ifs <;> omega
  have h := Finset.sum_le_sum (s := s) (fun p _ => point p)
  simp only [Finset.sum_add_distrib] at h
  rw [total 0 0 (by simp) (by simp),total 0 3 (by simp) (by simp),
    total 3 0 (by simp) (by simp),total 3 3 (by simp) (by simp)] at h
  omega

/-- The exact predicate on support sets in the official finite-count step. -/
def counted {n : ℕ} (s : Finset (Fin n × Fin n)) : Prop :=
  (∀ t ≤ 3, (cornerWindow s 0 t).card=4 ∧
    ∀ i < 3, (s.filter (fun p => p.1.val=i ∧ t ≤ p.2.val ∧ p.2.val<t+(n-3))).card =
      (s.filter (fun p => p.1.val=i+(n-3) ∧ t ≤ p.2.val ∧ p.2.val<t+(n-3))).card) ∧
    ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

private lemma window_eq {n : ℕ} (s : Finset (Fin n × Fin n)) (r c : ℕ) :
    cornerWindow s r c = (Finset.univ.filter (fun p : Fin n × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r+(n-3) ∧ c ≤ p.2.val ∧ p.2.val < c+(n-3))) ∩ s := by
  ext p
  simp [cornerWindow, and_assoc, and_left_comm, and_comm]

theorem counted_support_bound {n : ℕ} (hn : 6 ≤ n) (s : Finset (Fin n × Fin n))
    (h : counted s) : (middleRows s).card + (middleCols s).card ≤ 8 := by
  obtain ⟨hs,hg⟩ := h
  have masks := (SquareWindows.valid_iff_rowChecks (by omega : 4 ≤ n) s).2
    ⟨fun t ht => ⟨(congrArg Finset.card (window_eq s 0 t)).symm.trans (hs t ht).1, (hs t ht).2⟩,hg⟩
  apply support_bound hn s
  intro r hr c hc
  rw [window_eq]
  exact masks.1 r (by simp at hr; omega) c (by simp at hc; omega)

#print axioms support_bound
#print axioms counted_support_bound
end A146123Research
