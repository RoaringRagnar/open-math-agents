import OMAReductions.R_OeisA120424_conjecture2_R2
import Mathlib.Tactic

/-! Difference identities for the half-Fibonacci sequence. -/
namespace A120424Power

open OeisA120424

def x (i : ℕ) : ℕ := f (a i)

def gap (i : ℕ) : ℤ := (x (i+1) : ℤ) - x i

theorem next_a (i : ℕ) : a (i+2) = x (i+1) + x i := rfl

theorem odd_update (i : ℕ) (h : a (i+2) % 2 ≠ 0) : gap (i+1) = (x i : ℤ) := by
  have hsum : x (i+2) = x (i+1) + x i := by
    change f (a (i+2)) = _
    rw [f, if_neg h, next_a]
  unfold gap
  rw [hsum, Nat.cast_add]
  ring

theorem even_update (i : ℕ) (h : a (i+2) % 2 = 0) : 2 * gap (i+1) = -gap i := by
  have hsum : 2 * x (i+2) = x (i+1) + x i := by
    change 2 * f (a (i+2)) = _
    simp only [f, h, if_true]
    have hn := next_a i
    omega
  have hx : 2 * (x (i+2) : ℤ) = (x (i+1) : ℤ) + x i := by exact_mod_cast hsum
  change 2 * ((x (i+2) : ℤ) - x (i+1)) = -((x (i+1) : ℤ) - x i)
  omega

theorem not_both_even (i : ℕ) : ¬ (x i % 2 = 0 ∧ x (i+1) % 2 = 0) := by
  induction i with
  | zero => decide
  | succ i ih =>
    intro pair
    have he : x (i+1) % 2 = 0 := pair.1
    have ho : x i % 2 ≠ 0 := fun hh => ih ⟨hh, he⟩
    have hs : a (i+2) % 2 ≠ 0 := by rw [next_a]; omega
    have hx : x (i+2) = a (i+2) := by simp [x, f, hs]
    have he2 : x (i+2) % 2 = 0 := pair.2
    rw [hx] at he2
    exact hs he2

theorem absolute_even_update (i : ℕ) (h : a (i+2) % 2 = 0) :
    2 * (gap (i+1)).natAbs = (gap i).natAbs := by
  have hf := congrArg Int.natAbs (even_update i h)
  simpa [Int.natAbs_mul] using hf

theorem step_down (i d : ℕ)
    (h : gap i = (2 : ℤ) ^ (d+1) ∨ gap i = -(2 : ℤ) ^ (d+1)) :
    (gap (i+1) = (2 : ℤ) ^ d ∨ gap (i+1) = -(2 : ℤ) ^ d) ∧ a (i+2) % 2 = 0 := by
  have hp : (2 : ℤ) ^ (d+1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ, mul_comm]
  have hgap_even : ∃ v : ℤ, gap i = 2 * v := by
    rcases h with h | h
    · exact ⟨(2 : ℤ) ^ d, h.trans hp⟩
    · exact ⟨-((2 : ℤ) ^ d), by rw [h, hp]; ring⟩
  obtain ⟨v, hv⟩ := hgap_even
  have he : a (i+2) % 2 = 0 := by
    rw [next_a]
    unfold gap at hv
    omega
  have hu := even_update i he
  refine ⟨?_, he⟩
  rcases h with h | h
  · right
    rw [h, hp] at hu
    omega
  · left
    rw [h, hp] at hu
    omega

theorem to_unit_gap (i d : ℕ)
    (h : gap i = (2 : ℤ) ^ (d+1) ∨ gap i = -(2 : ℤ) ^ (d+1)) :
    (gap (i+d+1) = 1 ∨ gap (i+d+1) = -1) ∧ a (i+d+2) % 2 = 0 := by
  induction d generalizing i with
  | zero => simpa using step_down i 0 h
  | succ d ih =>
    have hnext := (step_down i (d+1) h).1
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (i+1) hnext

theorem neighbor_of_even_unit_gap (i : ℕ)
    (he : a (i+1) % 2 = 0) (hg : gap i = 1 ∨ gap i = -1) :
    a (i+2) = a (i+1) + 1 ∨ a (i+1) = a (i+2) + 1 := by
  have ha : a (i+1) = 2 * x (i+1) := by
    simp only [x, f, he, if_true]
    omega
  rw [next_a, ha]
  unfold gap at hg
  omega

theorem neighbor_from_power_of_two (k d : ℕ) (hp : x k = 2 ^ (d+1)) :
    a (((k+1)+d+2)+1) = a ((k+1)+d+2) + 1 ∨
      a ((k+1)+d+2) = a (((k+1)+d+2)+1) + 1 := by
  have he : x k % 2 = 0 := by rw [hp, pow_succ]; omega
  have ho : x (k+1) % 2 ≠ 0 := fun h => not_both_even k ⟨he,h⟩
  have hodd : a (k+2) % 2 ≠ 0 := by rw [next_a]; omega
  have hgap : gap (k+1) = (2 : ℤ) ^ (d+1) := by
    rw [odd_update k hodd]
    exact_mod_cast hp
  obtain ⟨hunit, heven⟩ := to_unit_gap (k+1) d (Or.inl hgap)
  exact neighbor_of_even_unit_gap ((k+1)+d+1) heven hunit

theorem trace_gap (i : ℕ) :
    (gap i).natAbs * 2 ^ i = 2 ∨
      ∃ k d, k+d+1=i ∧ (gap i).natAbs * 2 ^ d = x k := by
  induction i with
  | zero => exact Or.inl (by decide)
  | succ i ih =>
    by_cases ha : a (i+2) % 2 = 0
    · have scale (e : ℕ) : (gap (i+1)).natAbs * 2^(e+1) = (gap i).natAbs * 2^e := by
        calc
          _ = (2 * (gap (i+1)).natAbs) * 2^e := by rw [pow_succ]; ring
          _ = _ := by rw [absolute_even_update i ha]
      rcases ih with h | ⟨k,d,hindex,hvalue⟩
      · exact Or.inl ((scale i).trans h)
      · exact Or.inr ⟨k,d+1,by omega,(scale d).trans hvalue⟩
    · refine Or.inr ⟨i,0,by omega,?_⟩
      simp [odd_update i ha]

private theorem x_at_least_two_pair (i : ℕ) : 2 ≤ x (i+1) ∧ 2 ≤ x (i+2) := by
  induction i with
  | zero => decide
  | succ i ih =>
    change 2 ≤ x (i+2) ∧ 2 ≤ x (i+3)
    refine ⟨ih.2, ?_⟩
    have hsum : 4 ≤ a (i+3) := by
      have ht : a (i+3) = x (i+2) + x (i+1) := next_a (i+1)
      have h1 := ih.1
      have h2 := ih.2
      omega
    unfold x f
    split <;> omega

private theorem x_at_least_two {i : ℕ} (hi : 0 < i) : 2 ≤ x i := by
  cases i with
  | zero => omega
  | succ j => exact (x_at_least_two_pair j).1

private theorem index_le_two_pow (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ]; omega

theorem power_from_late_neighbor (i : ℕ) (hi : 2 ≤ i)
    (hd : a (i+2) = a (i+1) + 1 ∨ a (i+1) = a (i+2) + 1) :
    ∃ k d : ℕ, 0 < d ∧ k+d+1=i ∧ x k=2^d := by
  have hx := x_at_least_two (show 0 < i by omega)
  have hb := next_a i
  have ha : a (i+1) % 2 = 0 := by
    by_contra ho
    have eq : x (i+1) = a (i+1) := by simp [x, f, ho]
    omega
  have heq : a (i+1) = 2 * x (i+1) := by
    simp only [x, f, ha, if_true]
    omega
  have hg : gap i = 1 ∨ gap i = -1 := by
    unfold gap
    omega
  have hunit : (gap i).natAbs = 1 := by rcases hg with hg | hg <;> simp [hg]
  rcases trace_gap i with hinit | ⟨k,d,hindex,hvalue⟩
  · rw [hunit, one_mul] at hinit
    have hz := index_le_two_pow i
    omega
  · rw [hunit, one_mul] at hvalue
    have hp : 0 < d := by
      by_contra! hz
      have hzero : d = 0 := by omega
      have hk : 0 < k := by omega
      have htwo := x_at_least_two hk
      simp [hzero] at hvalue
      omega
    exact ⟨k,d,hp,hindex,hvalue.symm⟩

end A120424Power

open OeisA120424 in
theorem OMA.solution : OMA.R_OeisA120424_conjecture2_R2.H1 := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro h
    obtain ⟨k, e, he, hi, hp⟩ := A120424Power.power_from_late_neighbor i (by omega) h
    exact ⟨k, e, he, by omega, hp⟩
  · rintro ⟨k, e, he, hn', hp⟩
    have hpow : A120424Power.x k = 2 ^ (e - 1 + 1) := by
      simpa only [A120424Power.x, show e - 1 + 1 = e by omega] using hp
    rw [show i + 1 = (k + 1) + (e - 1) + 2 by omega]
    exact A120424Power.neighbor_from_power_of_two k (e - 1) hpow
