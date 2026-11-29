import OMAStatements.S_oeis_a343419

namespace DifferenceDistances
open OMA.S_oeis_a343419

private theorem mem_diff {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : ℤ) :
    z ∈ diffSet n σ ↔ ∃ i j : Fin n, i ≤ j ∧ (σ i : ℤ) - (σ j : ℤ) = z := by
  classical
  simp [diffSet, Prod.exists]

/-- An increasing distance and a decreasing distance cannot both fit an entire
cycle of positions spaced by their greatest common divisor. -/
theorem opposite_distances {n d e : ℕ} (σ : Equiv.Perm (Fin n))
    (hd : 0 < d) (he : 0 < e) (up : (d : ℤ) ∉ diffSet n σ)
    (down : -(e : ℤ) ∉ diffSet n σ) : n ≤ d+e-Nat.gcd d e := by
  let g := Nat.gcd d e
  let a := d/g
  let b := e/g
  have ha : g*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g*b = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ap : 0 < a := Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt hd) (by simpa only [h,Nat.mul_zero] using ha.symm))
  have bp : 0 < b := Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt he) (by simpa only [h,Nat.mul_zero] using hb.symm))
  by_contra! hn
  have top : g*(a+b-1) < n := by simpa only [Nat.mul_sub_one,Nat.mul_add,ha,hb,g] using hn
  have bound (i : Fin (a+b)) : g*i.val < n :=
    (Nat.mul_le_mul_left g (by have := i.isLt; omega : i.val ≤ a+b-1)).trans_lt top
  let value (i : Fin (a+b)) : Fin n := ⟨g*i.val,bound i⟩
  let rank (i : Fin (a+b)) := σ.symm (value i)
  obtain ⟨i,_,low⟩ := Finset.exists_min_image Finset.univ rank
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have edge (j : Fin (a+b)) : (g*i.val : ℤ) - (g*j.val : ℤ) ∈ diffSet n σ := by
    apply (mem_diff σ _).2
    refine ⟨rank i,rank j,low j (Finset.mem_univ _),?_⟩
    simp [rank,value]
  by_cases le : a ≤ i.val
  · let j : Fin (a+b) := ⟨i.val-a, by have := i.isLt; omega⟩
    have h : i.val = j.val+a := by dsimp [j]; omega
    have eq : g*i.val = g*j.val+d := by conv_lhs => rw [h,Nat.mul_add,ha]
    have eq' : (g:ℤ)*i.val = (g:ℤ)*j.val+d := by exact_mod_cast eq
    apply up
    convert edge j using 1 <;> omega
  · let j : Fin (a+b) := ⟨i.val+b, by omega⟩
    have eq : g*j.val = g*i.val+e := by dsimp [j]; rw [Nat.mul_add,hb]
    have eq' : (g:ℤ)*j.val = (g:ℤ)*i.val+e := by exact_mod_cast eq
    apply down
    convert edge j using 1 <;> omega

#print axioms opposite_distances
end DifferenceDistances
