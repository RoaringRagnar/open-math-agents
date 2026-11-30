import OMAReductions.R_oeis_a364201_R1

namespace A364201FreshBinaryBlock

open OMA.S_oeis_a364201

private theorem low_block {b d r : ℕ} (hb : 0 < b) (hr : r < 2^d) :
    bin (r + 2^d*b) = bin b ++ (Nat.digitsAppend 2 d r).reverse := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < (2 : ℕ)) r).mpr hr
  have h : (Nat.digitsAppend 2 d r) ++ Nat.digits 2 b =
      Nat.digits 2 (r + 2^d*b) := by
    unfold Nat.digitsAppend
    rw [Nat.digits_append_zeroes_append_digits (by decide : 1 < (2 : ℕ)) hb]
    rw [Nat.add_sub_cancel' hl]
  unfold bin
  rw [← h,List.reverse_append]

private theorem joined_block (t b : ℕ) :
    bin (b + 2^(Nat.digits 2 b).length*t) = bin t ++ bin b := by
  unfold bin
  rw [← Nat.digits_append_digits (by decide : 0 < (2 : ℕ)),List.reverse_append]

theorem fresh_block {S t : ℕ} (hS : 0<S) (ht : 0<t) :
    ∃ m : ℕ, S < m ∧ List.IsPrefix (bin (S+m)) (bin t ++ bin m) := by
  let k := (Nat.digits 2 S).length
  let P : ℕ := 2^k
  let d := (Nat.digits 2 t).length
  let B : ℕ := 2^d
  let C : ℕ := B-1
  let U : ℕ := t*(P*2)-S
  let b : ℕ := U/C
  let r : ℕ := U%C
  let m : ℕ := r+B*b
  have hSP : S<P := Nat.lt_base_pow_length_digits (by decide : 1<(2:ℕ))
  have hP : 0<P := by dsimp [P]; positivity
  have htB : t<B := Nat.lt_base_pow_length_digits (by decide : 1<(2:ℕ))
  have hBt : B≤2*t := Nat.base_pow_length_digits_le 2 t (by decide) ht.ne'
  have hC : 0<C := by dsimp [C]; omega
  have hBC : B=C+1 := by dsimp [C]; omega
  have hlow : C*P+S ≤ t*(P*2) := calc
    C*P+S ≤ C*P+P := Nat.add_le_add_left hSP.le _
    _ = B*P := by rw [hBC]; ring
    _ ≤ (2*t)*P := Nat.mul_le_mul_right _ hBt
    _ = t*(P*2) := by ring
  have hUp : t*(P*2) ≤ C*(P*2) := Nat.mul_le_mul_right _ (by omega)
  have hPl : P≤b := (Nat.le_div_iff_mul_le hC).mpr (by
    rw [mul_comm P C]
    exact Nat.le_sub_of_add_le hlow)
  have hbP : b<P*2 := (Nat.div_lt_iff_lt_mul hC).mpr (by
    rw [mul_comm (P*2) C]
    dsimp [U]
    omega)
  have hb : 0<b := hP.trans_le hPl
  have hplen : (Nat.digits 2 b).length = k+1 := by
    apply Nat.le_antisymm
    · apply (Nat.digits_length_le_iff (by decide : 1<(2:ℕ)) b).mpr
      simpa only [pow_succ] using hbP
    · apply (Nat.lt_digits_length_iff (by decide : 1<(2:ℕ)) b).mpr
      exact hPl
  have hr : r<B := (Nat.mod_lt U hC).trans (by omega)
  have hUb : r+C*b=U := Nat.mod_add_div U C
  have hm : S+m=b+2^(Nat.digits 2 b).length*t := by
    rw [hplen,pow_succ]
    calc
      S+m = S+(r+C*b)+b := by dsimp [m]; rw [hBC]; ring
      _ = S+U+b := by rw [hUb]
      _ = b+P*2*t := by
        have hsub : S+U=t*(P*2) := by dsimp [U]; omega
        rw [hsub]
        ring
  refine ⟨m, hSP.trans_le (hPl.trans ?_),?_⟩
  · have hm' : b≤B*b := by
      simpa using Nat.mul_le_mul_right b (show 1 ≤ B by omega)
    dsimp [m]
    omega
  · refine ⟨(Nat.digitsAppend 2 d r).reverse,?_⟩
    rw [hm,joined_block,show bin m = _ from low_block hb hr,List.append_assoc]

end A364201FreshBinaryBlock

open OMA.S_oeis_a364201

theorem OMA.solution : OMA.R_oeis_a364201_R1.H1 := by
  intro L hL
  induction L using List.reverseRecOn with
  | nil => exact ⟨1, by simp⟩
  | append_singleton K t ih =>
    have ht : 0 < t := hL t (by simp)
    have hS : 0<(K++[t]).sum := by simp [ht]
    obtain ⟨m,hm,⟨trail,htrail⟩⟩ := A364201FreshBinaryBlock.fresh_block hS ht
    change bin ((K++[t]).sum + m) ++ trail = bin t ++ bin m at htrail
    refine ⟨m,lt_trans hS hm,fun h => (not_le_of_gt hm) (List.le_sum_of_mem h),?_⟩
    refine ⟨K.flatMap bin,trail,?_⟩
    simp only [List.flatMap_append,List.flatMap_singleton]
    simp only [List.append_assoc,htrail]

