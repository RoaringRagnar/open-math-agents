import OMAStatements.S_mo_444959
open Finset OMA.S_mo_444959

private lemma sumFlat {A B : Type*} [AddMonoid B] (l : List A) (f : A → List B) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private lemma blockRec (t : ℤ) (n : ℕ) :
    signedSum t (n+1) = ∑ j ∈ range (n+1),
      (-((-1:ℤ)^(n+1-j))) * (n+1).choose j * (t+j)^(n+1-j) * signedSum t j := by
  unfold signedSum
  rw [blocks, List.map_flatMap, sumFlat, ← Fin.sum_univ_eq_sum_range,
    ← List.sum_ofFn]
  apply congrArg List.sum
  rw [List.finRange, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have h : n+1-(n+1-j.val)=j.val := by omega
  simp only [List.map_map, Function.comp_def, blockWeight, h, List.sum_map_mul_left]

private lemma signedClosed (t : ℤ) : ∀ n, signedSum t (n+1) = t*(t+n+1)^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [blockRec]
    have hz := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) (Nat.lt_succ_self n)) t
    rw [fwdDiff_iter_eq_sum_shift, sum_range_succ] at hz
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      one_smul, nsmul_eq_mul, zsmul_eq_mul, Pi.zero_apply, Nat.cast_add] at hz
    calc
      _ = ∑ j ∈ range (n+1), -t * (((-1:ℤ)^(n+1-j) * (n+1).choose j) * (t+j)^n) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        cases j with
        | zero =>
          simp [signedSum, blocks, blockWeight, pow_succ, mul_comm, mul_left_comm, mul_assoc]
        | succ j =>
          rw [ih j (by omega)]
          have he : n+1-(j+1)+j=n := by omega
          rw [Nat.cast_succ, ← add_assoc]
          have ep := pow_add (t + (j:ℤ) + 1) (n+1-(j+1)) j
          rw [he] at ep
          rw [ep]
          ring
      _ = _ := by
        rw [← mul_sum]
        push_cast at hz
        linear_combination -t*hz

private lemma prefRec (n k : ℕ) (hk : k ≤ n+1) :
    prefixSum (n+1) k = ∑ j ∈ range (k+1), k.choose j * prefixSum n j := by
  unfold prefixSum
  rw [occupancy, if_pos hk, List.map_flatMap, sumFlat, ← List.sum_toFinset _ List.nodup_range]
  apply sum_congr (by ext x; simp)
  intro j hj
  have hj' : j ≤ k := by simpa using hj
  have h : k-(k-j)=j := by omega
  simp [List.map_map, Function.comp_def, labelings, h, List.sum_map_mul_left]

private lemma binTotal (x : ℤ) (k : ℕ) :
    ∑ j ∈ range (k+1), (k.choose j : ℤ)*x^j = (x+1)^k := by
  simpa [mul_comm] using (add_pow x 1 k).symm

private lemma binMoment (x : ℤ) (k : ℕ) :
    ∑ j ∈ range (k+1+1), (k+1).choose j * (j:ℤ)*x^j = (k+1)*x*(x+1)^k := by
  rw [sum_range_succ', ← binTotal, mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j hj
  have h := congrArg (fun a : ℕ => (a:ℤ)) (Nat.add_one_mul_choose_eq k j)
  push_cast at h ⊢
  rw [pow_succ, ← h]
  ring

private lemma prefOutside (n k : ℕ) (h : n < k) : prefixSum n k = 0 := by
  cases n with
  | zero => simp [prefixSum, occupancy, Nat.ne_of_gt h]
  | succ n => simp [prefixSum, occupancy, Nat.not_le.mpr h]

private lemma prefScaled (n : ℕ) : ∀ k ≤ n+1,
    ((n:ℤ)+1)*prefixSum n k = ((n:ℤ)+1-k)*((n:ℤ)+1)^k := by
  induction n with
  | zero =>
    intro k hk
    interval_cases k <;> norm_num [prefixSum, occupancy, labelings]
  | succ n ih =>
    intro k hk
    by_cases hb : k ≤ n+1
    · have H : ((n:ℤ)+1)*(prefixSum (n+1) k : ℤ) =
          ∑ j ∈ range (k+1), (k.choose j : ℤ)*(((n:ℤ)+1-j)*((n:ℤ)+1)^j) := by
        rw [prefRec n k hb]
        push_cast
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have e := ih j (by have := mem_range.mp hj; omega)
        rw [← e]
        ring
      have hx : (0:ℤ)<(n:ℤ)+1 := by positivity
      cases k with
      | zero =>
        simp at H ⊢
        nlinarith
      | succ k =>
        have B := binTotal ((n:ℤ)+1) (k+1)
        have M := binMoment ((n:ℤ)+1) k
        have E : ((n:ℤ)+1)*prefixSum (n+1) (k+1) =
            ((n:ℤ)+1)*(((n:ℤ)+1)+1)^(k+1) -
            ((k:ℤ)+1)*((n:ℤ)+1)*(((n:ℤ)+1)+1)^k := by
          rw [H, ← B, ← M, mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro j _
          ring
        push_cast at E ⊢
        rw [pow_succ] at E ⊢
        have e : (prefixSum (n+1) (k+1) : ℤ) =
            (((n:ℤ)+1)+1-(k+1))*(((n:ℤ)+1)+1)^k := by
          apply mul_left_cancel₀ hx.ne'
          linear_combination E
        rw [e]
        ring
    · have ek : k=n+2 := by omega
      subst k
      rw [prefOutside _ _ (by omega)]
      push_cast
      ring

theorem OMA.solution : type_of% @OMA.S_mo_444959.main := by
  have hp (n k : ℕ) (hk : k+1 ≤ n+1) : prefixSum n (k+1) = (n-k)*(n+1)^k := by
    have e := prefScaled n (k+1) hk
    have hk' : k≤n := by omega
    have hx : (0:ℤ)<(n:ℤ)+1 := by positivity
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub hk'] at e ⊢
    apply mul_left_cancel₀ hx.ne'
    rw [pow_succ] at e
    linear_combination e
  refine ⟨signedClosed, hp, ?_⟩
  intro n
  rw [signedClosed, hp _ _ (by omega)]
  simp [add_comm, add_left_comm]
