import OMAStatements.S_mo_129342
open Matrix OMA.S_mo_129342 Finset

private lemma inverseComm {n : Type*} [Fintype n] [DecidableEq n]
    (J A : Matrix n n ℝ) (h : Commute J A) : Commute J A⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  by_cases hu : IsUnit A
  · obtain ⟨u,rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hu]; exact Commute.zero_right _

private lemma forced (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (i : Fin n) :
    covariance (realify A B) a (.inl i) (.inr i)=0 := by
  let J : Matrix (V n) (V n) ℝ := fromBlocks 0 (-1) 1 0
  let H := realify A B
  let C := covariance H a
  have hH : Commute J H := by
    change J*H=H*J
    simp [J,H,realify,fromBlocks_multiply]
  have hT : Commute J H.transpose := by
    change J*H.transpose=H.transpose*J
    simp [J,H,realify,fromBlocks_transpose,fromBlocks_multiply]
  have hC : Commute J C := (Commute.one_right J).sub_right
    ((hT.mul_right (inverseComm _ _ ((hH.mul_right hT).add_right ((Commute.one_right J).smul_right a)))).mul_right hH)
  have hs : C.transpose=C := by simp [C,covariance,transpose_nonsing_inv,Matrix.mul_assoc]
  have e := congrFun (congrFun hC.eq (Sum.inl i)) (Sum.inl i)
  have e' := congrFun (congrFun hs (Sum.inl i)) (Sum.inr i)
  change C (.inr i) (.inl i) = C (.inl i) (.inr i) at e'
  simp [J,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply] at e
  change C (.inl i) (.inr i)=0
  linarith

private abbrev I := Fin 6
private abbrev W := V 6

/-- Orientation of two disjoint directed triangles. -/
private def orient : Matrix I I ℚ := fun i j =>
  if i=j then 0 else if i.val/3=j.val/3 then
    (if (j.val+3-i.val%3)%3=1 then 2 else -2)
  else if i.val < 3 then 1 else -1

private def R : Matrix I I ℚ := fun i j => if i=j then 11 else 1
private def Hq : Matrix W W ℚ := fromBlocks R (-orient) orient R

private def S : Matrix I I ℚ := fun i j =>
  (if i=j then 1122658 else if i.val/3=j.val/3 then -186786 else -103597)/92344772
private def T : Matrix I I ℚ := fun i j =>
  (if i.val/3=j.val/3 then -231760 else -103597)*orient i j/92344772
private def Q : Matrix W W ℚ := fromBlocks S (-T) T S

private noncomputable abbrev liftQ : Matrix W W ℚ →+* Matrix W W ℝ := (Rat.castHom ℝ).mapMatrix
private noncomputable abbrev Hreal := realify (R.map (Rat.castHom ℝ)) (orient.map (Rat.castHom ℝ))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma rationalCertificate :
    (Hq*Hq.transpose+1)*Q=1 ∧ 1-Hq.transpose*Q*Hq=Q := by
  constructor <;> apply Matrix.ext_iff.mp <;> intro i j <;> rcases i with i|i <;>
    rcases j with j|j <;> revert i j <;> decide +kernel


private lemma realize : covariance Hreal 1=liftQ Q := by
  have hh : liftQ Hq=Hreal := by
    ext i j; cases i <;> cases j <;> first | rfl | exact Rat.cast_neg _
  have ht : liftQ Hq.transpose=Hreal.transpose := by rw [← hh]; rfl
  have e := congrArg liftQ rationalCertificate.1
  have d := congrArg liftQ rationalCertificate.2
  simp only [map_mul,map_add,map_one,map_sub,hh,ht] at e d
  simpa [covariance,Matrix.inv_eq_right_inv e] using d

private def valQ (i j : W) := Q i i*Q j j-Q i j*Q j i
private def opt := valQ (.inl 0) (.inr 1)

/-- Traverse each directed triangle from the real copy to the imaginary copy,
and traverse it in reverse when moving back. -/
private def neighbor (i : I) (step : ℕ) : I :=
  ⟨3*(i.val/3)+(i.val+step)%3,by have := i.isLt; omega⟩
private def best : W → W
  | .inl i => .inr (neighbor i 1)
  | .inr i => .inl (neighbor i 2)

private lemma noPaired (m : W → W) (hm : matching m) (hs : paired m)
    (allBest : ∀ i, valQ i (m i)=opt) : False := by
  have reverseEdge (i j : I) (e : m (.inl i)=.inr j) : m (.inl j)=.inr i := by
    have u := hm.1 (.inl i)
    rw [e] at u
    simpa [OMA.S_mo_129342.flip,u] using hs (.inr j)
  have l0 : ∀ v : W, valQ (.inl 0) v=opt → v=.inr 1 ∨ v=.inr 2 := by decide +kernel
  have l1 : ∀ v : W, valQ (.inl 1) v=opt → v=.inr 0 ∨ v=.inr 2 := by decide +kernel
  have l2 : ∀ v : W, valQ (.inl 2) v=opt → v=.inr 0 ∨ v=.inr 1 := by decide +kernel
  have inj := hm.1.injective
  rcases l0 _ (allBest (.inl 0)) with h|h
  · have g := reverseEdge _ _ h
    rcases l2 _ (allBest (.inl 2)) with e|e
    · exact (by decide +kernel : (Sum.inl (2:I) : W) ≠ .inl 1) (inj (e.trans g.symm))
    · exact (by decide +kernel : (Sum.inl (2:I) : W) ≠ .inl 0) (inj (e.trans h.symm))
  · have g := reverseEdge _ _ h
    rcases l1 _ (allBest (.inl 1)) with e|e
    · exact (by decide +kernel : (Sum.inl (1:I) : W) ≠ .inl 2) (inj (e.trans g.symm))
    · exact (by decide +kernel : (Sum.inl (1:I) : W) ≠ .inl 0) (inj (e.trans h.symm))

theorem OMA.solution : type_of% @OMA.S_mo_129342.main := by
  refine ⟨forced,R.map (Rat.castHom ℝ),orient.map (Rat.castHom ℝ),?_⟩
  change (∀ i j, covariance Hreal 1 i j = 0 ↔ j=flip i) ∧ _
  rw [realize]
  have zm (i j : W) : Q i j=0 ↔ j=OMA.S_mo_129342.flip i := by
    cases i with | inl i | inr i => cases j with | inl j | inr j => revert i j; decide +kernel
  have mcast (i j : W) : minor (liftQ Q) i j=(valQ i j:ℝ) := by
    simp [minor,liftQ,valQ,RingHom.mapMatrix,Matrix.map_apply]
  have pos : 0 < opt := by decide +kernel
  have base : ∀ i j : W, i ≠ j → opt ≤ valQ i j := by decide +kernel
  have bv : ∀ i, valQ i (best i)=opt := by decide +kernel
  refine ⟨fun i j => ?_,fun i j hij => ?_,best,?_,?_,?_⟩
  · change ((Q i j : ℝ)=0) ↔ _
    exact (Rat.cast_eq_zero).trans (zm i j)
  · rw [mcast]; exact_mod_cast pos.trans_le (base _ _ hij)
  · exact ⟨(by decide +kernel : ∀ i, best (best i)=i), (by decide +kernel : ∀ i, best i ≠ i)⟩
  · intro m hm
    unfold costSq
    apply Finset.prod_le_prod
    · intro i _; rw [mcast,bv]; exact_mod_cast pos.le
    · intro i _; rw [mcast,mcast,bv]; exact_mod_cast base i (m i) (hm.2 i).symm
  · intro m hm hs
    unfold costSq
    apply Finset.prod_lt_prod
    · intro i _; rw [mcast,bv]; exact_mod_cast pos
    · intro i _; rw [mcast,mcast,bv]; exact_mod_cast base i (m i) (hm.2 i).symm
    · obtain ⟨i,hi⟩ := not_forall.mp (noPaired m hm hs)
      refine ⟨i,Finset.mem_univ _,?_⟩
      rw [mcast,mcast,bv]
      exact_mod_cast lt_of_le_of_ne (base i (m i) (hm.2 i).symm) (Ne.symm hi)
