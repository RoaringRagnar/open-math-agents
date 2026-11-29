import OMAStatements.S_mo_182845

open OMA.S_mo_182845 Finset Matrix
namespace AlternatingWords

private theorem walks {r s} (c : Bool) (n : ℕ) (q t : State r s) :
    (∑ w : Fin n → Move r s, if readWord c n q w = some t then (1:ℚ) else 0) =
    (transfer r s c ^ n) q t := by
  classical
  induction n generalizing q with
  | zero => simp [readWord,Matrix.one_apply]
  | succ n ih =>
    let indicator (w : Fin (n+1) → Move r s) : ℚ := if readWord c (n+1) q w=some t then 1 else 0
    change (∑ w, indicator w) = _
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Move r s)).sum_comp indicator,Fintype.sum_prod_type]
    calc
      _ = ∑ e : Move r s, if legal c q e then (transfer r s c^n) (advance q e) t else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases ok : legal c q e=true
        · simpa [indicator,Fin.consEquiv,readWord,ok,Fin.tail_cons] using ih (advance q e)
        · simp [indicator,Fin.consEquiv,readWord,ok]
      _ = _ := by
        rw [pow_succ',Matrix.mul_apply]
        change _ = ∑ u : State r s, (∑ e : Move r s, if legal c q e ∧ advance q e=u then (1:ℚ) else 0) *
          (transfer r s c ^ n) u t
        simp only [sum_mul,ite_mul,one_mul,zero_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        by_cases ok : legal c q e=true <;> simp [ok]

private theorem number_eq (r s m n) (c : Bool) : (number r s m c n:ℚ) =
    ∑ a : Fin r, if starts c a then ∑ t : State r s,
      if finishes m a t then (transfer r s c ^ n) (a,∅) t else 0 else 0 := by
  classical
  unfold number
  push_cast
  apply sum_congr rfl
  intro a _
  by_cases start : starts c a=true
  · simp only [start,if_true]
    have atom (w : Fin n → Move r s) :
        (if (readWord c n (a,∅) w).any (finishes m a) then (1:ℚ) else 0) =
        ∑ t : State r s, if finishes m a t then
          (if readWord c n (a,∅) w=some t then 1 else 0) else 0 := by
      cases h : readWord c n (a,∅) w with
      | none => simp
      | some u =>
        simp only [Option.any_some,Option.some.injEq]
        rw [sum_eq_single u]
        · by_cases e : finishes m a u=true <;> simp [e]
        · intro z _ ne; simp [Ne.symm ne]
        · simp
    simp_rw [atom]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    by_cases term : finishes m a t=true
    · simp only [term,if_true]
      exact walks c n (a,∅) t
    · simp [term]
  · simp [start]

open PowerSeries in
private noncomputable def resolvent {ι} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) :
    Matrix ι ι (PowerSeries ℚ) := Matrix.of fun i j => mk fun n => (A^n) i j

open PowerSeries in
private theorem geo {ι} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) :
    (1-(X : PowerSeries ℚ) • A.map C) * resolvent A = 1 := by
  classical
  have recursion : resolvent A = 1 + (X : PowerSeries ℚ) • (A.map C * resolvent A) := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      by_cases e : i=j <;> simp [resolvent,Matrix.one_apply,e,smul_eq_mul,coeff_zero_X_mul]
    | succ n =>
      by_cases e : i=j <;>
        simp [resolvent,smul_eq_mul,coeff_succ_X_mul,Matrix.one_apply,e,pow_succ',Matrix.mul_apply,coeff_C_mul]
  rw [sub_mul,Matrix.one_mul,Matrix.smul_mul]
  exact sub_eq_iff_eq_add.mpr recursion

open PowerSeries in
private theorem detResolvent {ι} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    (K : Matrix ι ι (PowerSeries ℚ)) (hk : K=1-(X : PowerSeries ℚ) • A.map C) :
    K.det • resolvent A = K.adjugate := by
  calc
    K.det • resolvent A = (K.adjugate*K)*resolvent A := by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    _ = K.adjugate := by rw [Matrix.mul_assoc,show K*resolvent A = 1 from hk ▸ geo A,Matrix.mul_one]

open PowerSeries in
private theorem series (r s m) (c : Bool) :
    (mk fun n => (number r s m c n:ℚ)) =
      ∑ a : Fin r, if starts c a then ∑ t : State r s, if finishes m a t then
        resolvent (transfer r s c) (a,∅) t else 0 else 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk,number_eq]
  simp only [map_sum,apply_ite, map_zero, resolvent,Matrix.of_apply,coeff_mk]

open PowerSeries in
private theorem solution (r s m : ℕ) (c : Bool) :
    let K := system r s c
    constantCoeff K.det = 1 ∧
    K.det * (mk fun n => (number r s m c n:ℚ)) =
      ∑ a : Fin r, if starts c a then ∑ u : State r s, if finishes m a u then
        K.adjugate (a,∅) u else 0 else 0 := by
  classical
  dsimp only
  constructor
  · rw [RingHom.map_det]
    have h : (system r s c).map constantCoeff = 1 := by
      apply Matrix.ext
      intro i j
      by_cases e : i=j <;> simp [system,Matrix.one_apply,e,Matrix.map_apply]
    change ((system r s c).map constantCoeff).det = 1
    rw [h,Matrix.det_one]
  · rw [series,Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases start : starts c a=true
    · simp only [start,if_true,Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      by_cases term : finishes m a t=true
      · simp only [term,if_true]
        exact congrArg (fun M : Matrix (State r s) (State r s) (PowerSeries ℚ) => M (a,∅) t)
          (detResolvent (transfer r s c) (system r s c) rfl)
      · simp [term]
    · simp [start]

end AlternatingWords

theorem OMA.solution : type_of% @OMA.S_mo_182845.main := AlternatingWords.solution
