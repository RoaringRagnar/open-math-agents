import OMAStatements.S_mo_361699

open OMA.S_mo_361699
namespace SquareRoots
private theorem invariants {K : Type*} [CommRing K] {r s : K} {x : ℕ → K} (h : third r s x) (n) :
    x (n+2)-(r^2+2*s)*x (n+1)+s^2*x n =
      (-s)^n*(x 2-(r^2+2*s)*x 1+s^2*x 0) ∧
    defect r s x n = (s^2)^n*defect r s x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ (-s) n, mul_right_comm,← ih.1]
      change x (n+3) - _ + _ = _
      rw [h n]
      ring
    · rw [pow_succ (s^2) n,mul_right_comm,← ih.2]
      simp only [defect]
      rw [h n]
      ring

private def generated {K : Type*} [CommRing K] (r s u v : K) : ℕ → K
  | 0 => u
  | 1 => v
  | n+2 => r*generated r s u v (n+1)+s*generated r s u v n

private theorem squared {K : Type*} [CommRing K] {r s : K} {y : ℕ → K} (h : second r s y) :
    third r s (fun n => (y n)^2) := by
  intro n
  dsimp
  rw [h (n+1),h n]
  ring

private theorem unique3 {K : Type*} [CommRing K] {r s : K} {x z : ℕ → K}
    (hx : third r s x) (hz : third r s z) (h0 : x 0=z 0) (h1 : x 1=z 1) (h2 : x 2=z 2) :
    ∀ n, x n=z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain small | big := lt_or_ge n 3
    · interval_cases n <;> assumption
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
      rw [hx k,hz k,ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]

private theorem liftRoot {r s : ℝ} {x : ℕ → ℝ} (h : third r s x) {u v : ℝ}
    (u0 : u^2=x 0) (v1 : v^2=x 1) (ok : (r*v+s*u)^2=x 2) :
    ∃ y : ℕ → ℝ, second r s y ∧ ∀ n, (y n)^2=x n := by
  let y := generated r s u v
  have step : second r s y := fun _ => rfl
  exact ⟨y,step,unique3 (squared step) h u0 v1 ok⟩

private theorem criterion {r s : ℝ} {x : ℕ → ℝ} (h : third r s x) (h0 : 0≤x 0) (h1 : 0≤x 1) :
    (∃ y : ℕ → ℝ, second r s y ∧ ∀ n, (y n)^2=x n) ↔ defect r s x 0=0 := by
  constructor
  · rintro ⟨y,step,root⟩
    unfold defect
    simp only [Nat.zero_add,← root]
    rw [step 0]
    ring
  · intro vanishes
    let u := Real.sqrt (x 0)
    let v := Real.sqrt (x 1)
    have u0 : u^2=x 0 := Real.sq_sqrt h0
    have v1 : v^2=x 1 := Real.sq_sqrt h1
    have fact : (x 2-(r*v+s*u)^2)*(x 2-(r*v-s*u)^2)=0 := by
      calc
        _ = defect r s x 0 := by unfold defect; simp only [Nat.zero_add,← u0,← v1]; ring
        _ = 0 := vanishes
    rcases mul_eq_zero.mp fact with a | b
    · exact liftRoot h u0 v1 (by linarith)
    · exact liftRoot h (u:= -u) (by simpa using u0) v1 (by rw [mul_neg,← sub_eq_add_neg];linarith)

private theorem hankel {K : Type*} [CommRing K] {r s : K} {y : ℕ → K} (h : second r s y) :
    y 0*y 2*y 4 - y 0*(y 3)^2 -(y 1)^2*y 4 + 2*y 1*y 2*y 3 -(y 2)^3=0 := by
  rw [h 2,h 1,h 0];ring

private theorem noSigns : ¬∃ (r s : ℂ) (y : ℕ → ℂ), second r s y ∧
    ∀ n, (y n)^2=(periodicRoot n:ℂ)^2 := by
  rintro ⟨r,s,y,h,root⟩
  have options (n) : y n = (periodicRoot n:ℂ) ∨ y n = -(periodicRoot n:ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (root n)
  have v0 := options 0; have v1 := options 1; have v2 := options 2
  have v3 := options 3; have v4 := options 4
  norm_num [periodicRoot] at v0 v1 v2 v3 v4
  have det := hankel h
  rcases v0 with v0|v0 <;> rcases v1 with v1|v1 <;> rcases v2 with v2|v2 <;>
    rcases v3 with v3|v3 <;> rcases v4 with v4|v4 <;> norm_num [v0,v1,v2,v3,v4] at det

end SquareRoots

theorem OMA.solution : type_of% @OMA.S_mo_361699.main := by
  refine ⟨?_,fun r s x h h0 h1 => SquareRoots.criterion h h0 h1,?_,SquareRoots.noSigns⟩
  · intro r s x h n
    obtain ⟨f,d⟩ := SquareRoots.invariants h n
    exact ⟨by linear_combination f,d⟩
  · intro n; simp [periodicRoot]
