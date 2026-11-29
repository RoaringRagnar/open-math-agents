import OMAStatements.S_mo_104081

open OMA.S_mo_104081 Finset
namespace BinomialRatio

private theorem twice {n i : ℕ} (hi : 4*(i+1)≤n) : 2*n.choose i ≤ n.choose (i+1) := by
  refine Nat.le_of_mul_le_mul_right (c:=i+1) ?_ (by omega)
  rw [Nat.choose_succ_right_eq]
  calc
    2*n.choose i*(i+1) = n.choose i*(2*(i+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
private theorem prefixBound {n s : ℕ} (hs : 4*s≤n) :
    ∑ i ∈ range (s+1), n.choose i ≤ 2*n.choose s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    have prev := ih (by omega)
    have step := twice hs
    omega

private theorem fair {n s : ℕ} (hs : s≤n) : mass n (1/2) s = (n.choose s:ℝ)*(1/2)^n := by
  unfold mass
  rw [show 1-(1/2:ℝ)=1/2 by norm_num,mul_assoc,← pow_add,Nat.add_sub_of_le hs]

private theorem fairCDF {j s : ℕ} (hs : 4*s≤j) :
    cdf (j+1) (1/2) s ≤ 2*mass j (1/2) s := by
  have plus : (j+1).choose s ≤ 2*j.choose s := by
    cases s with
    | zero => simp
    | succ t =>
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      have inc := Nat.choose_le_succ_of_lt_half_left (r:=t) (n:=j) (by omega)
      omega
  have lim : (∑ i ∈ range (s+1), (j+1).choose i) ≤ 4*j.choose s := by
    have h := prefixBound (n:=j+1) (s:=s) (by omega)
    omega
  have cr : (∑ i ∈ range (s+1), ((j+1).choose i:ℝ)) ≤ 4*(j.choose s:ℝ) := by exact_mod_cast lim
  unfold cdf
  rw [sum_congr rfl (fun i hi => fair (n:=j+1) (s:=i) (by have := mem_range.mp hi; omega)),
    ← sum_mul,fair (by omega : s≤j),pow_succ]
  have mul := mul_le_mul_of_nonneg_right cr (by positivity : 0≤(1/2:ℝ)^j)
  linarith

private theorem fairCDF_pos (j s : ℕ) : 0<cdf j (1/2) s := by
  unfold cdf
  apply sum_pos'
  · intro i _
    unfold mass
    positivity
  · exact ⟨0,by simp,by rw [fair (Nat.zero_le _),Nat.choose_zero_right]; push_cast; positivity⟩

private theorem expLower {j : ℕ} (hj : 8≤j) : Real.exp (-8) ≤ (1-(4:ℝ)/j)^j := by
  have big : (8:ℝ)≤j := by exact_mod_cast hj
  have pos : (0:ℝ)<j := by linarith
  let x := (4:ℝ)/j
  have hx : 0≤x := by dsimp [x]; positivity
  have half : x≤1/2 := by dsimp [x]; rw [div_le_iff₀ pos]; linarith
  have h : Real.exp (-(2*x)) ≤ 1-x := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have m := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (by linarith : 0≤1-x)
    nlinarith [mul_nonneg hx (show 0≤1-2*x by linarith)]
  have p := pow_le_pow_left₀ (Real.exp_pos _).le h j
  rw [← Real.exp_nat_mul,show (j:ℝ)* -(2*x) = -8 by dsimp [x];field_simp;ring] at p
  exact p

private theorem shifted {j s : ℕ} (hj : 8≤j) (hs : s≤j) :
    Real.exp (-8)*mass j (1/2) s ≤ mass j (1/2+2/j) s := by
  have big : (8:ℝ)≤j := by exact_mod_cast hj
  have pos : (0:ℝ)<j := by linarith
  let q := (1/2:ℝ)-2/j
  have qr : q = (1/2)*(1-4/j) := by dsimp [q]; ring
  have qp : 0≤q := by dsimp [q]; have := (div_le_iff₀ pos).mpr (by linarith : (2:ℝ)≤1/2*j); linarith
  have upper : q ≤ 1/2+2/j := by dsimp [q]; have := div_pos (by norm_num : (0:ℝ)<2) pos; linarith
  have low := expLower hj
  calc
    _ ≤ (j.choose s:ℝ)*q^j := by
      rw [fair hs,qr,mul_pow]
      have hh := mul_le_mul_of_nonneg_left low (by positivity : 0≤(j.choose s:ℝ)*(1/2:ℝ)^j)
      linarith
    _ = (j.choose s:ℝ)*q^s*q^(j-s) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hs]
    _ ≤ _ := by
      unfold mass
      rw [show 1-((1/2:ℝ)+2/j)=q by dsimp [q]; ring]
      gcongr

theorem linearLower {j : ℕ} (hj : 8≤j) :
    ((j/4+1:ℕ):ℝ)*(Real.exp (-8)/2) ≤ ratioSum j (1/2+2/j) (1/2) := by
  have term (s : ℕ) (hs : s≤j/4) :
      Real.exp (-8)/2 ≤ mass j (1/2+2/j) s / cdf (j+1) (1/2) s := by
    apply (le_div_iff₀ (fairCDF_pos ..)).mpr
    have h1 := mul_le_mul_of_nonneg_left (fairCDF (by omega : 4*s≤j)) (Real.exp_pos (-8)).le
    have h2 := shifted hj (show s≤j by omega)
    linarith
  unfold ratioSum
  calc
    _ = ∑ _s ∈ range (j/4+1), Real.exp (-8)/2 := by simp
    _ ≤ ∑ s ∈ range (j/4+1), mass j (1/2+2/j) s / cdf (j+1) (1/2) s :=
      sum_le_sum fun s h => term s (by have := mem_range.mp h;omega)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i hi _
      have pos : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
      have big : (8:ℝ)≤j := by exact_mod_cast hj
      have small : (2:ℝ)/j≤1/2 := (div_le_iff₀ pos).mpr (by linarith)
      apply div_nonneg _ (fairCDF_pos ..).le
      unfold mass
      have remain : (0:ℝ)≤1-(1/2+2/j) := by linarith
      positivity

/-- On this family the sum has order j. Thus a reciprocal-gap factor is
already necessary at sample sizes proportional to the reciprocal gap. -/
theorem linearUpper {j : ℕ} (hj : 8≤j) :
    ratioSum j (1/2+2/j) (1/2) ≤ (j+1:ℝ)*(2*Real.exp 4) := by
  have big : (8:ℝ)≤j := by exact_mod_cast hj
  have pos : (0:ℝ)<j := by linarith
  have small : (2:ℝ)/j≤1/2 := (div_le_iff₀ pos).mpr (by linarith)
  have gap := div_pos (by norm_num : (0:ℝ)<2) pos
  have power : (1+(4:ℝ)/j)^j ≤ Real.exp 4 := by
    have h : 1+(4:ℝ)/j ≤ Real.exp (4/j) := by linarith [Real.add_one_le_exp (4/(j:ℝ))]
    have hh := pow_le_pow_left₀ (by positivity) h j
    rwa [← Real.exp_nat_mul,show (j:ℝ)*(4/j)=4 by field_simp] at hh
  have term (s : ℕ) (hs : s≤j) :
      mass j (1/2+2/j) s / cdf (j+1) (1/2) s ≤ 2*Real.exp 4 := by
    have up : mass j (1/2+2/j) s ≤ Real.exp 4*mass j (1/2) s := by
      calc
        _ ≤ (j.choose s:ℝ)*(1/2+2/j)^s*(1/2+2/j)^(j-s) := by unfold mass;gcongr <;> linarith
        _ = (j.choose s:ℝ)*(1/2:ℝ)^j*(1+4/j)^j := by
          rw [mul_assoc,← pow_add,Nat.add_sub_of_le hs,show (1/2:ℝ)+2/j=(1/2)*(1+4/j) by ring,mul_pow,mul_assoc]
        _ ≤ _ := by
          rw [fair hs,mul_comm (Real.exp 4)]
          exact mul_le_mul_of_nonneg_left power (by positivity)
    have mid : mass (j+1) (1/2) s ≤ cdf (j+1) (1/2) s := by
      unfold cdf
      apply single_le_sum _ (show s∈range (s+1) by simp)
      intro i _
      unfold mass
      positivity
    have half : mass j (1/2) s ≤ 2*mass (j+1) (1/2) s := by
      rw [fair hs,fair (by omega : s≤j+1),pow_succ]
      have inc : (j.choose s:ℝ) ≤ (j+1).choose s := by exact_mod_cast Nat.choose_le_succ j s
      have h := mul_le_mul_of_nonneg_right inc (by positivity : 0≤(1/2:ℝ)^j)
      linarith
    apply (div_le_iff₀ (fairCDF_pos ..)).mpr
    have lower := mul_le_mul_of_nonneg_left (show mass j (1/2) s ≤ 2*cdf (j+1) (1/2) s by linarith) (Real.exp_pos 4).le
    linarith
  calc
    _ ≤ ∑ _s ∈ range (j+1), 2*Real.exp 4 := sum_le_sum fun s hs => term s (by have := mem_range.mp hs;omega)
    _ = _ := by simp

end BinomialRatio

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104081.main) := by
  rintro ⟨C,hC,j₀,bound⟩
  have ep := Real.exp_pos (-8)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(1+C)/Real.exp (-8) + (j₀:ℝ)+8)
  have hpart : 0 < 2*(1+C)/Real.exp (-8) := by positivity
  have bj : (j₀:ℝ) < k := by linarith
  have bk : (8:ℝ) < k := by linarith
  have jj : j₀ ≤ 4*k := by
    have : j₀<k := by exact_mod_cast bj
    omega
  have kj : 8≤4*k := by
    have : 8<k := by exact_mod_cast bk
    omega
  let j := 4*k
  have big : (8:ℝ) ≤ j := by exact_mod_cast kj
  have pos : (0:ℝ)<j := by linarith
  have d : 0 < (2:ℝ)/j := by positivity
  have sm : (2:ℝ)/j<1/2 := (div_lt_iff₀ pos).mpr (by linarith)
  have threshold : 1 / ((1/2:ℝ)+2/j-1/2) < j := by
    rw [add_sub_cancel_left,div_div_eq_mul_div]
    linarith
  have hb := bound j (1/2+2/j) (1/2) jj (by norm_num) (by linarith) (by linarith) threshold
  have ex : Real.exp (-((1/2:ℝ)+2/j-1/2)^2*j) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) pos.le)
  have cap := mul_le_mul_of_nonneg_left ex hC.le
  have low := BinomialRatio.linearLower (j:=j) kj
  have div : j/4=k := by dsimp [j]; omega
  rw [div,Nat.cast_add,Nat.cast_one] at low
  have many : 2*(1+C) < (k:ℝ)*Real.exp (-8) :=
    (div_lt_iff₀ ep).mp (by linarith)
  linarith
