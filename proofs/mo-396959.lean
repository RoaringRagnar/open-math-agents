import OMAStatements.S_mo_396959
open OMA.S_mo_396959 Finset Real Filter Topology

private lemma bounds (m : ℕ) (h : Fin (m+1) → ℝ) (μ s : ℝ)
    (hh : ∀ i, 0 < h i) (hm : hasMean h μ) (hμ : 0 < μ) (hs : 0 < s) :
    exp (-s*μ) ≤ transform h s ∧
    transform h s ≤ exp (-s*μ)+(m:ℝ)*exp (-1)/(s*μ) := by
  let D := ∑ i, h i
  have hD : 0 < D := Finset.sum_pos (fun i _ => hh i) univ_nonempty
  change (∑ i, h i^2)=μ*D at hm
  obtain ⟨j,hj⟩ : ∃ j, μ ≤ h j := by
    by_contra! H
    have e : (∑ i, h i^2) < ∑ i, μ*h i := sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => by simpa [pow_two,mul_comm] using mul_lt_mul_of_pos_left (H i) (hh i))
    rw [← mul_sum] at e
    linarith
  have hjD : h j ≤ D := single_le_sum (fun i _ => (hh i).le) (mem_univ j)
  constructor
  · apply (le_div_iff₀ hD).mpr
    have tangent (i) : (exp (-s*μ)*(1+s*μ))*h i - (s*exp (-s*μ))*h i^2 ≤
        h i*exp (-s*h i) := by
      have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*μ-s*h i))
        (mul_nonneg (hh i).le (exp_pos (-s*μ)).le)
      rw [mul_assoc (h i) (exp (-s*μ)) (exp _),← exp_add,show -s*μ+(s*μ-s*h i) = -s*h i by ring] at e
      linarith only [e]
    have e := sum_le_sum (s:=univ) (fun i _ => tangent i)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hm] at e
    change _ ≤ ∑ i, h i*exp (-s*h i)
    dsimp [D] at *
    linarith only [e]
  · have cell (i) : h i*exp (-s*h i) ≤ exp (-1)/s := by
      apply (le_div_iff₀ hs).mpr
      have e := mul_exp_neg_le_exp_neg_one (s*h i)
      rwa [← neg_mul,show s*h i*exp (-s*h i)=h i*exp (-s*h i)*s by ring] at e
    have tail := sum_le_sum (s:=univ.erase j) (fun i _ => cell i)
    simp only [sum_const,card_erase_of_mem (mem_univ j),card_univ,
      Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul] at tail
    have oneTerm : h j*exp (-s*h j) ≤ D*exp (-s*μ) :=
      mul_le_mul hjD (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le hD.le
    have num : (∑ i, h i*exp (-s*h i)) ≤ D*exp (-s*μ)+(m:ℝ)*(exp (-1)/s) := by
      rw [← sum_erase_add _ _ (mem_univ j)]
      linarith
    apply (div_le_iff₀ hD).mpr
    have hless : μ ≤ D := hj.trans hjD
    have product : (m:ℝ)*(exp (-1)/s) ≤ ((m:ℝ)*exp (-1)/(s*μ))*D := by
      calc
        _ = ((m:ℝ)*exp (-1)/(s*μ))*μ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hless (by positivity)
    linarith only [num,product]

private def spectra (m : ℕ) (s : ℝ) : Set ℝ :=
  {v | ∃ h : Fin (m+1) → ℝ, (∀ i, 0 < h i) ∧ hasMean h 1 ∧ v=transform h s}

private lemma boundedSpectra (m : ℕ) (s : ℝ) (hs : 0 < s) :
    ∀ v ∈ spectra m s, v ≤ exp (-s)+(m:ℝ)*exp (-1)/s := by
  rintro v ⟨h,hh,hm,rfl⟩
  simpa using (bounds m h 1 s hh hm zero_lt_one hs).2

private lemma worstUpper (m : ℕ) (s : ℝ) (hs : 0 < s) :
    s * worst m s ≤ s*exp (-s)+(m:ℝ)*exp (-1) := by
  have hnon : (spectra m s).Nonempty := by
    exact ⟨_,fun _ => 1,fun _ => zero_lt_one,by simp [hasMean],rfl⟩
  have u := csSup_le hnon (boundedSpectra m s hs)
  change worst m s ≤ _ at u
  have e := mul_le_mul_of_nonneg_left u hs.le
  rw [mul_add,show s*((m:ℝ)*exp (-1)/s)=(m:ℝ)*exp (-1) by field_simp] at e
  exact e

/-- Use m small spectral values 1/s and choose the remaining value so
that the first size-biased moment is exactly one. -/
private lemma worstLower (m : ℕ) (s : ℝ) (hs : 1 < s) :
    (m:ℝ)*exp (-1)/(1+2*m/s) ≤ s*worst m s := by
  let t := 1/s
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := by dsimp [t]; rw [div_lt_one (by linarith)]; exact hs
  let q := 1+4*(m:ℝ)*t*(1-t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let H := (1+√q)/2
  have hH : 0 < H := by dsimp [H]; positivity
  have root : H^2-H=(m:ℝ)*t*(1-t) := by
    have e := Real.sq_sqrt hq
    dsimp [H,q] at *
    nlinarith
  have hHone : 1 ≤ H := by
    have rhs : 0 ≤ (m:ℝ)*t*(1-t) := by positivity
    nlinarith
  have hHub : H ≤ 1+(m:ℝ)*t := by
    have e := mul_nonneg (sub_nonneg.mpr hHone) (sub_nonneg.mpr hHone)
    nlinarith [show 0 ≤ (m:ℝ)*t*t by positivity]
  let h : Fin (m+1) → ℝ := Fin.cons H (fun _ => t)
  have hpos (i) : 0 < h i := Fin.cases hH (fun _ => ht) i
  have mean : hasMean h 1 := by
    simp [hasMean,h,Fin.sum_univ_succ]
    linarith only [root]
  have num : (m:ℝ)*t*exp (-1) ≤ ∑ i, h i*exp (-s*h i) := by
    simp only [h,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have st : -s*t = -1 := by dsimp [t]; field_simp
    rw [st]
    nlinarith [exp_pos (-s*H)]
  have den : (∑ i, h i)=H+m*t := by simp [h,Fin.sum_univ_succ]
  have hD : 0 < H+m*t := by positivity
  have hplus : 0 < 1+2*(m:ℝ)/s := by positivity
  have sky := boundedSpectra m s (by linarith)
  have ins : transform h s ∈ spectra m s := ⟨h,hpos,mean,rfl⟩
  have big : transform h s ≤ worst m s := le_csSup ⟨_,sky⟩ ins
  apply le_trans _ (mul_le_mul_of_nonneg_left big (by linarith))
  unfold transform
  rw [den,← mul_div_assoc]
  have num' : (m:ℝ)*exp (-1) ≤ s*(∑ i, h i*exp (-s*h i)) := by
    have e := mul_le_mul_of_nonneg_left num (by linarith : 0 ≤ s)
    have eq : s*((m:ℝ)*t*exp (-1))=(m:ℝ)*exp (-1) := by
      dsimp [t]
      field_simp
    rwa [eq] at e
  calc
    _ ≤ (m:ℝ)*exp (-1)/(H+m*t) := by
      apply div_le_div_of_nonneg_left (by positivity) hD
      rw [show 2*(m:ℝ)/s=2*((m:ℝ)*t) by dsimp [t]; ring]
      linarith only [hHub]
    _ ≤ _ := div_le_div_of_nonneg_right num' hD.le

theorem OMA.solution : type_of% @OMA.S_mo_396959.main := by
  refine ⟨bounds,fun m => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=fun s : ℝ => s*worst m s)
    (g:=fun s : ℝ => (m:ℝ)*exp (-1)/(1+2*m/s))
    (h:=fun s : ℝ => s*exp (-s)+(m:ℝ)*exp (-1))
  · have hz : Tendsto (fun s : ℝ => 2*(m:ℝ)/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa [Pi.div_def] using (tendsto_const_nhds (x:=(m:ℝ)*exp (-1))).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add hz) (by norm_num)
  · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (tendsto_const_nhds (x:=(m:ℝ)*exp (-1)))
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs using worstLower m s hs
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs using worstUpper m s hs
