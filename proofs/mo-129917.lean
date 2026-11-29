import OMAStatements.S_mo_129917
open OMA.S_mo_129917 Finset

private abbrev w (N j : ℕ) : ℚ := N.choose j
private def loss (N k : ℕ) : ℚ := ∑ j ∈ range (k+1), ((k:ℚ)-j)*w N j

private lemma massPos (N k : ℕ) : 0 < mass N k := by
  unfold mass
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one]
  positivity

private lemma lossLast (N k : ℕ) :
    loss N k=∑ j ∈ range k, ((k:ℚ)-j)*w N j := by simp [loss,sum_range_succ]

private lemma moment (N k : ℕ) (hN : 0 < N) :
    (N:ℚ)*ratio N k=(k:ℚ)-loss N k/mass N k := by
  have point (j : ℕ) : (N:ℚ)*((N-1).choose j : ℚ) = ((j:ℚ)+1)*w N (j+1) := by
    have e := Nat.add_one_mul_choose_eq (N-1) j
    rw [Nat.sub_add_cancel hN] at e
    exact_mod_cast e.trans (Nat.mul_comm _ _)
  unfold ratio loss
  rw [← mul_div_assoc, mul_sum]
  simp_rw [point]
  apply (eq_sub_iff_add_eq).mpr
  rw [← add_div, div_eq_iff (massPos N k).ne']
  have e : (∑ j ∈ range k, ((j:ℚ)+1)*w N (j+1)) = ∑ j ∈ range (k+1), (j:ℚ)*w N j := by
    rw [sum_range_succ']; simp
  rw [e,← sum_add_distrib]
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp [w]; ring

private lemma stepRatio (N k j : ℕ) (hj : j < k) (hk : k ≤ N) :
    ((N:ℚ)-k+1)*w N j ≤ (k:ℚ)*w N (j+1) := by
  have e := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_succ_right_eq N j)
  push_cast [Nat.cast_sub (by omega : j ≤ N)] at e
  have j' : (j:ℚ)+1 ≤ k := by exact_mod_cast hj
  have p : 0 ≤ w N j := by positivity
  have p' : 0 ≤ w N (j+1) := by positivity
  dsimp [w] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr j') p,mul_nonneg (sub_nonneg.mpr j') p']

private lemma gaps (N k : ℕ) (hk : 0 < k) (hn : k ≤ N) :
    (k:ℚ)*mass N k ≤ ((N:ℚ)+1)*loss N k ∧
    ((N:ℚ)-2*k+1)*loss N k ≤ (k:ℚ)*mass N k := by
  have A0 : (∑ j ∈ range k, w N j) ≤ loss N k := by
    rw [lossLast]
    apply sum_le_sum
    intro j hj
    have hj' : (j:ℚ)+1 ≤ k := by exact_mod_cast mem_range.mp hj
    nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℚ)-j-1) (show 0 ≤ w N j by positivity)]
  have tail : w N (k-1) ≤ loss N k := le_trans
    (single_le_sum (fun j _ => by positivity : ∀ j ∈ range k, 0 ≤ w N j) (mem_range.mpr (by omega))) A0
  have endEq : (k:ℚ)*w N k=((N:ℚ)-k+1)*w N (k-1) := by
    have e := congrArg (fun v : ℕ => (v:ℚ)) (Nat.choose_succ_right_eq N (k-1))
    rw [Nat.sub_add_cancel hk] at e
    push_cast [Nat.cast_sub (by omega : k-1 ≤ N),Nat.cast_sub hk] at e
    unfold w
    linarith only [e]
  constructor
  · have e := mul_le_mul_of_nonneg_left A0 (show 0 ≤ (k:ℚ) by positivity)
    have e' := mul_le_mul_of_nonneg_left tail (show 0 ≤ (N:ℚ)-k+1 by exact_mod_cast (show (0:ℤ) ≤ (N:ℤ)-k+1 by omega))
    change (k:ℚ)*(∑ j ∈ range (k+1),w N j) ≤ _
    rw [sum_range_succ,mul_add,endEq]
    linarith only [e,e']
  · let L := ∑ j ∈ range k, ((k:ℚ)-j)*w N (j+1)
    have shift : ((N:ℚ)-k+1)*loss N k ≤ (k:ℚ)*L := by
      rw [lossLast,mul_sum]
      dsimp [L]; rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have d : 0 ≤ (k:ℚ)-j := by have g := mem_range.mp hj; exact sub_nonneg.mpr (by exact_mod_cast g.le)
      have e := mul_le_mul_of_nonneg_left (stepRatio N k j (mem_range.mp hj) hn) d
      linarith only [e]
    have total : loss N k + mass N k=∑ j ∈ range (k+1), ((k:ℚ)+1-j)*w N j := by
      unfold loss mass
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _; dsimp [w]; ring
    have l : L ≤ loss N k + mass N k := by
      rw [total,sum_range_succ']
      dsimp [L]
      simp only [Nat.cast_succ,add_sub_add_right_eq_sub,Nat.cast_zero,sub_zero,w,Nat.choose_zero_right]
      linarith
    have e := mul_le_mul_of_nonneg_left l (show 0 ≤ (k:ℚ) by positivity)
    linarith only [e,shift]

private lemma increment (n k : ℕ) (hn : k ≤ n) :
    original (n+1) k = original n k + ((n:ℚ)+1-k)*ratio n k := by
  unfold original
  rw [sum_Ico_succ_top hn]
  have e (x) (hx : x∈Ico k n) : ∑ N ∈ Ico x (n+1), ratio N k =
      (∑ N ∈ Ico x n, ratio N k)+ratio n k := sum_Ico_succ_top (mem_Ico.mp hx).2.le _
  rw [sum_congr rfl e,sum_add_distrib]
  simp [Nat.cast_sub hn]
  ring

private lemma cell (N k : ℕ) (hk : 0 < k) (h3 : 3*k ≤ N) :
    |((N:ℚ)+1-k)*ratio N k-((k:ℚ)-k^2/N)| ≤
      4*(k:ℚ)^2*(1/(N:ℚ)-1/(N+1:ℚ)) := by
  let n : ℚ := N
  let u : ℚ := k
  let g := loss N k/mass N k
  have hu : 0 < u := by dsimp [u]; exact_mod_cast hk
  have hnn : 3*u ≤ n := by dsimp [u,n]; exact_mod_cast h3
  have hn : 0 < n := by linarith
  have h1 : 0 < n+1 := by linarith
  have h2 : 0 < n-2*u+1 := by linarith
  have hpos : 0 ≤ n+1-u := by linarith
  have hg := gaps N k hk (by omega)
  have lo : u/(n+1) ≤ g := by
    apply (div_le_div_iff₀ h1 (massPos N k)).mpr
    simpa [mul_comm] using hg.1
  have hi : g ≤ u/(n-2*u+1) := by
    apply (div_le_div_iff₀ (massPos N k) h2).mpr
    simpa [mul_comm] using hg.2
  have mm := moment N k (by omega)
  change n*ratio N k=u-g at mm
  have er : (n+1-u)*ratio N k - (u-u^2/n)=(u-(n+1-u)*g)/n := by
    field_simp
    linear_combination (n+1-u)*mm
  change |(n+1-u)*ratio N k-(u-u^2/n)| ≤ 4*u^2*(1/n-1/(n+1))
  rw [er,abs_le]
  have boundR : 4*u^2*(1/n-1/(n+1)) = (4*u^2/(n+1))/n := by field_simp; ring
  rw [boundR]
  constructor
  · rw [← neg_div,div_le_div_iff_of_pos_right hn]
    have a := mul_le_mul_of_nonneg_left hi hpos
    have comp : (n+1-u)*(u/(n-2*u+1)) ≤ u+4*u^2/(n+1) := by
      have eq : (n+1-u)*(u/(n-2*u+1))=u+u^2/(n-2*u+1) := by
        rw [← mul_div_assoc,eq_comm,eq_div_iff h2.ne',add_mul,div_mul_cancel₀ _ h2.ne']
        ring
      rw [eq,add_le_add_iff_left]
      apply (div_le_div_iff₀ h2 h1).mpr
      nlinarith [mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ 3*n-8*u+3)]
    linarith only [a,comp]
  · rw [div_le_div_iff_of_pos_right hn]
    have a := mul_le_mul_of_nonneg_left lo hpos
    have eq : (n+1-u)*(u/(n+1))=u-u^2/(n+1) := by field_simp
    rw [eq] at a
    have nn : 0 ≤ u^2/(n+1) := by positivity
    rw [mul_div_assoc]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_129917.main := by
  intro k n m hk h3 hnm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [increment m k (by omega),sum_Ico_succ_top hm]
    have hn : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
    push_cast [Nat.cast_sub (by omega : n ≤ m+1),Nat.cast_sub hm] at *
    have t := cell m k hk (by omega)
    have add := (abs_add_le
      (original m k-original n k-((k:ℚ)*((m:ℚ)-n)-(k:ℚ)^2*∑ j ∈ Ico n m, (1:ℚ)/j))
      (((m:ℚ)+1-k)*ratio m k-((k:ℚ)-k^2/m))).trans (add_le_add ih t)
    convert add using 1 <;> congr 1 <;> ring
