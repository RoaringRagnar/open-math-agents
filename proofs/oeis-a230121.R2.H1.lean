import OMAReductions.R_oeis_a230121_R2

/-! The classical split-prime representation by r²+3rs+s² is recorded in
https://msp.org/involve/2017/10-4/involve-v10-n4-p01-s.pdf.
We use a small lattice vector followed by integer descent. -/
namespace SunPrimeLines

private lemma splitRoot (p : ℕ) (hp : p.Prime) (hr : p%5=1 ∨ p%5=4) :
    ∃ a : ZMod p, a^2-a-1=0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 := hp.two_le
  have hbig : 5 < p := by
    by_contra! hl
    interval_cases p <;> norm_num at *
    exact (by decide : ¬ Nat.Prime 4) hp
  have h5 : ((5:ℕ) : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hbig ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hpmod : (p : ZMod 5) = 1 ∨ (p : ZMod 5) = 4 := by
    rw [← ZMod.natCast_mod p 5]
    rcases hr with h | h <;> simp [h]
  have one : legendreSym 5 p = 1 := by
    apply (legendreSym.eq_one_iff' 5 (show (p : ZMod 5) ≠ 0 by rcases hpmod with h|h <;> rw [h] <;> decide)).mpr
    rcases hpmod with h|h
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨2,by rw [h]; decide⟩
  obtain ⟨z,hz⟩ := (legendreSym.eq_one_iff' p h5).mp
    ((legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) (by omega)).trans one)
  refine ⟨(z+1)/2, ?_⟩
  norm_num at hz
  field_simp
  linear_combination -hz

private lemma nonzeroNorm (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    x^2-x*y-y^2 ≠ 0 := by
  intro eq
  have hy : y ≠ 0 := by
    rintro rfl
    simp at eq
    simp_all
  have ns : ¬ IsSquare (5:ℚ) :=
    fun hs => (show (5:ℕ).Prime by decide).not_isSquare (Rat.isSquare_natCast_iff.mp (by exact hs))
  apply ns
  refine ⟨(2*(x:ℚ)-y)/y, ?_⟩
  have e : (x:ℚ)^2-x*y-y^2=0 := by exact_mod_cast eq
  field_simp
  nlinarith

private lemma signedForm (p : ℕ) (hp : p.Prime) (hr : p%5=1 ∨ p%5=4) :
    ∃ x y : ℤ, (p:ℤ) = x^2+3*x*y+y^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := splitRoot p hp hr
  let m := p.sqrt
  let f (v : Fin (m+1) × Fin (m+1)) : ZMod p := (v.1.val:ZMod p)-a*v.2.val
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    simpa [m, pow_two] using Nat.lt_succ_sqrt' p)
  let x : ℤ := (u.1.val:ℤ)-v.1.val
  let y : ℤ := (u.2.val:ℤ)-v.2.val
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply huv
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have modxy : (x:ZMod p) = a*y := by
    dsimp [x,y,f] at *
    push_cast
    linear_combination he
  let q := x^2-x*y-y^2
  have hd : (p:ℤ) ∣ q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [q]
    push_cast
    rw [modxy]
    linear_combination (y:ZMod p)^2 * ha
  have hx : |x| ≤ (m:ℤ) := by dsimp [x]; rw [abs_le]; have := u.1.isLt; have := v.1.isLt; omega
  have hy : |y| ≤ (m:ℤ) := by dsimp [y]; rw [abs_le]; have := u.2.isLt; have := v.2.isLt; omega
  have mm : (m:ℤ)^2 < p := by
    have le := Nat.sqrt_le' p
    have ne : p ≠ m*m := fun e => hp.not_isSquare ⟨m,e⟩
    exact_mod_cast (show m^2 < p by dsimp [m] at *; rw [pow_two] at *; omega)
  have xx : x^2 ≤ (m:ℤ)^2 := by simpa using (pow_le_pow_left₀ (abs_nonneg x) hx 2)
  have yy : y^2 ≤ (m:ℤ)^2 := by simpa using (pow_le_pow_left₀ (abs_nonneg y) hy 2)
  have xy : |x*y| ≤ (m:ℤ)^2 := by rw [abs_mul,pow_two]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  rw [abs_le] at xy
  have hb : -(2*(p:ℤ)) < q ∧ q < 2*(p:ℤ) := by dsimp [q]; constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  have hq := nonzeroNorm x y nz
  obtain ⟨c,hc⟩ := hd
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have cBound : -1 ≤ c ∧ c ≤ 1 := by
    constructor
    · by_contra! bad
      have := mul_le_mul_of_nonneg_left (show c ≤ -2 by omega) hpz.le
      linarith
    · by_contra! bad
      have := mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) hpz.le
      linarith
  have pm : c = -1 ∨ c = 1 := by
    have : c ≠ 0 := by rintro rfl; simp [q] at hc; contradiction
    omega
  dsimp [q] at hc
  rcases pm with rfl|rfl
  · exact ⟨-y-2*x,x,by nlinarith only [hc]⟩
  · exact ⟨x-2*y,y,by nlinarith only [hc]⟩
private lemma shrink (a b : ℤ) (hb : 0 < b) (hle : b ≤ a) (h : 0 < a^2-3*a*b+b^2) :
    |a-3*b| < a := by
  have h2 : 2*b < a := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ a by omega),
      mul_nonneg (sub_nonneg.mpr hle) hb.le]
  rw [abs_lt]
  omega

private lemma positiveForm (p : ℕ) (hp : p.Prime) (hr : p%5=1 ∨ p%5=4) :
    ∃ r s : ℕ, 0 < r ∧ r ≤ s ∧ 2 ≤ r*s ∧ p = r^2+3*r*s+s^2 := by
  classical
  obtain ⟨x₀,y₀,eq₀⟩ := signedForm p hp hr
  let W (m : ℕ) := ∃ x y : ℤ, (p:ℤ)=x^2+3*x*y+y^2 ∧ x.natAbs+y.natAbs=m
  have ex : ∃ m, W m := ⟨_, x₀,y₀,eq₀,rfl⟩
  obtain ⟨x,y,eq,hm⟩ := Nat.find_spec ex
  have minimal (u v : ℤ) (e : (p:ℤ)=u^2+3*u*v+v^2) :
      |x| + |y| ≤ |u| + |v| := by
    have hh := Nat.find_min' ex (show W (u.natAbs+v.natAbs) from ⟨u,v,e,rfl⟩)
    rw [← hm] at hh
    simp only [← Int.natCast_natAbs]
    exact_mod_cast hh
  have hpp : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hk : 0 ≤ x*y := by
    by_contra! neg
    have negprod : |x| * |y| = -(x*y) := by rw [← abs_mul,abs_of_neg neg]
    have hnorm : (p:ℤ)=|x| ^ 2-3*|x| * |y| + |y| ^ 2 := by
      rw [sq_abs,sq_abs]; linarith only [eq,negprod]
    have px : 0 < |x| := abs_pos.mpr (by rintro rfl; simp at neg)
    have py : 0 < |y| := abs_pos.mpr (by rintro rfl; simp at neg)
    rcases le_total |y| |x| with le | le
    · have h := shrink |x| |y| py le (by linarith only [hnorm,hpp])
      have m := minimal (|x| - 3*|y|) |y| (by linarith only [hnorm])
      rw [abs_abs] at m
      linarith
    · have h := shrink |y| |x| px le (by linarith only [hnorm,hpp])
      have m := minimal (|y| - 3*|x|) |x| (by linarith only [hnorm])
      rw [abs_abs] at m
      linarith
  have hnorm : (p:ℤ)=|x| ^ 2+3*|x| * |y| + |y| ^ 2 := by
    rw [sq_abs,sq_abs]
    have := abs_mul x y
    rw [abs_of_nonneg hk] at this
    linarith only [this,eq]
  have hn : p=x.natAbs^2+3*x.natAbs*y.natAbs+y.natAbs^2 := by
    simp only [← Int.natCast_natAbs] at hnorm
    exact_mod_cast hnorm
  have nonsq : ¬ IsSquare p := hp.not_isSquare
  have xpos : 0 < x.natAbs := by
    by_contra! hz
    have z : x.natAbs=0 := by omega
    rw [z] at hn
    exact nonsq ⟨y.natAbs,by simpa [pow_two] using hn⟩
  have ypos : 0 < y.natAbs := by
    by_contra! hz
    have z : y.natAbs=0 := by omega
    rw [z] at hn
    exact nonsq ⟨x.natAbs,by simpa [pow_two] using hn⟩
  have prod : 2 ≤ x.natAbs*y.natAbs := by
    by_contra! hh
    have x1 : x.natAbs = 1 := by nlinarith [Nat.mul_le_mul_left x.natAbs (show 1 ≤ y.natAbs by omega)]
    rw [x1,one_mul] at hh
    have y1 : y.natAbs = 1 := by omega
    rw [x1,y1] at hn
    norm_num at hn
    omega
  rcases le_total x.natAbs y.natAbs with h|h
  · exact ⟨_,_,xpos,h,prod,hn⟩
  · exact ⟨_,_,ypos,h,by rwa [mul_comm],by linarith only [hn]⟩

-- The null direction has the additional linear relation b+c=a+d. This gives
-- the two adjacent shifts from the same prime representation.
private lemma triangularLines (p n k r s : ℕ) (hr : 0 < r) (hrs : r ≤ s)
    (hab : 2 ≤ r*s) (hp : p=r^2+3*r*s+s^2) (hk : 0 < k)
    (shift : n+1=p*k ∨ n+2=p*k) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2 := by
  let a := r*s*k
  let b := r*(r+s)*k
  let c := s*(r+s)*k
  let d := (r^2+r*s+s^2)*k
  have ha : 2 ≤ a := by
    exact hab.trans (by simpa [a] using Nat.mul_le_mul_left (r*s) (show 1 ≤ k by omega))
  have hb : a < b := by
    dsimp [a,b]
    apply Nat.mul_lt_mul_of_pos_right _ hk
    exact Nat.mul_lt_mul_of_pos_left (by omega) hr
  have hc : b ≤ c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrs)
  have hs : a+b+c=p*k := by dsimp [a,b,c]; rw [hp]; ring
  have hl : b+c=a+d := by dsimp [a,b,c,d]; ring
  have hq : a^2+b^2+c^2=d^2 := by dsimp [a,b,c,d]; ring
  rcases shift with shift|shift
  · obtain ⟨w,hw⟩ : ∃ w, a=w+1 := ⟨a-1,by omega⟩
    refine ⟨w,b,c,d,by omega,by omega,hc,by omega, ?_⟩
    apply OMA.R_oeis_a230121_R2.tri_sum
    rw [hw] at hq hl
    nlinarith only [hq,hl]
  · obtain ⟨u,hu⟩ : ∃ u, b=u+1 := ⟨b-1,by omega⟩
    obtain ⟨v,hv⟩ : ∃ v, c=v+1 := ⟨c-1,by omega⟩
    obtain ⟨w,hw⟩ : ∃ w, d=w+1 := ⟨d-1,by omega⟩
    refine ⟨a,u,v,w,by omega,by omega,by omega,by omega, ?_⟩
    apply OMA.R_oeis_a230121_R2.tri_sum
    rw [hu,hv,hw] at hq hl
    nlinarith only [hq,hl]

end SunPrimeLines

theorem OMA.solution : OMA.R_oeis_a230121_R2.H1 := by
  intro n p hp hr hd
  obtain ⟨r,s,h1,h2,h3,eq⟩ := SunPrimeLines.positiveForm p hp hr
  have positive {i k : ℕ} (hi : 0 < i) (e : n+i=p*k) : 0 < k := by
    cases k with
    | zero => simp only [Nat.mul_zero] at e
              omega
    | succ k => omega
  rcases hd with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact SunPrimeLines.triangularLines p n k r s h1 h2 h3 eq (positive (by decide) hk) (.inl hk)
  · exact SunPrimeLines.triangularLines p n k r s h1 h2 h3 eq (positive (by decide) hk) (.inr hk)
