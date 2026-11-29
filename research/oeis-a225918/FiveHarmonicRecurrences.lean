import OMAStatements.S_oeis_a225918

-- Credit: @RoaringRagnar


open Real
namespace HarmonicMidpoint

def width (t : ℕ) : ℝ := 2*(t:ℝ)+1
noncomputable def err (t : ℕ) : ℝ := (harmonic t : ℝ)-log (width t)
noncomputable def tol (t : ℕ) : ℝ := 1/(width t)^2

theorem log_step {w : ℝ} (hw : 2≤w) :
    2/w ≤ log ((w+1)/(w-1)) ∧
    log ((w+1)/(w-1)) ≤ 2/w + (1/(w-1)^2-1/(w+1)^2) := by
  have wp : 0<w := by linarith
  have wm : 0<w-1 := by linarith
  have wplus : 0<w+1 := by linarith
  have h0 : 0≤1/w := by positivity
  have h1 : 1/w<1 := (div_lt_one wp).mpr (by linarith)
  have eq : (1+1/w)/(1-1/w)=(w+1)/(w-1) := by field_simp
  have hlo := Real.sum_range_le_log_div h0 h1 1
  have hhi := Real.log_div_le_sum_range_add h0 h1 1
  rw [eq] at hlo hhi
  norm_num at hlo hhi
  have bound : 2*(1/w)^3/(1-(1/w)^2) ≤ 1/(w-1)^2-1/(w+1)^2 := by
    have pos : 0<1-(1/w)^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+1/w by positivity)]
    rw [div_le_iff₀ pos]
    field_simp
    nlinarith [sq_nonneg w]
  constructor
  · linarith [show 2/w=2*w⁻¹ by ring]
  · have b : 2*(w⁻¹^3/(1-w⁻¹^2)) ≤ 1/(w-1)^2-1/(w+1)^2 := by
      simpa only [one_div,mul_div_assoc] using bound
    simp only [inv_pow] at b
    linarith [show 2/w=2*w⁻¹ by ring]

theorem error_step (n : ℕ) :
    err (n+1) ≤ err n ∧ err n-err (n+1) ≤ tol n-tol (n+1) := by
  let w : ℝ := 2*(n:ℝ)+2
  have hw : 2≤w := by dsimp [w]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := log_step hw
  rw [log_div (by linarith) (by linarith)] at h
  have wa : width n=w-1 := by unfold width w; ring
  have wb : width (n+1)=w+1 := by unfold width w; push_cast; ring
  have wh : (((n:ℝ)+1)⁻¹)=2/w := by dsimp [w]; field_simp
  simp only [err,tol,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,
    Nat.cast_one,wa,wb]
  constructor <;> linarith [h.1,h.2,wh]

theorem harmonic_ratio_error {x y z : ℕ} (hxy : x≤y) (hyz : y≤z) :
    let Δ := (harmonic z : ℝ) - 2*(harmonic y : ℝ) + (harmonic x : ℝ)
    let r := width z*width x / (width y)^2
    log r - tol y ≤ Δ ∧ Δ ≤ log r + tol x := by
  have ha : Antitone err := antitone_nat_of_succ_le (fun n => (error_step n).1)
  have hm : Monotone (fun n => err n-tol n) := monotone_nat_of_le_succ (fun n => by
    have := (error_step n).2; linarith)
  have hwp (n : ℕ) : 0<width n := by unfold width; positivity
  have ht (n : ℕ) : 0<tol n := by unfold tol; positivity [hwp n]
  dsimp only
  rw [Real.log_div (mul_pos (hwp z) (hwp x)).ne' (pow_pos (hwp y) 2).ne',
    Real.log_mul (hwp z).ne' (hwp x).ne',Real.log_pow]
  have h1 := ha hxy
  have h2 := ha hyz
  have h3 := hm hxy
  have h4 := hm hyz
  dsimp [err] at h1 h2 h3 h4
  norm_num only [Nat.cast_ofNat] at *
  constructor <;> linarith [ht x,ht y,ht z]

/-- Exact integer inequalities which certify a proposed next endpoint.
The arguments include the shift in the harmonic denominators. -/
def gate (x y z : ℕ) : Prop :=
  let X := 2*x+1
  let Y := 2*y+1
  let Z := 2*z+1
  Y^4 + Z*X < Z*X*Y^2 ∧ (2*(z-1)+1)*X^3 + Y^2 ≤ Y^2*X^2

instance (x y z : ℕ) : Decidable (gate x y z) := by unfold gate; infer_instance

theorem gate_sound {x y z : ℕ} (hxy : x≤y) (hyz : y<z) (hg : gate x y z) :
    harmonic (z-1) - harmonic y ≤ harmonic y - harmonic x ∧
    harmonic y - harmonic x < harmonic z - harmonic y := by
  let X := width x
  let Y := width y
  let Z := width z
  let P := width (z-1)
  have hw (m : ℕ) : 0<width m := by unfold width; positivity
  have xp : 0<X := hw x
  have yp : 0<Y := hw y
  have zp : 0<Z := hw z
  have pp : 0<P := hw _
  have lower : Y^4+Z*X < Z*X*Y^2 := by
    dsimp [X,Y,Z,width]; exact_mod_cast hg.1
  have upper : P*X^3+Y^2 ≤ Y^2*X^2 := by
    change (2*((z-1:ℕ):ℝ)+1)*(2*(x:ℝ)+1)^3+(2*(y:ℝ)+1)^2 ≤ _
    dsimp [Y,X,width]; exact_mod_cast hg.2
  have lo := (harmonic_ratio_error hxy hyz.le).1
  have hi := (harmonic_ratio_error hxy (by omega : y≤z-1)).2
  have l := Real.one_sub_inv_le_log_of_pos (by positivity : 0<Z*X/Y^2)
  have r := Real.log_le_sub_one_of_pos (by positivity : 0<P*X/Y^2)
  have u : P*X/Y^2 - 1 + 1/X^2 ≤ 0 := by
    field_simp
    nlinarith [upper]
  have v : 0 < 1-(Z*X/Y^2)⁻¹-1/Y^2 := by
    rw [inv_div]; field_simp
    nlinarith [lower]
  change _ ≤ log (P*X/Y^2) + 1/X^2 at hi
  change log (Z*X/Y^2) - 1/Y^2 ≤ _ at lo
  constructor
  · have hh : (harmonic (z-1):ℝ) - harmonic y ≤ (harmonic y:ℝ)-harmonic x := by linarith
    exact_mod_cast hh
  · have hh : (harmonic y:ℝ) - harmonic x < (harmonic z:ℝ)-harmonic y := by linarith
    exact_mod_cast hh

end HarmonicMidpoint

namespace HarmonicCertificate

/-- A finite certificate for positivity. The slope over s terms at n+B is
nonnegative when the preceding slopes and the value at n are nonnegative. -/
theorem propagate (f : ℕ → ℤ) (s B : ℕ) (L : ℤ) (hs : 0<s) (hsB : s≤B) (hL : 0≤L)
    (base : ∀ n<B, 0≤f n ∧ 0≤f (n+s)-L*f n)
    (step : ∀ n, 0≤f n → (∀ j<B, 0≤f (n+j+s)-L*f (n+j)) →
      0≤f (n+B+s)-L*f (n+B)) (n : ℕ) : 0≤f n ∧ 0≤f (n+s)-L*f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<B
    · exact base n small
    obtain ⟨ha,hb⟩ := ih (n-s) (by omega)
    rw [Nat.sub_add_cancel (by omega : s≤n)] at hb
    refine ⟨by linarith [mul_nonneg hL ha], ?_⟩
    let t := n-B
    have ht : t+B=n := by dsimp [t]; omega
    have st := step t (ih t (by omega)).1 (fun j hj => (ih (t+j) (by omega)).2)
    rwa [ht] at st

/-- Five inequalities check both endpoints of the greedy interval and bound
the growth of the candidate. X, Y and Z are the doubled midpoint coordinates. -/
def margin (i : Fin 5) (X Y Z : ℤ) : ℤ :=
  let D := Z*X-Y^2
  match i with
  | 0 => D-2
  | 1 => 2*X-D-16
  | 2 => 4*X-Y
  | 3 => Y-X-1
  | 4 => X-2

end HarmonicCertificate

namespace Shift4
open HarmonicCertificate
structure Window where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def advance (w : Window) : Window :=
  ⟨w.b, w.c, w.d, (-2)*w.a + (3)*w.b + (-4)*w.c + (4)*w.d⟩
def state : ℕ → Window
  | 0 => ⟨1, 11, 40, 124⟩
  | n+1 => advance (state n)
def candidate (n : ℕ) : ℤ := (state n).a
def dot (u v : Window) : ℤ := u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d
def row : ℕ → Window
  | 0 => ⟨1,0,0,0⟩
  | n+1 =>
    let u := row n
    ⟨(-2)*u.d, u.a + (3)*u.d, u.b + (-4)*u.d, u.c + (4)*u.d⟩
theorem shifted (n j : ℕ) : candidate (n+j) = dot (row j) (state n) := by
  induction j generalizing n with
  | zero => simp [candidate,row,dot]
  | succ j ih =>
    rw [show n+j.succ=(n+1)+j by omega,ih, state]
    simp only [dot,row,advance]
    ring

def value (i : Fin 5) (n : ℕ) := margin i (2*candidate n+9) (2*candidate (n+1)+9) (2*candidate (n+2)+9)
def slope (i : Fin 5) (n : ℕ) := value i (n+3) - 12*value i n

/- An identity for arbitrary window entries. The kernel checks the finite list of rows and the polynomial identity. -/
set_option maxHeartbeats 1200000 in
theorem slope_identity (i : Fin 5) (n : ℕ) :
    slope i (n+18) = 8*slope i (n+15) + 10*slope i (n+12) + 4892*slope i (n+9) + 53463*slope i (n+6) + 643308*slope i (n+3) + 7717968*slope i (n+0) + 92616128*value i n := by
  have c0 : row 0 = ⟨1,0,0,0⟩ := by decide
  have c1 : row 1 = ⟨0,1,0,0⟩ := by decide
  have c2 : row 2 = ⟨0,0,1,0⟩ := by decide
  have c3 : row 3 = ⟨0,0,0,1⟩ := by decide
  have c4 : row 4 = ⟨-2,3,-4,4⟩ := by decide
  have c5 : row 5 = ⟨-8,10,-13,12⟩ := by decide
  have c6 : row 6 = ⟨-24,28,-38,35⟩ := by decide
  have c7 : row 7 = ⟨-70,81,-112,102⟩ := by decide
  have c8 : row 8 = ⟨-204,236,-327,296⟩ := by decide
  have c9 : row 9 = ⟨-592,684,-948,857⟩ := by decide
  have c10 : row 10 = ⟨-1714,1979,-2744,2480⟩ := by decide
  have c11 : row 11 = ⟨-4960,5726,-7941,7176⟩ := by decide
  have c12 : row 12 = ⟨-14352,16568,-22978,20763⟩ := by decide
  have c13 : row 13 = ⟨-41526,47937,-66484,60074⟩ := by decide
  have c14 : row 14 = ⟨-120148,138696,-192359,173812⟩ := by decide
  have c15 : row 15 = ⟨-347624,401288,-556552,502889⟩ := by decide
  have c16 : row 16 = ⟨-1005778,1161043,-1610268,1455004⟩ := by decide
  have c17 : row 17 = ⟨-2910008,3359234,-4658973,4209748⟩ := by decide
  have c18 : row 18 = ⟨-8419496,9719236,-13479758,12180019⟩ := by decide
  have c19 : row 19 = ⟨-24360038,28120561,-39000840,35240318⟩ := by decide
  have c20 : row 20 = ⟨-70480636,81360916,-112840711,101960432⟩ := by decide
  have c21 : row 21 = ⟨-203920864,235400660,-326480812,295001017⟩ := by decide
  have c22 : row 22 = ⟨-590002034,681082187,-944603408,853523256⟩ := by decide
  have c23 : row 23 = ⟨-1707046512,1970567734,-2733010837,2469489616⟩ := by decide
  unfold slope value
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [show candidate n = dot (row 0) (state n) from shifted n 0]
  simp only [shifted n, c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,dot]
  fin_cases i <;> simp [margin] <;> ring
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem certified (i : Fin 5) (n : ℕ) : 0 ≤ value i (n+1) := by
  let f (j : ℕ) := value i (j+1)
  apply (propagate f 3 18 12 (by decide) (by decide) (by decide) ?_ ?_ n).1
  · intro j hj
    have finite : ∀ t : Fin 18, ∀ k : Fin 5, 0≤value k (t.val+1) ∧ 0≤ slope k (t.val+1) := by decide
    simpa [f,slope,add_assoc,add_comm,add_left_comm] using finite ⟨j,hj⟩ i
  · intro t hf hg
    have eq := slope_identity i (t+1)
    have m0 : 0≤ slope i (t+1+0) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 0 (by decide)
    have m1 : 0≤ slope i (t+1+3) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 3 (by decide)
    have m2 : 0≤ slope i (t+1+6) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 6 (by decide)
    have m3 : 0≤ slope i (t+1+9) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 9 (by decide)
    have m4 : 0≤ slope i (t+1+12) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 12 (by decide)
    have m5 : 0≤ slope i (t+1+15) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 15 (by decide)
    have nonneg : 0≤ slope i (t+1+18) := by rw [eq]; dsimp [f] at hf; linarith
    simpa [slope,f,add_assoc,add_comm,add_left_comm] using nonneg
end Shift4
namespace HarmonicBridge
open HarmonicCertificate HarmonicMidpoint

theorem sufficient {x y z : ℕ} (hyz : y<z)
    (h : ∀ i, 0≤ margin i (2*(x:ℤ)+1) (2*(y:ℤ)+1) (2*(z:ℤ)+1)) : gate x y z := by
  let X : ℤ := 2*(x:ℤ)+1
  let Y : ℤ := 2*(y:ℤ)+1
  let Z : ℤ := 2*(z:ℤ)+1
  let D := Z*X-Y^2
  have h0 : 2≤D := by have hh := h 0; change 0≤D-2 at hh; omega
  have h1 : 16≤2*X-D := by have hh := h 1; change 0≤2*X-D-16 at hh; omega
  have h2 : Y≤4*X := by have hh := h 2; change 0≤4*X-Y at hh; omega
  have h3 : X<Y := by have hh := h 3; change 0≤Y-X-1 at hh; omega
  have h4 : 2≤X := by have hh := h 4; change 0≤X-2 at hh; omega
  have eq : D+Y^2=Z*X := by dsimp [D]; ring
  have tmp := mul_nonneg (show 0≤D-1 by omega) (show 0≤Y^2-4 by nlinarith [sq_nonneg (Y-2)])
  have lower : Y^4+Z*X<Z*X*Y^2 := by rw [← eq]; nlinarith
  have m1 := mul_nonneg (show 0≤2*X-D-16 by omega) (sq_nonneg X)
  have m2 := mul_nonneg (show 0≤4*X-Y by omega) (show 0≤4*X+Y by omega)
  have upper : (Z-2)*X^3+Y^2≤Y^2*X^2 := by dsimp [D] at m1; nlinarith
  unfold gate
  constructor
  · dsimp [X,Y,Z] at lower
    exact_mod_cast lower
  · have hpred : (2:ℤ)*((z-1:ℕ):ℤ)+1=Z-2 := by dsimp [Z]; omega
    rw [← hpred] at upper
    dsimp [X,Y] at upper
    exact_mod_cast upper

open OMA.S_oeis_a225918 in
theorem identify (h : ℕ) (e : ℕ → ℕ) (he : StrictMono e) (seed : e 0=1)
    (first : mass h 1 (e 1-1) ≤ 1 ∧ 1 < mass h 1 (e 1))
    (second : mass h (e 1) (e 2-1) ≤ mass h 1 (e 1) ∧ mass h 1 (e 1) < mass h (e 1) (e 2))
    (windows : ∀ n, 1≤n → gate (e n+h) (e (n+1)+h) (e (n+2)+h)) :
    ∀ n, a h n=(e n:ℤ) := by
  have mono : Monotone harmonic := by
    apply monotone_nat_of_le_succ
    intro n; rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity)
  have least (x z : ℕ) (v : ℚ) (lo : mass h x (z-1) ≤ v) (hi : v< mass h x z) :
      sInf {k : ℕ | v< mass h x k} = z := by
    apply IsLeast.csInf_eq
    refine ⟨hi,?_⟩
    intro k hk; change v < mass h x k at hk
    by_contra! bad
    have H := mono (show k+h≤z-1+h by omega)
    unfold mass at hk lo; linarith
  have pairs (n : ℕ) : blocks h (n+1)=(e (n+1),mass h (e n) (e (n+1))) := by
    induction n with
    | zero =>
      change (sInf {k : ℕ | 1 < mass h 1 k}, mass h 1 (sInf {k : ℕ | 1 < mass h 1 k}))=_
      rw [least _ _ _ first.1 first.2, seed]
    | succ n ih =>
      have bh : mass h (e (n+1)) (e (n+2)-1) ≤ mass h (e n) (e (n+1)) ∧
          mass h (e n) (e (n+1)) < mass h (e (n+1)) (e (n+2)) := by
        by_cases hn : n=0
        · subst n; simpa [seed] using second
        · have h1 := he (show n<n+1 by omega)
          have h2 := he (show n+1<n+2 by omega)
          have g := gate_sound (x:=e n+h) (y:=e (n+1)+h) (z:=e (n+2)+h)
            (by omega) (by omega) (windows n (by omega))
          simpa only [mass,show e (n+2)-1+h=e (n+2)+h-1 by omega] using g
      rw [blocks,ih]
      change (sInf {k : ℕ | mass h (e n) (e (n+1)) < mass h (e (n+1)) k},_)=_
      rw [least _ _ _ bh.1 bh.2]
  intro n
  cases n with
  | zero => simp [a,blocks,seed]
  | succ n => simp only [a,pairs]

end HarmonicBridge

namespace Shift4
open HarmonicCertificate HarmonicMidpoint HarmonicBridge OMA.S_oeis_a225918

theorem increasing : StrictMono candidate := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 1≤n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have t := certified 3 k
    rw [Nat.add_comm k 1] at t
    change 0≤(2*candidate (1+k+1)+9)-(2*candidate (1+k)+9)-1 at t
    omega
  · interval_cases n <;> decide

def endpoint (n : ℕ) : ℕ := (candidate n).toNat

theorem cast_endpoint (n : ℕ) : (endpoint n:ℤ)=candidate n := by
  have m := increasing.monotone (Nat.zero_le n)
  change 1≤candidate n at m
  exact Int.toNat_of_nonneg (by omega)

theorem agrees (n : ℕ) : a 4 n=candidate n := by
  rw [← cast_endpoint n]
  apply identify
  · intro i j hij
    exact_mod_cast (show (endpoint i:ℤ)<(endpoint j:ℤ) by
      simpa only [cast_endpoint] using increasing hij)
  · decide
  · change mass 4 1 (11-1) ≤ 1 ∧ 1 < mass 4 1 11
    norm_num [mass,harmonic_succ]
  · change mass 4 11 (40-1) ≤ mass 4 1 11 ∧ mass 4 1 11 < mass 4 11 40
    norm_num [mass,harmonic_succ]
  · intro k hk
    by_cases hl : 1≤k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
      apply sufficient
      · have m := increasing (show 1+j+1<1+j+2 by omega)
        rw [← cast_endpoint,← cast_endpoint] at m
        omega
      · intro i
        have good := certified i j
        rw [Nat.add_comm j 1] at good
        push_cast
        simp only [cast_endpoint]
        convert good using 1 <;> unfold value <;> ring_nf
    · omega

theorem recurrence (n : ℕ) : candidate (n+4) = (-2)*candidate n + (3)*candidate (n+1) + (-4)*candidate (n+2) + (4)*candidate (n+3) := by
  change (advance (state n)).d = _
  simp only [candidate,state,advance] <;> ring

end Shift4


namespace Shift3
open HarmonicCertificate
structure Window where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

def advance (w : Window) : Window :=
  ⟨w.b, w.c, w.d, w.e, (-1)*w.a + (-1)*w.c + (3)*w.e⟩
def state : ℕ → Window
  | 0 => ⟨1, 9, 32, 98, 287⟩
  | n+1 => advance (state n)
def candidate (n : ℕ) : ℤ := (state n).a
def dot (u v : Window) : ℤ := u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d+u.e*v.e
def row : ℕ → Window
  | 0 => ⟨1,0,0,0,0⟩
  | n+1 =>
    let u := row n
    ⟨(-1)*u.e, u.a + (0)*u.e, u.b + (-1)*u.e, u.c + (0)*u.e, u.d + (3)*u.e⟩
theorem shifted (n j : ℕ) : candidate (n+j) = dot (row j) (state n) := by
  induction j generalizing n with
  | zero => simp [candidate,row,dot]
  | succ j ih =>
    rw [show n+j.succ=(n+1)+j by omega,ih, state]
    simp only [dot,row,advance]
    ring

def value (i : Fin 5) (n : ℕ) := margin i (2*candidate n+7) (2*candidate (n+1)+7) (2*candidate (n+2)+7)
def slope (i : Fin 5) (n : ℕ) := value i (n+2) - 6*value i n

/- An identity for arbitrary window entries. The kernel checks the finite list of rows and the polynomial identity. -/
set_option maxHeartbeats 1200000 in
theorem slope_identity (i : Fin 5) (n : ℕ) :
    slope i (n+20) = 1*slope i (n+18) + 43*slope i (n+16) + 93*slope i (n+14) + 32*slope i (n+12) + 557*slope i (n+10) + 3846*slope i (n+8) + 23019*slope i (n+6) + 137971*slope i (n+4) + 827800*slope i (n+2) + 4966804*slope i (n+0) + 29800825*value i n := by
  have c0 : row 0 = ⟨1,0,0,0,0⟩ := by decide
  have c1 : row 1 = ⟨0,1,0,0,0⟩ := by decide
  have c2 : row 2 = ⟨0,0,1,0,0⟩ := by decide
  have c3 : row 3 = ⟨0,0,0,1,0⟩ := by decide
  have c4 : row 4 = ⟨0,0,0,0,1⟩ := by decide
  have c5 : row 5 = ⟨-1,0,-1,0,3⟩ := by decide
  have c6 : row 6 = ⟨-3,-1,-3,-1,9⟩ := by decide
  have c7 : row 7 = ⟨-9,-3,-10,-3,26⟩ := by decide
  have c8 : row 8 = ⟨-26,-9,-29,-10,75⟩ := by decide
  have c9 : row 9 = ⟨-75,-26,-84,-29,215⟩ := by decide
  have c10 : row 10 = ⟨-215,-75,-241,-84,616⟩ := by decide
  have c11 : row 11 = ⟨-616,-215,-691,-241,1764⟩ := by decide
  have c12 : row 12 = ⟨-1764,-616,-1979,-691,5051⟩ := by decide
  have c13 : row 13 = ⟨-5051,-1764,-5667,-1979,14462⟩ := by decide
  have c14 : row 14 = ⟨-14462,-5051,-16226,-5667,41407⟩ := by decide
  have c15 : row 15 = ⟨-41407,-14462,-46458,-16226,118554⟩ := by decide
  have c16 : row 16 = ⟨-118554,-41407,-133016,-46458,339436⟩ := by decide
  have c17 : row 17 = ⟨-339436,-118554,-380843,-133016,971850⟩ := by decide
  have c18 : row 18 = ⟨-971850,-339436,-1090404,-380843,2782534⟩ := by decide
  have c19 : row 19 = ⟨-2782534,-971850,-3121970,-1090404,7966759⟩ := by decide
  have c20 : row 20 = ⟨-7966759,-2782534,-8938609,-3121970,22809873⟩ := by decide
  have c21 : row 21 = ⟨-22809873,-7966759,-25592407,-8938609,65307649⟩ := by decide
  have c22 : row 22 = ⟨-65307649,-22809873,-73274408,-25592407,186984338⟩ := by decide
  have c23 : row 23 = ⟨-186984338,-65307649,-209794211,-73274408,535360607⟩ := by decide
  have c24 : row 24 = ⟨-535360607,-186984338,-600668256,-209794211,1532807413⟩ := by decide
  unfold slope value
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [show candidate n = dot (row 0) (state n) from shifted n 0]
  simp only [shifted n, c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,dot]
  fin_cases i <;> simp [margin] <;> ring
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem certified (i : Fin 5) (n : ℕ) : 0 ≤ value i (n+5) := by
  let f (j : ℕ) := value i (j+5)
  apply (propagate f 2 20 6 (by decide) (by decide) (by decide) ?_ ?_ n).1
  · intro j hj
    have finite : ∀ t : Fin 20, ∀ k : Fin 5, 0≤value k (t.val+5) ∧ 0≤ slope k (t.val+5) := by decide
    simpa [f,slope,add_assoc,add_comm,add_left_comm] using finite ⟨j,hj⟩ i
  · intro t hf hg
    have eq := slope_identity i (t+5)
    have m0 : 0≤ slope i (t+5+0) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 0 (by decide)
    have m1 : 0≤ slope i (t+5+2) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 2 (by decide)
    have m2 : 0≤ slope i (t+5+4) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 4 (by decide)
    have m3 : 0≤ slope i (t+5+6) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 6 (by decide)
    have m4 : 0≤ slope i (t+5+8) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 8 (by decide)
    have m5 : 0≤ slope i (t+5+10) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 10 (by decide)
    have m6 : 0≤ slope i (t+5+12) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 12 (by decide)
    have m7 : 0≤ slope i (t+5+14) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 14 (by decide)
    have m8 : 0≤ slope i (t+5+16) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 16 (by decide)
    have m9 : 0≤ slope i (t+5+18) := by
      simpa [slope,f,add_assoc,add_comm,add_left_comm] using hg 18 (by decide)
    have nonneg : 0≤ slope i (t+5+20) := by rw [eq]; dsimp [f] at hf; linarith
    simpa [slope,f,add_assoc,add_comm,add_left_comm] using nonneg
end Shift3


namespace Shift3
open HarmonicCertificate HarmonicMidpoint HarmonicBridge OMA.S_oeis_a225918

theorem increasing : StrictMono candidate := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 5≤n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have t := certified 3 k
    rw [Nat.add_comm k 5] at t
    change 0≤(2*candidate (5+k+1)+7)-(2*candidate (5+k)+7)-1 at t
    omega
  · interval_cases n <;> decide

def endpoint (n : ℕ) : ℕ := (candidate n).toNat

theorem cast_endpoint (n : ℕ) : (endpoint n:ℤ)=candidate n := by
  have m := increasing.monotone (Nat.zero_le n)
  change 1≤candidate n at m
  exact Int.toNat_of_nonneg (by omega)

theorem agrees (n : ℕ) : a 3 n=candidate n := by
  rw [← cast_endpoint n]
  apply identify
  · intro i j hij
    exact_mod_cast (show (endpoint i:ℤ)<(endpoint j:ℤ) by
      simpa only [cast_endpoint] using increasing hij)
  · decide
  · change mass 3 1 (9-1) ≤ 1 ∧ 1 < mass 3 1 9
    norm_num [mass,harmonic_succ]
  · change mass 3 9 (32-1) ≤ mass 3 1 9 ∧ mass 3 1 9 < mass 3 9 32
    norm_num [mass,harmonic_succ]
  · intro k hk
    by_cases hl : 5≤k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
      apply sufficient
      · have m := increasing (show 5+j+1<5+j+2 by omega)
        rw [← cast_endpoint,← cast_endpoint] at m
        omega
      · intro i
        have good := certified i j
        rw [Nat.add_comm j 5] at good
        push_cast
        simp only [cast_endpoint]
        convert good using 1 <;> unfold value <;> ring_nf
    · interval_cases k <;> decide

theorem recurrence (n : ℕ) : candidate (n+5) = (-1)*candidate n + (-1)*candidate (n+2) + (3)*candidate (n+4) := by
  change (advance (state n)).e = _
  simp only [candidate,state,advance] <;> ring

end Shift3



open OMA.S_oeis_a225918
namespace HarmonicBlocks

def block (t : ℕ) : ℚ := harmonic (3*t+1) - harmonic t

def correction (t : ℕ) : ℚ := 1 / (9*(t : ℚ)+4)

theorem step_eq (t : ℕ) : block (t+1) - block t =
    1/(3*(t:ℚ)+2) + 1/(3*(t:ℚ)+3) + 1/(3*(t:ℚ)+4) - 1/((t:ℚ)+1) := by
  unfold block
  rw [show 3*(t+1)+1=(3*t+1)+1+1+1 by omega]
  rw [harmonic_succ ((3*t+1)+1+1),harmonic_succ ((3*t+1)+1),harmonic_succ (3*t+1),harmonic_succ t]
  push_cast
  ring_nf

theorem block_grows : StrictMono block := by
  apply strictMono_nat_of_lt_succ
  intro t
  apply sub_pos.mp
  rw [step_eq]
  have ht : (0:ℚ) ≤ t := by positivity
  field_simp
  nlinarith

theorem corrected_decreases : Antitone (fun t => block t + correction t) := by
  apply antitone_nat_of_succ_le
  intro t
  change block (t+1)+correction (t+1) ≤ block t+correction t
  have h := step_eq t
  unfold correction
  push_cast
  apply (show block (t+1) - block t ≤ 1/(9*(t:ℚ)+4) - 1/(9*((t:ℚ)+1)+4) → _ by intro hh; linarith)
  rw [h]
  have ht : (0:ℚ) ≤ t := by positivity
  field_simp
  nlinarith [sq_nonneg (t:ℚ)]

theorem bracket (u : ℕ) :
    harmonic (3*(3*u+1)) - harmonic (3*u+1) < block u ∧
    block u < block (3*u+1) := by
  let v := 3*u+1
  have huv : u<v := by dsimp [v]; omega
  have upper := corrected_decreases huv.le
  have hpos : 0<correction v := by unfold correction; positivity
  change block v+correction v ≤ block u+correction u at upper
  have ev : block v = harmonic (3*v) + correction u - harmonic v := by
    unfold block correction; rw [harmonic_succ]
    dsimp [v]; push_cast; ring_nf
  exact ⟨by change harmonic (3*v)-harmonic v < block u; linarith,block_grows huv⟩

theorem harm_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n; rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity)

theorem least_endpoint (h x z : ℕ) (t : ℚ) (hz : 0<z)
    (low : mass h x (z-1) ≤ t) (high : t < mass h x z) :
    sInf {k : ℕ | t < mass h x k} = z := by
  apply IsLeast.csInf_eq
  refine ⟨high,?_⟩
  intro k hk
  change t < mass h x k at hk
  by_contra! hlt
  have hm := harm_mono (show k+h≤z-1+h by omega)
  unfold mass at hk low
  linarith

def endpoint (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 3*endpoint h n + 2*h + 1

theorem endpoint_succ (h n : ℕ) :
    endpoint h (n+1)+h = 3*(endpoint h n+h)+1 := by
  simp only [endpoint]; omega

theorem first (h : ℕ) (hh : h≤2) :
    blocks h 1 = (endpoint h 1,block (1+h)) := by
  have high : (1:ℚ)< mass h 1 (endpoint h 1) := by
    interval_cases h <;> norm_num [mass,endpoint,harmonic_succ]
  have low : mass h 1 (endpoint h 1-1)≤1 := by
    interval_cases h <;> norm_num [mass,endpoint,harmonic_succ]
  have he := least_endpoint _ _ _ _ (by simp [endpoint]) low high
  change (sInf {k : ℕ | (1:ℚ)< mass h 1 k}, mass h 1 (sInf {k : ℕ | (1:ℚ)< mass h 1 k}))=_
  rw [he]
  simp only [mass,block,endpoint]
  rw [show 3*1+2*h+1+h=3*(1+h)+1 by omega]

theorem term_pair (h n : ℕ) (hh : h≤2) :
    blocks h (n+1) = (endpoint h (n+1),block (endpoint h n+h)) := by
  induction n with
  | zero => exact first h hh
  | succ n ih =>
    let u := endpoint h n+h
    let x := endpoint h (n+1)
    let z := endpoint h (n+2)
    have hx : x+h=3*u+1 := endpoint_succ h n
    have hz : z+h=3*(x+h)+1 := endpoint_succ h (n+1)
    have zp : 0<z := by dsimp [z,endpoint]; omega
    have hl : mass h x (z-1) ≤ block u := by
      unfold mass
      rw [show z-1+h=3*(3*u+1) by omega,hx]
      exact (bracket u).1.le
    have hi : block u< mass h x z := by
      unfold mass
      rw [hz,hx]
      exact (bracket u).2
    have he := least_endpoint _ _ _ _ zp hl hi
    rw [blocks,ih]
    change (sInf {k : ℕ | block u< mass h x k},mass h x (sInf {k : ℕ | block u< mass h x k}))=_
    rw [he]
    exact Prod.ext rfl (by change harmonic (z+h)-harmonic (x+h)=block (x+h); rw [hz]; rfl)

theorem first_three (h : ℕ) (hh : h≤2) (n : ℕ) :
    a h (n+2) = 4*a h (n+1) - 3*a h n := by
  have he (m : ℕ) : a h m = (endpoint h m : ℤ) := by
    cases m with
    | zero => rfl
    | succ m => simp only [a,term_pair h m hh]
  rw [he,he,he]
  simp only [endpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  ring

end HarmonicBlocks


open OMA.S_oeis_a225918

theorem verified_five :
    (∀ h ≤ 2, ∀ n, a h (n+2) = 4*a h (n+1)-3*a h n) ∧
    (∀ n, a 3 (n+5) = 3*a 3 (n+4)-a 3 (n+2)-a 3 n) ∧
    (∀ n, a 4 (n+4) = 4*a 4 (n+3)-4*a 4 (n+2)+3*a 4 (n+1)-2*a 4 n) := by
  refine ⟨HarmonicBlocks.first_three,?_,?_⟩
  · intro n; simp only [Shift3.agrees]; linarith [Shift3.recurrence n]
  · intro n; simp only [Shift4.agrees]; linarith [Shift4.recurrence n]

#print axioms verified_five
