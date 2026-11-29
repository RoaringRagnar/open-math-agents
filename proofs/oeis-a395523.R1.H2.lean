import OMAReductions.R_oeis_a395523_R1
import Mathlib

open Function

namespace FibonacciResidue

private def J (a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((b-a)*z.1+a*z.2, a*z.1+b*z.2)

private def step (m a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1+a+m*(J a b z).1, z.2+b+m*(J a b z).2)

private theorem step_five (m a b : ℤ) :
    let p := (a,b)
    let L := J a b
    let v := (step m a b)^[5] (0,0)
    v.1 = 5*a+10*m*(L p).1+10*m^2*((L^[2]) p).1+
      5*m^3*((L^[3]) p).1+m^4*((L^[4]) p).1 ∧
    v.2 = 5*b+10*m*(L p).2+10*m^2*((L^[2]) p).2+
      5*m^3*((L^[3]) p).2+m^4*((L^[4]) p).2 := by
  dsimp only
  constructor <;> simp [step,J,Function.iterate_succ_apply'] <;> ring

private theorem step_five_mod25 {m : ℤ} (hm : 5∣m) (a b : ℤ) :
    let v := (step m a b)^[5] (0,0)
    v.1 ≡ 5*a [ZMOD 25] ∧ v.2 ≡ 5*b [ZMOD 25] := by
  obtain ⟨c,rfl⟩ := hm
  let p : ℤ × ℤ := (a,b)
  let L := J a b
  have h := step_five (5*c) a b
  dsimp only at h ⊢
  constructor
  · rw [h.1]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(2*c*(L p).1+10*c^2*((L^[2]) p).1+
      25*c^3*((L^[3]) p).1+25*c^4*((L^[4]) p).1), ?_⟩
    dsimp only [L,p]
    ring
  · rw [h.2]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(2*c*(L p).2+10*c^2*((L^[2]) p).2+
      25*c^3*((L^[3]) p).2+25*c^4*((L^[4]) p).2), ?_⟩
    dsimp only [L,p]
    ring

private theorem normalized_pair {m a b : ℤ}
    (ha : Int.fib m = m*a) (hb : Int.fib (m+1) = 1+m*b) (k : ℕ) :
    let v := (step m a b)^[k] (0,0)
    Int.fib ((k:ℤ)*m) = m*v.1 ∧ Int.fib ((k:ℤ)*m+1) = 1+m*v.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      have hprev : Int.fib (m-1) = 1+m*b-m*a := by
        rw [Int.fib_eq_fib_add_two_sub_fib_add_one (m-1),
            show m-1+2=m+1 by omega,show m-1+1=m by omega,ha,hb]
      have h₁ : Int.fib ((m : ℤ)+(k:ℤ)*m) = m*((step m a b) ((step m a b)^[k] (0,0))).1 := by
        rw [Int.fib_add, hprev, ih.1, ih.2, ha]
        simp only [step,J]
        ring
      have h₂ : Int.fib (m+1+(k:ℤ)*m) = 1+m*((step m a b) ((step m a b)^[k] (0,0))).2 := by
        rw [Int.fib_add,show m+1-1=m by omega, ha, hb, ih.1, ih.2]
        simp only [step,J]
        ring
      push_cast
      rw [show ((k:ℤ)+1)*m = m+(k:ℤ)*m by ring,
          show m+(k:ℤ)*m+1 = m+1+(k:ℤ)*m by ring]
      exact ⟨h₁,h₂⟩

/-- A Fibonacci pair returning with normalized coefficients modulo 5
retains those coefficients when the shift is multiplied by 5. -/
theorem pair_lift_five {m a b : ℤ} (hm : 5∣m)
    (ha : Int.fib m ≡ m*a [ZMOD 5*m])
    (hb : Int.fib (m+1) ≡ 1+m*b [ZMOD 5*m]) :
    Int.fib (5*m) ≡ (5*m)*a [ZMOD 25*m] ∧
    Int.fib (5*m+1) ≡ 1+(5*m)*b [ZMOD 25*m] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp ha.symm
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hb.symm
  have hA : Int.fib m = m*(a+5*u) := by
    linear_combination hu
  have hB : Int.fib (m+1) = 1+m*(b+5*v) := by
    linear_combination hv
  have fib := normalized_pair hA hB 5
  have hm5 := step_five_mod25 hm (a+5*u) (b+5*v)
  dsimp only at fib hm5
  norm_num only [Nat.cast_ofNat] at fib
  constructor
  · rw [fib.1]
    have h := hm5.1.mul_left' (c:=m)
    have h' : m*(5*(a+5*u)) ≡ (5*m)*a [ZMOD m*25] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-u, by ring⟩
    simpa only [mul_comm m 25] using h.trans h'
  · rw [fib.2]
    have h := hm5.2.mul_left' (c:=m)
    have h' : m*(5*(b+5*v)) ≡ (5*m)*b [ZMOD m*25] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-v, by ring⟩
    simpa only [mul_comm m 25] using (Int.ModEq.refl 1).add (h.trans h')

end FibonacciResidue


namespace FibonacciResidue

/-- Starting at 120, every successive modulus is five times the preceding one. -/
def residueLevel (e : ℕ) : ℤ := 120 * 5^e

private theorem residueLevel_succ (e : ℕ) : residueLevel (e+1) = 5*residueLevel e := by
  simp only [residueLevel, pow_succ]
  ring

/-- The two coefficients of the returning Fibonacci pair are constant at each level. -/
theorem residue_pair_coefficients (e : ℕ) :
    Int.fib (residueLevel e) ≡ residueLevel e*2 [ZMOD residueLevel (e+1)] ∧
    Int.fib (residueLevel e+1) ≡ 1+residueLevel e [ZMOD residueLevel (e+1)] := by
  induction e with
  | zero => decide +kernel
  | succ e ih =>
      have d : (5:ℤ) ∣ residueLevel e := ⟨24*5^e, by unfold residueLevel; ring⟩
      have hA : Int.fib (residueLevel e) ≡ residueLevel e*2 [ZMOD 5*residueLevel e] := by
        simpa only [residueLevel_succ] using ih.1
      have hB : Int.fib (residueLevel e+1) ≡ 1+residueLevel e*1 [ZMOD 5*residueLevel e] := by
        simpa only [mul_one,residueLevel_succ] using ih.2
      have h := pair_lift_five d hA hB
      rw [residueLevel_succ (e+1),residueLevel_succ e]
      simpa only [mul_one, ← mul_assoc, show (5:ℤ)*5=25 by norm_num] using h

/-- The slope of the one-step Fibonacci map along a residue-level fiber. -/
theorem residue_fib_shift (e : ℕ) (x : ℤ) :
    Int.fib (x+residueLevel e) ≡
      Int.fib x+residueLevel e*(2*Int.fib (x-1)+Int.fib x) [ZMOD residueLevel (e+1)] := by
  obtain ⟨ha,hb⟩ := residue_pair_coefficients e
  have h := (ha.mul_left (Int.fib (x-1))).add (hb.mul_left (Int.fib x))
  rw [← Int.fib_add] at h
  convert h using 1 <;> ring

end FibonacciResidue


namespace FibonacciResidue

/-- The one-step coefficient in the linear congruence along a residue fiber. -/
def fibSlope (x : ℤ) : ℤ := 2*Int.fib (x-1)+Int.fib x

private theorem five_dvd_level (e : ℕ) : (5:ℤ) ∣ residueLevel e :=
  ⟨24*5^e, by unfold residueLevel; ring⟩

private theorem fib_mod5_period (e : ℕ) :
    Function.Periodic (fun x : ℤ => Int.fib x % 5) (residueLevel e) := by
  intro x
  change Int.fib (x+residueLevel e) ≡ Int.fib x [ZMOD 5]
  have h := (residue_fib_shift e x).of_dvd (five_dvd_level (e+1))
  have hmul : (5:ℤ) ∣ residueLevel e * fibSlope x :=
    dvd_mul_of_dvd_left (five_dvd_level e) _
  have hz : residueLevel e * fibSlope x ≡ 0 [ZMOD 5] := hmul.modEq_zero_int
  simpa only [fibSlope, add_zero] using h.trans (hz.add_left (Int.fib x))

theorem fibSlope_period (e : ℕ) :
    Function.Periodic (fun x : ℤ => fibSlope x % 5) (residueLevel e) := by
  intro x
  have h₁ : Int.fib (x+residueLevel e-1) ≡ Int.fib (x-1) [ZMOD 5] := by
    rw [show x+residueLevel e-1 = (x-1)+residueLevel e by ring]
    exact fib_mod5_period e (x-1)
  have h₂ : Int.fib (x+residueLevel e) ≡ Int.fib x [ZMOD 5] :=
    fib_mod5_period e x
  exact (h₁.mul_left 2).add h₂

/-- The linear congruence holds along every integer multiple of the fiber step. -/
theorem residue_fib_shift_multiple (e : ℕ) (x k : ℤ) :
    Int.fib (x+k*residueLevel e) ≡
      Int.fib x+k*residueLevel e*fibSlope x [ZMOD residueLevel (e+1)] := by
  let N := residueLevel e
  let m := residueLevel (e+1)
  have hm : m = N*5 := by
    change residueLevel (e+1) = residueLevel e*5
    rw [residueLevel_succ]
    exact mul_comm _ _
  let g (j : ℤ) := (Int.fib (x+j*N)-j*N*fibSlope x) % m
  have per : Function.Periodic g 1 := by
    intro j
    change Int.fib (x+(j+1)*N)-(j+1)*N*fibSlope x ≡
      Int.fib (x+j*N)-j*N*fibSlope x [ZMOD m]
    have h := residue_fib_shift e (x+j*N)
    change Int.fib (x+j*N+N) ≡
      Int.fib (x+j*N)+N*fibSlope (x+j*N) [ZMOD m] at h
    have hs : fibSlope (x+j*N) ≡ fibSlope x [ZMOD 5] := by
      change fibSlope (x+j*N) % 5 = fibSlope x % 5
      simpa [zsmul_eq_mul] using ((fibSlope_period e).zsmul j) x
    have hscaled : N*fibSlope (x+j*N) ≡ N*fibSlope x [ZMOD m] := by
      rw [hm]
      exact hs.mul_left'
    have result := (h.trans (hscaled.add_left (Int.fib (x+j*N)))).sub_right ((j+1)*N*fibSlope x)
    rw [show x+(j+1)*N = x+j*N+N by ring]
    convert result using 1 <;> ring
  have hk : g k = g 0 := by
    simpa [zsmul_eq_mul] using (per.zsmul k) 0
  change Int.fib (x+k*N)-k*N*fibSlope x ≡ Int.fib (x+0*N)-0*N*fibSlope x [ZMOD m] at hk
  simp only [zero_mul,add_zero,sub_zero] at hk
  have result := hk.add_right (k*N*fibSlope x)
  convert result using 1 <;> ring

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem level_dvd_succ (e : ℕ) : residueLevel e ∣ residueLevel (e+1) := by
  use 5
  rw [residueLevel_succ, mul_comm]

/-- The Fibonacci map is well defined on each of the residue levels. -/
theorem residue_fib_compatible {e : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel e]) :
    Int.fib x ≡ Int.fib y [ZMOD residueLevel e] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp h
  have he : y = x+k*residueLevel e := by simpa only [mul_comm (residueLevel e) k] using hk
  rw [he]
  have h₁ := (residue_fib_shift_multiple e x k).of_dvd (level_dvd_succ e)
  have hz : k*residueLevel e*fibSlope x ≡ 0 [ZMOD residueLevel e] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact ⟨k*fibSlope x, by ring⟩
  exact (h₁.trans (by simpa only [add_zero] using hz.add_left (Int.fib x))).symm

def orbitSlope (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => orbitSlope x j * fibSlope ((Int.fib^[j]) x)

/-- Composition multiplies the one-step slope along the orbit. -/
theorem residue_iterate_shift (e j : ℕ) (x k : ℤ) :
    (Int.fib^[j]) (x+k*residueLevel e) ≡
      (Int.fib^[j]) x+k*residueLevel e*orbitSlope x j [ZMOD residueLevel (e+1)] := by
  induction j with
  | zero => simp [orbitSlope]
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hc := residue_fib_compatible ih
      have hs := residue_fib_shift_multiple e ((Int.fib^[j]) x) (k*orbitSlope x j)
      have he : (Int.fib^[j]) x+(k*orbitSlope x j)*residueLevel e =
          (Int.fib^[j]) x+k*residueLevel e*orbitSlope x j := by ring
      rw [he] at hs
      have hw := hc.trans hs
      simpa only [orbitSlope, mul_assoc, mul_left_comm] using hw

end FibonacciResidue


namespace FibonacciResidue

open Function

theorem residue_iterate_compatible {e : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel e]) (j : ℕ) :
    (Int.fib^[j]) x ≡ (Int.fib^[j]) y [ZMOD residueLevel e] := by
  induction j with
  | zero => exact h
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact residue_fib_compatible ih

theorem orbitSlope_add (x : ℤ) (a b : ℕ) :
    orbitSlope x (a+b) = orbitSlope x a * orbitSlope ((Int.fib^[a]) x) b := by
  induction b with
  | zero => simp [orbitSlope]
  | succ b ih =>
      rw [show a+(b+1) = a+b+1 by omega, orbitSlope, orbitSlope, ih]
      have h : (Int.fib^[a+b]) x = (Int.fib^[b]) ((Int.fib^[a]) x) := by
        rw [Nat.add_comm a b, Function.iterate_add_apply]
      rw [h, mul_assoc]

private theorem fibSlope_compatible {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel 0]) : fibSlope x ≡ fibSlope y [ZMOD 5] := by
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp h
  have hshift := ((fibSlope_period 0).zsmul j) x
  have hrew : fibSlope (x+residueLevel 0*j) % 5 = fibSlope x % 5 := by
    simpa [zsmul_eq_mul,mul_comm j (residueLevel 0)] using hshift
  rw [hj]
  exact hrew.symm

theorem orbitSlope_compatible {x y : ℤ}
    (h : x ≡ y [ZMOD residueLevel 0]) (j : ℕ) :
    orbitSlope x j ≡ orbitSlope y j [ZMOD 5] := by
  induction j with
  | zero => rfl
  | succ j ih =>
      exact ih.mul (fibSlope_compatible (residue_iterate_compatible h j))

/-- Once the four-step slope is one, it is one over every whole block. -/
theorem orbitSlope_blocks {x : ℤ}
    (fixed : (Int.fib^[4]) x ≡ x [ZMOD residueLevel 0])
    (unit : orbitSlope x 4 ≡ 1 [ZMOD 5]) (k : ℕ) :
    orbitSlope x (4*k) ≡ 1 [ZMOD 5] := by
  induction k with
  | zero => simp [orbitSlope]
  | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm (4*k) 4, orbitSlope_add]
      have h := (orbitSlope_compatible fixed (4*k)).trans ih
      simpa only [one_mul] using unit.mul h

end FibonacciResidue


open Function

namespace FibonacciResidue

/-- A return map with slope one lifts its period by at most five. -/
theorem translation_lift_five (f : ℤ → ℤ) (N x : ℤ)
    (compat : ∀ {a b : ℤ}, a ≡ b [ZMOD 5*N] → f a ≡ f b [ZMOD 5*N])
    (linear : ∀ k : ℤ, f (x+k*N) ≡ f x+k*N [ZMOD 5*N])
    (fixed : x ≡ f x [ZMOD N]) : (f^[5]) x ≡ x [ZMOD 5*N] := by
  obtain ⟨b,hb⟩ := Int.modEq_iff_add_fac.mp fixed
  have all (r : ℕ) : (f^[r]) x ≡ x+(r:ℤ)*b*N [ZMOD 5*N] := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Function.iterate_succ_apply']
        have hs := (compat ih).trans (linear ((r:ℤ)*b))
        rw [hb] at hs
        convert hs using 1 <;> push_cast <;> ring
  have hz : (5:ℤ)*b*N ≡ 0 [ZMOD 5*N] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact ⟨b,by ring⟩
  have h : (f^[5]) x ≡ x+(5:ℤ)*b*N [ZMOD 5*N] := all 5
  exact h.trans (by simpa only [add_zero] using hz.add_left x)

end FibonacciResidue


namespace FibonacciResidue

open Function

/-- The period on a four-periodic base fiber grows by at most five at each level. -/
theorem orbit_upper_lift {x : ℤ}
    (fixed : (Int.fib^[4]) x ≡ x [ZMOD residueLevel 0])
    (unit : orbitSlope x 4 ≡ 1 [ZMOD 5]) :
    ∀ e : ℕ, (Int.fib^[4*5^e]) x ≡ x [ZMOD residueLevel e] := by
  intro e
  induction e with
  | zero => simpa using fixed
  | succ e ih =>
      let n := 4*5^e
      let N := residueLevel e
      let F := Int.fib^[n]
      have compat {a b : ℤ} (h : a ≡ b [ZMOD 5*N]) : F a ≡ F b [ZMOD 5*N] := by
        have he : 5*N = residueLevel (e+1) := (residueLevel_succ e).symm
        rw [he] at h ⊢
        exact residue_iterate_compatible h n
      have linear (k : ℤ) : F (x+k*N) ≡ F x+k*N [ZMOD 5*N] := by
        have us : orbitSlope x n ≡ 1 [ZMOD 5] := orbitSlope_blocks fixed unit (5^e)
        have hs : k*N*orbitSlope x n ≡ k*N [ZMOD 5*N] := by
          have h := us.mul_left' (c:=N)
          simpa only [mul_one,mul_comm N 5,mul_assoc] using h.mul_left k
        have h := residue_iterate_shift e n x k
        rw [residueLevel_succ] at h
        exact h.trans (hs.add_left (F x))
      have h := translation_lift_five F N x compat linear ih.symm
      rw [residueLevel_succ, pow_succ, ← Nat.mul_assoc, Function.iterate_mul]
      exact h

end FibonacciResidue


open Function

namespace FibonacciResidue

/-- A returning Fibonacci pair gives a period for all integer inputs. -/
theorem int_period_of_pair {m p : ℤ}
    (hzero : Int.fib p ≡ 0 [ZMOD m]) (hone : Int.fib (p+1) ≡ 1 [ZMOD m]) :
    Function.Periodic (fun n : ℤ => Int.fib n % m) p := by
  intro n
  change Int.fib (n+p) ≡ Int.fib n [ZMOD m]
  rw [Int.fib_add]
  simpa using (hzero.mul_left (Int.fib (n-1))).add (hone.mul_left (Int.fib n))

/-- The same finite projection computes the registered iterates on integer inputs. -/
theorem int_iterate_project {m : ℤ}
    (hzero : Int.fib m ≡ 0 [ZMOD m]) (hone : Int.fib (m+1) ≡ 1 [ZMOD m]) :
    ∀ k : ℕ, ∀ n : ℤ, (Int.fib^[k]) n % m = ((fun q => Int.fib q % m)^[k]) (n % m) := by
  have periodic := int_period_of_pair hzero hone
  have hmod (n : ℤ) : Int.fib n % m = Int.fib (n % m) % m := by
    have h := (periodic.zsmul (n/m)) (n % m)
    have hcalc : n % m + (n/m) • m = n := by
      calc
        _ = n % m + m*(n/m) := by simp [zsmul_eq_mul, mul_comm]
        _ = n := Int.emod_add_mul_ediv _ _
    change Int.fib (n % m + (n/m) • m) % m = _ at h
    rw [hcalc] at h
    exact h
  intro k n
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hmod]

end FibonacciResidue



namespace FibonacciResidue

open Function

def step120 (x : ℤ) := Int.fib x % 120

private theorem returns120 : Int.fib 120 ≡ 0 [ZMOD 120] ∧ Int.fib 121 ≡ 1 [ZMOD 120] := by
  decide +kernel

private theorem step120_small (k : ℕ) {x : ℤ} (hzero : 0 ≤ x) (hlt : x < 120) :
    0 ≤ (step120^[k]) x ∧ (step120^[k]) x < 120 := by
  cases k with
  | zero => exact ⟨hzero,hlt⟩
  | succ k =>
      rw [Function.iterate_succ_apply']
      exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

private theorem step120_table :
    ∀ x : Fin 120, (step120^[8]) (x.val : ℤ) = (step120^[4]) (x.val : ℤ) := by
  decide +kernel

private theorem step120_stable {x : ℤ} (hzero : 0 ≤ x) (hlt : x < 120) :
    ∀ k : ℕ, 4 ≤ k → (step120^[k+4]) x = (step120^[k]) x := by
  let i : Fin 120 := ⟨x.toNat, by omega⟩
  have hcast : (i.val : ℤ) = x := Int.toNat_of_nonneg hzero
  have htable := step120_table i
  rw [hcast] at htable
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 4+j+4 = j+8 by omega, show 4+j = j+4 by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, htable]

private theorem step120_project (k : ℕ) (x : ℤ) :
    (Int.fib^[k]) x ≡ (step120^[k]) (x % 120) [ZMOD 120] := by
  show (Int.fib^[k]) x % 120 = (step120^[k]) (x % 120) % 120
  rw [int_iterate_project returns120.1 returns120.2]
  obtain ⟨hl,hu⟩ := step120_small k (Int.emod_nonneg x (by decide)) (Int.emod_lt_of_pos x (by decide))
  rw [Int.emod_eq_of_lt hl hu]
  rfl

private def shift (k : ℕ) := (step120^[k]) 24 % 5

private theorem shift_period : Function.Periodic shift 4 := by
  intro k
  unfold shift
  rw [Function.iterate_add_apply]
  have h : (step120^[4]) 24 = 24 := by decide +kernel
  rw [h]

private theorem shift_residues : shift 0 = 4 ∧ shift 1 = 3 ∧ shift 2 = 1 ∧ shift 3 = 2 := by
  decide +kernel

end FibonacciResidue


namespace FibonacciResidue

def cycleSlope (x : ℤ) : ℤ := (2*Int.fib (x-1)+Int.fib x) % 5

/-- Every periodic residue modulo 120 has unit four-step slope modulo 5. -/
theorem cycle_slope_table :
    ∀ i : Fin 120, (step120^[4]) (i.val : ℤ) = (i.val : ℤ) →
      (∏ j ∈ Finset.range 4, cycleSlope ((step120^[j]) (i.val : ℤ))) % 5 = 1 := by
  decide +kernel

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem slope_prod (x : ℤ) (j : ℕ) :
    orbitSlope x j = ∏ k ∈ Finset.range j, fibSlope ((Int.fib^[k]) x) := by
  induction j with
  | zero => simp [orbitSlope]
  | succ j ih => rw [orbitSlope,Finset.prod_range_succ,ih]

theorem base_orbit_unit (x : ℤ)
    (fixed : (Int.fib^[4]) x ≡ x [ZMOD residueLevel 0]) :
    orbitSlope x 4 ≡ 1 [ZMOD 5] := by
  let y := x%120
  have hlo : 0 ≤ y := Int.emod_nonneg _ (by decide)
  have hhi : y < 120 := Int.emod_lt_of_pos _ (by decide)
  let i : Fin 120 := ⟨y.toNat, by omega⟩
  have hi : (i.val:ℤ) = y := Int.toNat_of_nonneg hlo
  have project (j : ℕ) :
      (Int.fib^[j]) x ≡ (step120^[j]) y [ZMOD residueLevel 0] := step120_project j x
  have proj4 := int_iterate_project returns120.1 returns120.2 4 x
  have fixed' : (step120^[4]) y = y := by
    change (Int.fib^[4]) x % 120 = x%120 at fixed
    change (Int.fib^[4]) x % 120 = (step120^[4]) y at proj4
    exact proj4.symm.trans fixed
  have table := cycle_slope_table i (by simpa only [hi] using fixed')
  rw [hi] at table
  rw [slope_prod]
  have hp (s : Finset ℕ) :
      (∏ j ∈ s, fibSlope ((Int.fib^[j]) x)) ≡
        (∏ j ∈ s, cycleSlope ((step120^[j]) y)) [ZMOD 5] := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
        rw [Finset.prod_insert hj,Finset.prod_insert hj]
        have hs := fibSlope_compatible (project j)
        have hmod : fibSlope ((step120^[j]) y) ≡ cycleSlope ((step120^[j]) y) [ZMOD 5] :=
          (Int.mod_modEq _ _).symm
        exact (hs.trans hmod).mul ih
  apply (hp _).trans
  change _ % 5 = 1 % 5
  rw [show (1:ℤ)%5=1 by decide]
  exact table

/-- The claimed upper period holds for all powers and every divisor of 24. -/
theorem eventual_period_all_levels (d e : ℕ) (hd : d∣24) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ x : ℤ,
      (Int.fib^[m+4*5^e]) x ≡ (Int.fib^[m]) x [ZMOD ((d*5^(e+1):ℕ):ℤ)] := by
  refine ⟨4,?_⟩
  intro m hm x
  let y := (Int.fib^[m]) x
  have fixed : (Int.fib^[4]) y ≡ y [ZMOD residueLevel 0] := by
    rw [← Function.iterate_add_apply, Nat.add_comm 4 m]
    have h₁ := step120_project (m+4) x
    have h₂ := step120_project m x
    rw [step120_stable (Int.emod_nonneg x (by decide)) (Int.emod_lt_of_pos x (by decide)) m hm] at h₁
    exact h₁.trans h₂.symm
  have hlift := orbit_upper_lift fixed (base_orbit_unit y fixed) e
  have hdvd : ((d*5^(e+1):ℕ):ℤ)∣residueLevel e := by
    obtain ⟨k,hk⟩ := hd
    have hcast : (24:ℤ)=d*k := by exact_mod_cast hk
    refine ⟨k,?_⟩
    push_cast
    rw [pow_succ]
    calc
      residueLevel e = 5^e*5*24 := by unfold residueLevel; ring
      _ = _ := by rw [hcast]; ring
  rw [Nat.add_comm m (4*5^e), Function.iterate_add_apply]
  exact hlift.of_dvd hdvd

end FibonacciResidue


namespace FibonacciResidue

open Function

theorem level_pair_returns (e : ℕ) :
    Int.fib (residueLevel e) ≡ 0 [ZMOD residueLevel e] ∧
    Int.fib (residueLevel e+1) ≡ 1 [ZMOD residueLevel e] := by
  have h := residue_pair_coefficients e
  have ha : residueLevel e*2 ≡ 0 [ZMOD residueLevel e] :=
    Int.modEq_zero_iff_dvd.mpr ⟨2,rfl⟩
  have hb : residueLevel e ≡ 0 [ZMOD residueLevel e] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  exact ⟨(h.1.of_dvd (level_dvd_succ e)).trans ha,
    (h.2.of_dvd (level_dvd_succ e)).trans (by simpa only [add_zero] using hb.add_left 1)⟩

private def fastResidue (m x : ℤ) : ℤ := (Nat.fastFib x.toNat : ℤ)%m

private theorem fastResidue_fib (m x : ℤ) (hx : 0 ≤ x) :
    fastResidue m x = Int.fib x % m := by
  unfold fastResidue
  rw [Nat.fastFib_eq, ← Int.fib_natCast, Int.toNat_of_nonneg hx]

private theorem fastResidue_iterate (m : ℤ) (hm : 0 < m) (x : ℤ) (hx : 0 ≤ x) :
    ∀ j : ℕ, ((fun z : ℤ => Int.fib z % m)^[j]) x = ((fastResidue m)^[j]) x := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have hz : 0 ≤ ((fastResidue m)^[j]) x := by
        cases j with
        | zero => exact hx
        | succ j =>
            rw [Function.iterate_succ_apply']
            exact Int.emod_nonneg _ hm.ne'
      rw [ih,fastResidue_fib m _ hz]

/-- Exact initial displacement for the persistent orbit of 24. -/
theorem first_witness_displacement :
    (Int.fib^[20]) 24 ≡ 624 [ZMOD 3000] := by
  have h := level_pair_returns 2
  change Int.fib 3000 ≡ 0 [ZMOD 3000] ∧ Int.fib 3001 ≡ 1 [ZMOD 3000] at h
  change (Int.fib^[20]) 24 % 3000 = 624 % 3000
  rw [int_iterate_project h.1 h.2]
  change ((fun z : ℤ => Int.fib z % 3000)^[20]) 24 = 624
  rw [fastResidue_iterate 3000 (by decide) 24 (by decide)]
  decide +kernel

end FibonacciResidue


open Function

namespace FibonacciResidue

def pairSlope (a b x : ℤ) : ℤ := a*Int.fib (x-1)+b*Int.fib x

/-- At every modulus qN with q dividing N, the exact returning pair
gives a linear congruence along a fiber. -/
theorem fib_generic_fiber (N q a b : ℤ) (hdiv : q∣N)
    (ha : Int.fib N = N*a) (hb : Int.fib (N+1) = 1+N*b) (x k : ℤ) :
    Int.fib (x+k*N) ≡ Int.fib x+k*N*pairSlope a b x [ZMOD q*N] := by
  have exactStep (z : ℤ) : Int.fib (z+N) = Int.fib z+N*pairSlope a b z := by
    rw [Int.fib_add,ha,hb]
    unfold pairSlope
    ring
  have fibPeriod : Function.Periodic (fun z : ℤ => Int.fib z % q) N := by
    intro z
    change Int.fib (z+N) ≡ Int.fib z [ZMOD q]
    rw [exactStep]
    have h : N*pairSlope a b z ≡ 0 [ZMOD q] := (dvd_mul_of_dvd_left hdiv _).modEq_zero_int
    simpa only [add_zero] using h.add_left (Int.fib z)
  have slopePeriod : Function.Periodic (fun z : ℤ => pairSlope a b z % q) N := by
    intro z
    have h₁ : Int.fib (z+N-1) ≡ Int.fib (z-1) [ZMOD q] := by
      rw [show z+N-1=z-1+N by ring]
      exact fibPeriod (z-1)
    have h₂ : Int.fib (z+N) ≡ Int.fib z [ZMOD q] := fibPeriod z
    exact (h₁.mul_left a).add (h₂.mul_left b)
  let g (j : ℤ) := (Int.fib (x+j*N)-j*N*pairSlope a b x) % (q*N)
  have per : Function.Periodic g 1 := by
    intro j
    change Int.fib (x+(j+1)*N)-(j+1)*N*pairSlope a b x ≡
      Int.fib (x+j*N)-j*N*pairSlope a b x [ZMOD q*N]
    rw [show x+(j+1)*N = x+j*N+N by ring,exactStep]
    have hs : pairSlope a b (x+j*N) ≡ pairSlope a b x [ZMOD q] := by
      change pairSlope a b (x+j*N) % q = pairSlope a b x % q
      simpa [zsmul_eq_mul] using ((slopePeriod.zsmul j) x)
    have hscaled : N*pairSlope a b (x+j*N) ≡ N*pairSlope a b x [ZMOD q*N] := by
      rw [mul_comm q N]; exact hs.mul_left'
    have result := (hscaled.add_left (Int.fib (x+j*N))).sub_right ((j+1)*N*pairSlope a b x)
    convert result using 1 <;> ring
  have hk : g k = g 0 := by simpa [zsmul_eq_mul] using (per.zsmul k) 0
  change Int.fib (x+k*N)-k*N*pairSlope a b x ≡
    Int.fib (x+0*N)-0*N*pairSlope a b x [ZMOD q*N] at hk
  simp only [zero_mul,add_zero,sub_zero] at hk
  have result := hk.add_right (k*N*pairSlope a b x)
  convert result using 1 <;> ring

end FibonacciResidue


namespace FibonacciResidue

open Function

def pairOrbitSlope (a b x : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => pairOrbitSlope a b x j * pairSlope a b ((Int.fib^[j]) x)

theorem fib_generic_iterate_fiber (N q a b : ℤ) (hdiv : q∣N)
    (ha : Int.fib N = N*a) (hb : Int.fib (N+1) = 1+N*b)
    (compat : ∀ {u v : ℤ}, u ≡ v [ZMOD q*N] → Int.fib u ≡ Int.fib v [ZMOD q*N])
    (x k : ℤ) (j : ℕ) :
    (Int.fib^[j]) (x+k*N) ≡
      (Int.fib^[j]) x+k*N*pairOrbitSlope a b x j [ZMOD q*N] := by
  induction j with
  | zero => simp [pairOrbitSlope]
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hc := compat ih
      have hs := fib_generic_fiber N q a b hdiv ha hb ((Int.fib^[j]) x) (k*pairOrbitSlope a b x j)
      have he : (Int.fib^[j]) x+(k*pairOrbitSlope a b x j)*N =
          (Int.fib^[j]) x+k*N*pairOrbitSlope a b x j := by ring
      rw [he] at hs
      simpa only [pairOrbitSlope,mul_assoc,mul_left_comm] using hc.trans hs

theorem pairOrbitSlope_mod5 {a b : ℤ} (ha : a ≡ 2 [ZMOD 5]) (hb : b ≡ 1 [ZMOD 5])
    (x : ℤ) (j : ℕ) : pairOrbitSlope a b x j ≡ orbitSlope x j [ZMOD 5] := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hs (z : ℤ) : pairSlope a b z ≡ fibSlope z [ZMOD 5] := by
        unfold pairSlope fibSlope
        simpa only [one_mul] using (ha.mul_right (Int.fib (z-1))).add (hb.mul_right (Int.fib z))
      exact ih.mul (hs ((Int.fib^[j]) x))

theorem exact_level_pair (e : ℕ) :
    ∃ a b : ℤ, Int.fib (residueLevel e) = residueLevel e*a ∧
      Int.fib (residueLevel e+1) = 1+residueLevel e*b ∧
      a ≡ 2 [ZMOD 5] ∧ b ≡ 1 [ZMOD 5] := by
  have h := residue_pair_coefficients e
  rw [residueLevel_succ] at h
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp h.1.symm
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp h.2.symm
  refine ⟨2+5*a,1+5*b,?_ ,?_ ,?_ ,?_⟩
  · linear_combination ha
  · linear_combination hb
  · exact Int.modEq_iff_dvd.mpr ⟨-a,by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-b,by ring⟩

end FibonacciResidue


open Function

namespace FibonacciResidue

/-- An affine map with slope 1 modulo 5 adds five displacements in five
iterations, modulo 25. This is the algebraic part of the cycle lift. -/
theorem affine_five_mod25 (a b x : ℤ) (ha : a ≡ 1 [ZMOD 5]) :
    ((fun y : ℤ => a*y+b)^[5]) x ≡ x+5*b [ZMOD 25] := by
  have eval :
      ((fun y : ℤ => a*y+b)^[5]) x = a^5*x + b*(1+a+a^2+a^3+a^4) := by
    simp [Function.iterate_succ_apply']
    ring
  rw [eval]
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ha.symm
  have hs : a=1+5*k := by linarith
  rw [hs]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(k+10*k^2+50*k^3+125*k^4+125*k^5)*x
      -(2*k+10*k^2+25*k^3+25*k^4)*b, ?_⟩
  ring

end FibonacciResidue


namespace FibonacciResidue

open Function

/-- A unit-slope affine return preserves its normalized displacement when
the return time is multiplied by five. -/
theorem affine_return_lift (f : ℤ → ℤ) (N x a b : ℤ)
    (compat : ∀ {u v : ℤ}, u ≡ v [ZMOD 25*N] → f u ≡ f v [ZMOD 25*N])
    (linear : ∀ k : ℤ, f (x+k*N) ≡ f x+k*N*a [ZMOD 25*N])
    (fixed : f x ≡ x+b*N [ZMOD 25*N])
    (ha : a ≡ 1 [ZMOD 5]) :
    (f^[5]) x ≡ x+5*b*N [ZMOD 25*N] := by
  let g (u : ℤ) := a*u+b
  have track (r : ℕ) : (f^[r]) x ≡ x+((g^[r]) 0)*N [ZMOD 25*N] := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        let k := (g^[r]) 0
        have ht := (linear k).trans (fixed.add_right (k*N*a))
        have he : x+b*N+k*N*a = x+g k*N := by dsimp [g]; ring
        rw [he] at ht
        exact (compat ih).trans ht
  have hf : (g^[5]) 0 ≡ 5*b [ZMOD 25] := by
    simpa only [zero_add] using affine_five_mod25 a b 0 ha
  have hs : (g^[5]) 0*N ≡ 5*b*N [ZMOD 25*N] := hf.mul_right'
  exact (track 5).trans (hs.add_left x)

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem witness_fixed120 : (Int.fib^[4]) 24 ≡ 24 [ZMOD residueLevel 0] := by
  have h := step120_project 4 24
  have hnum : (step120^[4]) (24%120) = 24 := by decide +kernel
  rw [hnum] at h
  exact h

private theorem witness_increment (e : ℕ) (he : 1 ≤ e)
    (ih : (Int.fib^[4*5^e]) 24 ≡ 24+residueLevel e [ZMOD residueLevel (e+1)]) :
    (Int.fib^[4*5^(e+1)]) 24 ≡ 24+residueLevel (e+1) [ZMOD residueLevel (e+2)] := by
  let N := residueLevel e
  let n := 4*5^e
  let F := Int.fib^[n]
  have hn : N ≠ 0 := by dsimp [N,residueLevel]; positivity
  have h₁ : residueLevel (e+1)=5*N := residueLevel_succ e
  have h₂ : residueLevel (e+2)=25*N := by
    rw [show e+2=(e+1)+1 by omega,residueLevel_succ,h₁]
    ring
  have h25 : (25:ℤ) ∣ N := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
    refine ⟨24*5^j,?_⟩
    dsimp [N,residueLevel]
    rw [hj,pow_add]
    norm_num <;> ring
  obtain ⟨a,b,ha,hb,ham,hbm⟩ := exact_level_pair e
  have oneCompat {x y : ℤ} (h : x ≡ y [ZMOD 25*N]) :
      Int.fib x ≡ Int.fib y [ZMOD 25*N] := by
    rw [← h₂] at h ⊢
    exact residue_fib_compatible h
  have manyCompat {x y : ℤ} (h : x ≡ y [ZMOD 25*N]) : F x ≡ F y [ZMOD 25*N] := by
    rw [← h₂] at h ⊢
    exact residue_iterate_compatible h n
  have huo : orbitSlope 24 4 ≡ 1 [ZMOD 5] := base_orbit_unit _ witness_fixed120
  have slope_unit : pairOrbitSlope a b 24 n ≡ 1 [ZMOD 5] :=
    (pairOrbitSlope_mod5 ham hbm 24 n).trans (orbitSlope_blocks witness_fixed120 huo (5^e))
  have hfixed : F 24 ≡ 24 [ZMOD N] := orbit_upper_lift witness_fixed120 huo e
  obtain ⟨c,hc⟩ := Int.modEq_iff_add_fac.mp hfixed.symm
  have hce : F 24 = 24+c*N := by simpa only [mul_comm N c] using hc
  have hfixed' : F 24 ≡ 24+c*N [ZMOD 25*N] := by rw [hce]
  have hc1 : c ≡ 1 [ZMOD 5] := by
    rw [h₁] at ih
    change F 24 ≡ 24+N [ZMOD 5*N] at ih
    rw [hce] at ih
    have h := Int.ModEq.add_left_cancel' 24 ih
    apply Int.ModEq.mul_right_cancel' hn
    simpa only [one_mul] using h
  have line (k : ℤ) : F (24+k*N) ≡ F 24+k*N*pairOrbitSlope a b 24 n [ZMOD 25*N] :=
    fib_generic_iterate_fiber N 25 a b h25 ha hb oneCompat 24 k n
  have hl := affine_return_lift F N 24 (pairOrbitSlope a b 24 n) c manyCompat line hfixed' slope_unit
  have hscale : 5*c*N ≡ 5*N [ZMOD 25*N] := by
    have h : c*(5*N) ≡ 1*(5*N) [ZMOD 5*(5*N)] := hc1.mul_right'
    convert h using 1 <;> ring
  rw [h₁,h₂,pow_succ,← Nat.mul_assoc,Function.iterate_mul]
  exact hl.trans (hscale.add_left 24)

/-- The orbit of 24 has a nonzero first displacement at every lift above 120. -/
theorem witness_displacement : ∀ e : ℕ,
    (Int.fib^[4*5^(e+1)]) 24 ≡ 24+residueLevel (e+1) [ZMOD residueLevel ((e+1)+1)] := by
  intro e
  induction e with
  | zero => exact first_witness_displacement
  | succ e ih => exact witness_increment (e+1) (by omega) ih

end FibonacciResidue


open Function

namespace FibonacciResidue

private def sequenceShift (s : ℕ → ℤ) (j : ℕ) : ℤ := s (j+1)

private theorem sequenceShift_iterate (s : ℕ → ℤ) (n j : ℕ) :
    ((sequenceShift^[n]) s) j = s (j+n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((sequenceShift^[n]) s) (j+1) = s (j+(n+1))
      rw [ih]
      congr 1
      omega

private theorem sequenceShift_periodic (s : ℕ → ℤ) (n : ℕ) :
    IsPeriodicPt sequenceShift n s ↔ Function.Periodic s n := by
  constructor
  · intro h j
    have hh := congrFun h j
    rwa [sequenceShift_iterate] at hh
  · intro h
    funext j
    rw [sequenceShift_iterate]
    exact h j

/-- To prove a known positive period is minimal, rule out its quotient by
each prime divisor. -/
theorem period_dvd_of_prime_obstructions (s : ℕ → ℤ) (L : ℕ)
    (hL : Function.Periodic s L)
    (obstruct : ∀ p : ℕ, p.Prime → p∣L → ¬Function.Periodic s (L/p))
    (u : ℕ) (hu : Function.Periodic s u) : L∣u := by
  let p := minimalPeriod sequenceShift s
  have hPL : p∣L := ((sequenceShift_periodic s L).mpr hL).minimalPeriod_dvd
  obtain ⟨q,hq⟩ := hPL
  by_cases hq1 : q=1
  · have he : L=p := by simpa only [hq1,mul_one] using hq
    rw [he]
    exact ((sequenceShift_periodic s u).mpr hu).minimalPeriod_dvd
  · obtain ⟨r,hr,hpr⟩ := Nat.exists_prime_and_dvd hq1
    have hRL : r∣L := by rw [hq]; exact dvd_mul_of_dvd_right hpr _
    have hperiod : p∣L/r := by
      obtain ⟨k,hk⟩ := hpr
      rw [hq,hk,show p*(r*k)=r*(p*k) by ring,Nat.mul_div_cancel_left _ hr.pos]
      exact ⟨k,rfl⟩
    have hh : IsPeriodicPt sequenceShift (L/r) s :=
      isPeriodicPt_iff_minimalPeriod_dvd.mpr hperiod
    exact (obstruct r hr hRL ((sequenceShift_periodic s (L/r)).mp hh)).elim

/-- A later period of an already periodic sequence is a period from time zero. -/
theorem periodic_of_eventual {s : ℕ → ℤ} {L u M : ℕ} (hL : Function.Periodic s L)
    (pos : 0 < L) (h : ∀ m : ℕ, M ≤ m → s (m+u) = s m) : Function.Periodic s u := by
  intro j
  have hle : M ≤ j+M*L := by
    have hp : M*1≤M*L := Nat.mul_le_mul_left _ (by omega : 1≤L)
    omega
  have ht := h (j+M*L) hle
  have h₁ := (hL.nat_mul M) (j+u)
  have h₂ := (hL.nat_mul M) j
  change s ((j+u)+M*L)=s (j+u) at h₁
  change s (j+M*L)=s j at h₂
  rw [show j+M*L+u=(j+u)+M*L by omega,h₁,h₂] at ht
  exact ht

end FibonacciResidue


namespace FibonacciResidue

open Function

private theorem witness_displacement_zero : (Int.fib^[4]) 24 ≡ 144 [ZMOD 600] := by
  have h := level_pair_returns 1
  change Int.fib 600 ≡ 0 [ZMOD 600] ∧ Int.fib 601 ≡ 1 [ZMOD 600] at h
  change (Int.fib^[4]) 24 % 600 = 144 % 600
  rw [int_iterate_project h.1 h.2]
  change ((fun z : ℤ => Int.fib z % 600)^[4]) 24 = 144
  rw [fastResidue_iterate 600 (by decide) 24 (by decide)]
  decide +kernel

private theorem power_dvd_level (e : ℕ) : ((5^(e+1):ℕ):ℤ)∣residueLevel e := by
  refine ⟨24,?_⟩
  push_cast
  rw [pow_succ]
  unfold residueLevel
  ring

/-- The orbit of 24 forces the claimed full period modulo the power of five. -/
theorem witness_forces_period (e u : ℕ)
    (hyp : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        (Int.fib^[j+u]) 24 ≡ (Int.fib^[j]) 24 [ZMOD ((5^(e+1):ℕ):ℤ)]) :
    4*5^e ∣ u := by
  let L := 4*5^e
  let m := ((5^(e+1):ℕ):ℤ)
  let s (j : ℕ) := (Int.fib^[j]) 24 % m
  have hL : Function.Periodic s L := by
    intro j
    change (Int.fib^[j+L]) 24 ≡ (Int.fib^[j]) 24 [ZMOD m]
    rw [Function.iterate_add_apply]
    have hx := orbit_upper_lift witness_fixed120 (base_orbit_unit 24 witness_fixed120) e
    exact (residue_iterate_compatible hx j).of_dvd (power_dvd_level e)
  obtain ⟨M,hM⟩ := hyp
  have hu : Function.Periodic s u := periodic_of_eventual hL (by dsimp [L]; positivity) hM
  refine period_dvd_of_prime_obstructions s L hL ?_ u hu
  intro r hr hrL
  have hcase : r=2 ∨ r=5 := by
    change r∣4*5^e at hrL
    rcases hr.dvd_mul.mp hrL with h | h
    · left
      rw [show (4:ℕ)=2^2 by decide] at h
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h)
  intro hp
  have h0 := hp 0
  change s (0+L/r)=s 0 at h0
  rw [zero_add] at h0
  change (Int.fib^[L/r]) 24 ≡ 24 [ZMOD m] at h0
  rcases hcase with rfl | rfl
  · have half : L/2=2*5^e := by
      change (4*5^e)/2=2*5^e
      rw [show 4*5^e=2*(2*5^e) by ring,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [half] at h0
    have divide5 : (5:ℤ)∣m := by
      refine ⟨5^e,?_⟩
      dsimp [m]; push_cast; rw [pow_succ,mul_comm]
    have p := (step120_project (2*5^e) 24).of_dvd (by decide : (5:ℤ)∣120)
    have eq : shift (2*5^e) = 4 := (p.symm.trans (h0.of_dvd divide5))
    let j := 2*5^e
    have rem : j%4=2 := by
      have base : (5:ℕ) ≡ 1 [MOD 4] := by decide
      have h := (base.pow e).mul_left 2
      change j%4=(2*1^e)%4 at h
      simpa using h
    have hp := (shift_period.nat_mul (j/4)) (j%4)
    change shift (j%4+(j/4)*4)=shift (j%4) at hp
    rw [show j%4+(j/4)*4=j by rw [Nat.mul_comm (j/4),Nat.mod_add_div],rem] at hp
    rw [shift_residues.2.2.1] at hp
    linarith only [eq,hp]
  · cases e with
    | zero =>
        have hn : ¬ (5:ℕ)∣4 := by decide
        exact hn hrL
    | succ e =>
        have fifth : L/5=4*5^e := by
          change (4*5^(e+1))/5=4*5^e
          rw [show 4*5^(e+1)=5*(4*5^e) by rw [pow_succ]; ring,
              Nat.mul_div_cancel_left _ (by decide : 0<5)]
        rw [fifth] at h0
        have h : (Int.fib^[4*5^e]) 24 ≡ 24+residueLevel e [ZMOD residueLevel (e+1)] := by
          cases e with
          | zero => exact witness_displacement_zero
          | succ e => exact witness_displacement e
        have hd : m∣residueLevel (e+1) := power_dvd_level (e+1)
        have hbad := (h.of_dvd hd).symm.trans h0
        have hsub := Int.ModEq.add_left_cancel' 24 (show 24+residueLevel e ≡ 24+0 [ZMOD m] by
          simpa only [add_zero] using hbad)
        have hD := Int.modEq_zero_iff_dvd.mp hsub
        have hm : m = 25*5^e := by
          dsimp [m]
          push_cast
          rw [show e+1+1=e+2 by omega,pow_add]
          norm_num <;> ring
        rw [hm] at hD
        change 25*5^e∣120*5^e at hD
        have impossible : (25:ℤ)∣120 := Int.dvd_of_mul_dvd_mul_right (by positivity : (5:ℤ)^e≠0) hD
        exact (by decide : ¬ (25:ℤ)∣120) impossible

end FibonacciResidue


/-- The Fibonacci iteration period at every power of five, with the stated factors of 24. -/
theorem OMA.solution : OMA.R_oeis_a395523_R1.H2 := by
  unfold OMA.R_oeis_a395523_R1.H2 OMA.S_oeis_a395523.conjectureTwo
  intro d e hd he
  cases e with
  | zero => omega
  | succ e =>
      simp only [Nat.succ_sub_one]
      unfold OMA.S_oeis_a395523.leastPeriod
      refine ⟨by positivity, FibonacciResidue.eventual_period_all_levels d e hd, ?_⟩
      intro u hu hyp
      obtain ⟨N,hN⟩ := hyp
      have divisor : ((5^(e+1):ℕ):ℤ) ∣ ((d*5^(e+1):ℕ):ℤ) := by
        refine ⟨d, ?_⟩
        push_cast
        ring
      have h := FibonacciResidue.witness_forces_period e u
        ⟨N,fun j hj => (hN j hj 24).of_dvd divisor⟩
      exact Nat.le_of_dvd hu h
