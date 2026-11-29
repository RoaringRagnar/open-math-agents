import OMAStatements.S_oeis_a279212
import Mathlib

/-!
# Parity of the visible-cell array

Alec Jones proved the finite-column assertion by induction on the column number.
The row argument uses a bivariate generating function over `ZMod 2` and shows
that each row has irrational generating series. The two diagonal assertions
are the remaining hypotheses.
-/

namespace VisibleParity

open OMA.S_oeis_a279212 Finset

private def place (i j : ℕ) : ℕ := (i + j) * (i + j + 1) / 2 + j

private theorem tri_succ (n : ℕ) :
    (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + n + 1 := by
  have he : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem place_lt_of_sum_lt {i j k l : ℕ} (h : i + j < k + l) :
    place i j < place k l := by
  have hm : (i + j + 1) * (i + j + 1 + 1) ≤ (k + l) * (k + l + 1) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  have hd := Nat.div_le_div_right (c := 2) hm
  rw [tri_succ] at hd
  unfold place
  omega

private theorem place_col {i j k : ℕ} (h : k < i) : place k j < place i j :=
  place_lt_of_sum_lt (by omega)

private theorem place_row {i j k : ℕ} (h : k < j) : place i k < place i j :=
  place_lt_of_sum_lt (by omega)

private theorem place_anti {i j k : ℕ} (h : k < j) : place (i + j - k) k < place i j := by
  have he : i + j - k + k = i + j := by omega
  unfold place
  rw [he]
  omega

private theorem place_diag {i j k : ℕ} (h : k < min i j) :
    place (i - k - 1) (j - k - 1) < place i j :=
  place_lt_of_sum_lt (by omega)

private theorem fuel_stable {f g i j : ℕ} (hf : place i j < f) (hg : place i j < g) :
    Tf f i j = Tf g i j := by
  induction f generalizing g i j with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [Tf, Tf]
      split_ifs
      · rfl
      · congr 1
        · congr 1
          · congr 1
            · apply Finset.sum_congr rfl
              intro k hk
              have h := place_col (j := j) (mem_range.mp hk)
              exact ih (by omega) (by omega)
            · apply Finset.sum_congr rfl
              intro k hk
              have h := place_row (i := i) (mem_range.mp hk)
              exact ih (by omega) (by omega)
          · apply Finset.sum_congr rfl
            intro k hk
            have h := place_anti (i := i) (mem_range.mp hk)
            exact ih (by omega) (by omega)
        · apply Finset.sum_congr rfl
          intro k hk
          have h := place_diag (mem_range.mp hk)
          exact ih (by omega) (by omega)

private theorem exact_recurrence (i j : ℕ) :
    T i j = if i = 0 ∧ j = 0 then 1 else
      (∑ k ∈ range i, T k j) + (∑ k ∈ range j, T i k) +
      (∑ k ∈ range j, T (i + j - k) k) +
      (∑ k ∈ range (min i j), T (i - k - 1) (j - k - 1)) := by
  change Tf (place i j + 1) i j = _
  rw [Tf]
  split_ifs
  · rfl
  · congr 1
    · congr 1
      · congr 1
        · apply Finset.sum_congr rfl
          intro k hk
          exact fuel_stable (place_col (mem_range.mp hk)) (Nat.lt_succ_self _)
        · apply Finset.sum_congr rfl
          intro k hk
          exact fuel_stable (place_row (mem_range.mp hk)) (Nat.lt_succ_self _)
      · apply Finset.sum_congr rfl
        intro k hk
        exact fuel_stable (place_anti (mem_range.mp hk)) (Nat.lt_succ_self _)
    · apply Finset.sum_congr rfl
      intro k hk
      exact fuel_stable (place_diag (mem_range.mp hk)) (Nat.lt_succ_self _)

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset

noncomputable section

private abbrev F := ZMod 2
private abbrev S := PowerSeries F
private abbrev B := PowerSeries S
open PowerSeries (C coeff)

private def x : B := PowerSeries.X
private def y : B := C PowerSeries.X
private def grid (f : ℕ → ℕ → F) : B := PowerSeries.mk fun i => PowerSeries.mk (f i)

private theorem grid_ext {a b : B} (h : ∀ i j, coeff j (coeff i a) = coeff j (coeff i b)) :
    a = b := PowerSeries.ext fun i => PowerSeries.ext (h i)

@[simp] private theorem coeff_grid (f : ℕ → ℕ → F) (i j : ℕ) :
    coeff j (coeff i (grid f)) = f i j := by simp [grid]

@[simp] private theorem coeff_x_zero (a : B) (j : ℕ) : coeff j (coeff 0 (x * a)) = 0 := by
  simp [x]

@[simp] private theorem coeff_x_succ (a : B) (i j : ℕ) :
    coeff j (coeff (i + 1) (x * a)) = coeff j (coeff i a) := by simp [x]

@[simp] private theorem coeff_y_zero (a : B) (i : ℕ) : coeff 0 (coeff i (y * a)) = 0 := by
  simp [y]

@[simp] private theorem coeff_y_succ (a : B) (i j : ℕ) :
    coeff (j + 1) (coeff i (y * a)) = coeff j (coeff i a) := by simp [y]

private theorem coeff_C_succ (a : S) (i j : ℕ) :
    coeff j (coeff (i + 1) (C a : B)) = 0 := by
  rw [PowerSeries.coeff_C, if_neg (by omega), map_zero]

@[simp] private theorem double_zero (a : F) : a + a = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

private def parity (i j : ℕ) : F := T i j
private def P : B := grid parity
private def v : B := grid fun i j => ∑ k ∈ range i, parity k j
private def h : B := grid fun i j => ∑ k ∈ range j, parity i k
private def d : B := grid fun i j => ∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)
private def a : B := grid fun i j => ∑ k ∈ range j, parity (i + j - k) k
private def A : S := PowerSeries.mk fun j => ∑ k ∈ range (j + 1), parity (j - k) k

private theorem parity_equation : P = 1 + v + h + a + d := by
  apply grid_ext
  intro i j
  have hr := congrArg (fun n : ℕ => (n : F)) (exact_recurrence i j)
  by_cases hn : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hn
    simpa only [P, parity, v, h, d, a, map_add, coeff_grid, sum_range_zero, Nat.min_self,
      add_zero, PowerSeries.coeff_one, if_true, and_self, Nat.cast_one] using hr
  · have he : coeff j (coeff i (1 : B)) = 0 := by
      by_cases hi : i = 0
      · subst i
        have hj : j ≠ 0 := fun hj => hn ⟨rfl, hj⟩
        simp [PowerSeries.coeff_one, hj]
      · simp [PowerSeries.coeff_one, hi]
    simp only [if_neg hn, Nat.cast_add, Nat.cast_sum] at hr
    simpa only [P, v, h, a, d, map_add, coeff_grid, he, zero_add, parity] using hr

private theorem v_eq : (1 + x) * v = x * P := by
  apply grid_ext
  intro i j
  cases i with
  | zero => simp only [add_mul, one_mul, map_add, coeff_x_zero, v, coeff_grid, sum_range_zero, add_zero]
  | succ i =>
      simp only [add_mul, one_mul, map_add, v, P, coeff_grid, coeff_x_succ, sum_range_succ]
      rw [add_comm (∑ k ∈ range i, parity k j), add_assoc, double_zero, add_zero]

private theorem h_eq : (1 + y) * h = y * P := by
  apply grid_ext
  intro i j
  cases j with
  | zero => simp only [add_mul, one_mul, map_add, coeff_y_zero, h, coeff_grid, sum_range_zero, add_zero]
  | succ j =>
      simp only [add_mul, one_mul, map_add, h, P, coeff_grid, coeff_y_succ, sum_range_succ]
      rw [add_comm (∑ k ∈ range j, parity i k), add_assoc, double_zero, add_zero]

private theorem d_eq : (1 + x * y) * d = x * y * P := by
  apply grid_ext
  intro i j
  rw [add_mul, one_mul, mul_assoc x y d, mul_assoc x y P]
  cases i with
  | zero => simp only [map_add, coeff_x_zero, d, coeff_grid, Nat.zero_min, sum_range_zero, add_zero]
  | succ i =>
    cases j with
    | zero => simp only [map_add, coeff_x_succ, coeff_y_zero, d, coeff_grid, Nat.min_zero,
        sum_range_zero, add_zero]
    | succ j =>
      simp only [map_add, d, P, coeff_grid, coeff_x_succ, coeff_y_succ, Nat.succ_min_succ]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_add_right, Nat.add_sub_cancel]
      rw [add_comm (∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)),
        add_assoc, double_zero, add_zero]

private theorem a_eq : (x + y) * a = y * P + y * C A := by
  apply grid_ext
  intro i j
  rw [add_mul]
  cases i with
  | zero =>
    cases j with
    | zero => simp only [map_add, coeff_x_zero, coeff_y_zero, add_zero]
    | succ j =>
      simp only [map_add, coeff_x_zero, zero_add, coeff_y_succ, a, P, coeff_grid,
        PowerSeries.coeff_zero_C, A, PowerSeries.coeff_mk, sum_range_succ, zero_add,
        Nat.sub_self]
      rw [← add_assoc, add_comm (parity 0 j) (∑ k ∈ range j, parity (j - k) k),
        add_assoc, double_zero, add_zero]
  | succ i =>
    cases j with
    | zero => simp only [map_add, coeff_x_succ, coeff_y_zero, a, coeff_grid, sum_range_zero, add_zero]
    | succ j =>
      simp only [map_add, coeff_x_succ, coeff_y_succ, a, P, coeff_grid,
        coeff_C_succ, add_zero, sum_range_succ]
      rw [show i + (j + 1) = (i + 1) + j by omega]
      rw [show i + 1 + j - j = i + 1 by omega]
      rw [add_comm (∑ k ∈ range j, parity (i + 1 + j - k) k), add_assoc, double_zero, add_zero]

private def D : B := (1 + x) * (1 + y) * (1 + x * y)
private def U : S := PowerSeries.X * (1 + A)
private def K : B := y * x^3 + (y + y^2 + y^3) * x^2 + (1 + y + y^2) * x + y^2
private def H : B := (1 + y) * (1 + x * y) * x + (1 + x) * (1 + x * y) * y +
  (1 + x) * (1 + y) * (x * y)

private theorem kernel_equation : K * P = D * (x + C U) := by
  have h2 : (2 : B) = 0 := by
    apply grid_ext
    intro i j
    have ht : (2 : B) = 1 + 1 := one_add_one_eq_two.symm
    calc
      _ = coeff j (coeff i ((1 : B) + 1)) := congrArg (fun t : B => coeff j (coeff i t)) ht
      _ = _ := by simp only [map_add, double_zero, map_zero]
  have hc : C U = y * (1 + C A) := by simp [U, y]
  rw [hc]
  have hv : D * v = ((1 + y) * (1 + x * y) * x) * P := by
    unfold D
    calc
      _ = ((1 + y) * (1 + x * y)) * ((1 + x) * v) := by ring
      _ = _ := by rw [v_eq]; ring
  have hh : D * h = ((1 + x) * (1 + x * y) * y) * P := by
    unfold D
    calc
      _ = ((1 + x) * (1 + x * y)) * ((1 + y) * h) := by ring
      _ = _ := by rw [h_eq]; ring
  have hd : D * d = ((1 + x) * (1 + y) * (x * y)) * P := by
    unfold D
    calc
      _ = ((1 + x) * (1 + y)) * ((1 + x * y) * d) := by ring
      _ = _ := by rw [d_eq]; ring
  have ht := congrArg (fun t : B => D * ((x + y) * t)) parity_equation
  simp only [mul_add, mul_one] at ht
  simp only [show ∀ t : B, D * ((x + y) * t) = (x + y) * (D * t) by intro t; ring] at ht
  have ha : (x + y) * (D * a) = D * (y * P + y * C A) := by
    rw [show (x+y) * (D*a) = D * ((x+y)*a) by ring, a_eq]
  rw [hv, hh, hd, ha] at ht
  have hp : (x + y) * (D + H) + D * y = K := by
    unfold D H K
    linear_combination (y + y^2 + 2*x*y + 3*x*y^2 + 2*x*y^3 + x^2 + 2*x^2*y +
      3*x^2*y^2 + 2*x^2*y^3 + x^3*y + 2*x^3*y^2) * h2
  rw [← hp]
  have hz : (((x + y) * H + D * y) * P) * 2 = 0 := by rw [h2, mul_zero]
  unfold H at hz ⊢
  linear_combination ht + hz

end

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset

private theorem column_bound (j : ℕ) : ∀ i, 2*j+1 < i → parity i j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have htail (i : ℕ) (hi : 2*j+1 ≤ i) : parity i j = ∑ k ∈ range i, parity k j := by
      have hi0 : ¬ (i = 0 ∧ j = 0) := by omega
      have hr := congrArg (fun n : ℕ => (n : F)) (exact_recurrence i j)
      simp only [if_neg hi0, Nat.cast_add, Nat.cast_sum] at hr
      change parity i j = (∑ k ∈ range i, parity k j) + (∑ k ∈ range j, parity i k) +
        (∑ k ∈ range j, parity (i + j - k) k) +
        (∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)) at hr
      rw [hr]
      have hrow : (∑ k ∈ range j, parity i k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := mem_range.mp hk
        exact ih k hk' i (by omega)
      have hanti : (∑ k ∈ range j, parity (i + j - k) k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := mem_range.mp hk
        exact ih k hk' (i + j - k) (by omega)
      have hdiag : (∑ k ∈ range (min i j), parity (i - k - 1) (j - k - 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := mem_range.mp hk
        exact ih (j - k - 1) (by omega) (i - k - 1) (by omega)
      rw [hrow, hanti, hdiag, add_zero, add_zero, add_zero]
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
        rw [htail (i+1) (by omega), sum_range_succ, ← htail i (by omega), double_zero]

private theorem columns_finite (j : ℕ) : Set.Finite {i : ℕ | Odd (T i j)} := by
  apply (Set.finite_Iio (2*j+2)).subset
  intro i hi
  simp only [Set.mem_Iio]
  by_contra! h
  have hz : ((T i j : ℕ) : ZMod 2) = 0 := column_bound j i (by omega)
  have hd := (ZMod.natCast_eq_zero_iff (T i j) 2).mp hz
  exact (Nat.not_even_iff_odd.mpr hi) (even_iff_two_dvd.mpr hd)

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset
open PowerSeries (C coeff)
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

noncomputable section

private def t : S := PowerSeries.X
private theorem p00 : parity 0 0 = 1 := by
  norm_num [parity, T, Tf]

private theorem U_zero : U.constantCoeff = 0 := by simp [U]

private theorem U_root : t * U^3 + (t + t^2 + t^3) * U^2 + (1 + t + t^2) * U + t^2 = 0 := by
  letI : UniformSpace F := ⊥
  have ha : PowerSeries.HasEval U :=
    (PowerSeries.HasSubst.of_constantCoeff_zero' U_zero).hasEval
  let ev := PowerSeries.aeval (R := S) ha
  have hx : ev x = U := by
    change PowerSeries.aeval ha PowerSeries.X = U
    rw [← Polynomial.coe_X, PowerSeries.aeval_coe, Polynomial.aeval_X]
  have hC (q : S) : ev (C q) = q := by
    change PowerSeries.aeval (R := S) ha (C q) = q
    rw [← Polynomial.coe_C, PowerSeries.aeval_coe, Polynomial.aeval_C]
    rfl
  have hy : ev y = t := hC t
  have hU : ev (C U) = U := hC U
  have hplus : U + U = 0 := by
    apply PowerSeries.ext
    intro n
    simp only [map_add, map_zero, double_zero]
  have hconst_e : (ev P).constantCoeff = 1 := by
    have hs := (PowerSeries.hasSum_aeval ha P).map (PowerSeries.constantCoeff (R := F)).toAddMonoidHom
      (PowerSeries.WithPiTopology.continuous_constantCoeff F)
    change HasSum (fun n => PowerSeries.constantCoeff (coeff n P • U^n)) (ev P).constantCoeff at hs
    have hn (n : ℕ) (hn : n ≠ 0) : PowerSeries.constantCoeff (coeff n P • U^n) = 0 := by
      rw [smul_eq_mul, map_mul, map_pow, U_zero, zero_pow hn, mul_zero]
    have hzero : PowerSeries.constantCoeff (coeff 0 P • U^0) = 1 := by
      simp only [pow_zero, smul_eq_mul, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        P, coeff_grid, p00]
    exact (hs.unique (hasSum_single 0 hn)).trans hzero
  have hnon : ev P ≠ 0 := by
    intro hP
    simpa [hP] using hconst_e
  have he := congrArg ev kernel_equation
  simp only [map_mul, map_add, hx, hU, hplus, mul_zero] at he
  have hK : ev K = 0 := (mul_eq_zero.mp he).resolve_right hnon
  simpa only [K, map_mul, map_pow, map_add, map_one, hy, hx] using hK

end

end VisibleParity

namespace VisibleParity

open Polynomial

noncomputable section

private abbrev R := Polynomial F
private abbrev QF := RatFunc F
private def Y : R := Polynomial.X
private def cubic : Polynomial R := monomial 3 Y + monomial 2 (Y+Y^2+Y^3) +
  monomial 1 (1+Y+Y^2) + monomial 0 (Y^2)

private theorem cubic_coeff_three : cubic.coeff 3 = Y := by
  simp only [cubic, Polynomial.coeff_add, Polynomial.coeff_monomial]
  norm_num

private theorem cubic_degree : cubic.natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold cubic
    compute_degree
  · rw [cubic_coeff_three]
    exact Polynomial.X_ne_zero

private theorem cubic_const : cubic.coeff 0 = Y^2 := by
  simp only [cubic, Polynomial.coeff_add, Polynomial.coeff_monomial]
  norm_num

private theorem polynomial_unit_eq_one {r : R} (hr : IsUnit r) : r = 1 := by
  obtain ⟨b, hb, rfl⟩ := Polynomial.isUnit_iff.mp hr
  have h0 := hb.ne_zero
  have h1 : b = 1 := by
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) b with h | h
    · contradiction
    · exact h
  simp [h1]

private theorem Y_dvd_power_eq {r : R} {n : ℕ} (hr : r ∣ Y^n) : ∃ k ≤ n, r = Y^k := by
  obtain ⟨k, hk, u, hu⟩ := (dvd_prime_pow (show Prime Y from Polynomial.prime_X) _).mp hr
  have hu' : (u : R) = 1 := polynomial_unit_eq_one u.isUnit
  rw [hu', mul_one] at hu
  exact ⟨k, hk, hu⟩

private def cleared (n d : ℕ) : R :=
  Y*(Y^n)^3 + (Y+Y^2+Y^3)*(Y^n)^2*Y^d + (1+Y+Y^2)*Y^n*(Y^d)^2 + Y^2*(Y^d)^3

private theorem cleared_nonzero {n d : ℕ} (hn : n ≤ 2) (hd : d ≤ 1) : cleared n d ≠ 0 := by
  intro hz
  interval_cases n <;> interval_cases d
  · have h := congrArg (Polynomial.coeff · 0) hz
    simp [cleared, Y, add_mul, mul_add] at h
  · have h := congrArg (Polynomial.coeff · 1) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
  · have h := congrArg (Polynomial.coeff · 1) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
  · have h := congrArg (Polynomial.coeff · 3) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
    have e₁ : (X : R)*X*X^2 = X^4 := by ring
    have e₂ : (X : R)^2*X*X^2 = X^5 := by ring
    simp [e₁, e₂] at h
  · have h := congrArg (Polynomial.coeff · 3) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
  · have h := congrArg (Polynomial.coeff · 4) hz
    simp [cleared, Y, add_mul, mul_add, ← pow_add, ← pow_mul] at h
    have e : (X : R)*X^2*X^2 = X^5 := by ring
    simp [e] at h

private theorem cubic_no_rat_root (r : QF) : Polynomial.aeval r cubic ≠ 0 := by
  intro hr
  have hn : IsFractionRing.num R r ∣ Y^2 := cubic_const ▸ num_dvd_of_is_root hr
  have hd : (IsFractionRing.den R r : R) ∣ Y := by
    simpa only [Polynomial.leadingCoeff, cubic_degree, cubic_coeff_three] using
      den_dvd_of_is_root hr
  obtain ⟨n, hnle, hn⟩ := Y_dvd_power_eq hn
  obtain ⟨d, hdle, hd⟩ := Y_dvd_power_eq (by simpa only [pow_one] using hd : _ ∣ Y^1)
  let f := algebraMap R QF
  have hy : f Y ≠ 0 := by
    simpa [f, Y] using (IsFractionRing.injective R QF).ne (Polynomial.X_ne_zero (R := F))
  have hr' : r = f Y^n / f Y^d := by
    rw [← IsFractionRing.mk'_num_den R r, IsFractionRing.mk'_eq_div]
    simp only [hn, hd, f, map_pow]
  have hclear : f (cleared n d) = 0 := by
    simp only [cubic, map_add, map_mul, map_pow, map_one, aeval_monomial, pow_zero, one_pow,
      pow_one, mul_one] at hr
    rw [hr'] at hr
    simp only [cleared, map_add, map_mul, map_pow, map_one]
    have hh := congrArg (· * (f Y ^ d)^3) hr
    field_simp [f, hy] at hh ⊢
    linear_combination hh
  exact cleared_nonzero hnle hdle ((IsFractionRing.injective R QF) (hclear.trans (map_zero f).symm))

end

end VisibleParity

namespace VisibleParity

open PowerSeries (C coeff)

noncomputable section

private abbrev RB := PowerSeries R
private def rz : RB := PowerSeries.X
private def ry : RB := C Y
private def J : RB := 1 + (1+ry+ry^2)*rz + ry^2*(ry+ry^2+ry^3)*rz^2 + ry^5*rz^3
private def E : RB := (1+ry^2*rz)*(1+ry)*(1+ry^3*rz)
private def G : RB := PowerSeries.invOfUnit J 1 * E

private theorem J_zero : J.constantCoeff = (1 : R) := by
  simp [J, rz, ry]

private theorem JG : J * G = E := by
  unfold G
  rw [← mul_assoc, PowerSeries.mul_invOfUnit J 1 J_zero, one_mul]

private def pmap : R →+* S := Polynomial.coeToPowerSeries.ringHom
private def bmap : RB →+* B := PowerSeries.map pmap
private def eval0 : R →+* F := Polynomial.evalRingHom 0

private theorem G_nonzero (i : ℕ) : coeff i G ≠ 0 := by
  let f : RB →+* PowerSeries F := PowerSeries.map eval0
  have hJ : f J = 1 + PowerSeries.X := by simp [f, J, rz, ry, eval0, Y]
  have hE : f E = 1 := by simp [f, E, rz, ry, eval0, Y]
  have hm : (1 + PowerSeries.X) * f G = 1 := by
    simpa only [map_mul, hJ, hE] using congrArg f JG
  have hG (j : ℕ) : coeff j (f G) = 1 := by
    induction j with
    | zero =>
      have h := congrArg (coeff 0) hm
      simpa only [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
        PowerSeries.coeff_zero_one] using h
    | succ j ih =>
      have h := congrArg (coeff (j + 1)) hm
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, ih,
        PowerSeries.coeff_one, if_neg (by omega : j + 1 ≠ 0)] at h
      exact (eq_neg_of_add_eq_zero_left h).trans (by decide)
  intro hz
  have h := hG i
  change coeff i (PowerSeries.map eval0 G) = 1 at h
  rw [PowerSeries.coeff_map, hz, map_zero] at h
  exact zero_ne_one h

private theorem rescale_const (q c : S) : PowerSeries.rescale q (C c) = C c := by
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0 <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C, h]

private theorem scaled_K : PowerSeries.rescale (t^2) K = C (t^2) * bmap J := by
  simp [K, J, x, y, rz, ry, bmap, pmap, t, Y, rescale_const]
  ring

private theorem scaled_D : PowerSeries.rescale (t^2) D = bmap E := by
  simp [D, E, x, y, rz, ry, bmap, pmap, t, Y, rescale_const]
  ring_nf
  simp

private theorem scaled_P : C (t^2) * PowerSeries.rescale (t^2) P = bmap G * (C (t^2)*x + C U) := by
  have he := congrArg (PowerSeries.rescale (t^2)) kernel_equation
  simp only [map_mul, map_add, scaled_K, scaled_D, rescale_const] at he
  have hx : PowerSeries.rescale (t^2) x = C (t^2) * x := PowerSeries.rescale_X _
  rw [hx] at he
  have hg : bmap J * bmap G = bmap E := by simpa only [map_mul] using congrArg bmap JG
  have hJ0 : coeff 0 (bmap J) = 1 := by
    change coeff 0 (PowerSeries.map pmap J) = 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, J_zero, map_one]
  have hn : bmap J ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hJ0
    exact zero_ne_one hJ0
  apply mul_left_cancel₀ hn
  linear_combination he - (C (t^2)*x + C U)*hg

private theorem row_formula (i : ℕ) :
    ∃ p q : R, q ≠ 0 ∧ (t^2)^(i+1) * coeff i P = pmap p + pmap q * U := by
  let prev : R := if i = 0 then 0 else coeff (i-1) G
  refine ⟨Y^2 * prev, coeff i G, G_nonzero i, ?_⟩
  have h := congrArg (coeff i) scaled_P
  have hx : coeff i (bmap G * x) = pmap prev := by
    cases i with
    | zero => simp [prev, x]
    | succ i => simp [prev, x, bmap, PowerSeries.coeff_map]
  have hY : pmap Y = t := by simp [pmap, Y, t]
  rw [mul_add, show bmap G * (C (t^2) * x) = (bmap G*x) * C (t^2) by ring] at h
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale,
    hx] at h
  have hq : coeff i (bmap G) = pmap (coeff i G) := PowerSeries.coeff_map _ _ _
  rw [hq] at h
  simp only [map_mul, map_pow, hY, pow_succ]
  linear_combination h

end

end VisibleParity

namespace VisibleParity

open OMA.S_oeis_a279212 Finset
open PowerSeries (coeff)
open scoped LaurentSeries

noncomputable section

private abbrev L := LaurentSeries F
private def intoL : S →+* L := algebraMap S L
private def polyQ : R →+* QF := algebraMap R QF

private theorem polyS_injective : Function.Injective pmap := by
  intro a b hab
  apply Polynomial.ext
  intro j
  have h := congrArg (coeff j) hab
  simpa only [pmap, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] using h

private theorem intoL_injective : Function.Injective intoL := HahnSeries.ofPowerSeries_injective

private def ratL : QF →+* L :=
  IsFractionRing.lift (g := intoL.comp pmap) (intoL_injective.comp polyS_injective)

set_option maxHeartbeats 500000 in
private theorem polyL (p : R) : ratL (polyQ p) = intoL (pmap p) :=
  IsFractionRing.lift_algebraMap (A := R) (K := QF) (g := intoL.comp pmap)
    (intoL_injective.comp polyS_injective) p

private theorem U_no_denominator {p q : R} (hq : q ≠ 0) : pmap p ≠ pmap q * U := by
  intro he
  let r := polyQ p / polyQ q
  have hqL : ratL (polyQ q) ≠ 0 := by
    rw [polyL]
    simpa only [map_zero] using intoL_injective.ne (polyS_injective.ne hq)
  have hR : ratL r = intoL U := by
    dsimp [r]
    rw [map_div₀, div_eq_iff hqL, polyL, polyL]
    rw [he, map_mul, mul_comm]
  have hY : pmap Y = t := by simp [pmap, Y, t]
  have hr : ratL (Polynomial.aeval r cubic) = 0 := by
    simp only [cubic, map_add, Polynomial.aeval_monomial, map_mul, map_pow,
      pow_one, pow_zero, mul_one]
    rw [show algebraMap R QF = polyQ from rfl]
    simp only [polyL, map_add, map_mul, map_pow, map_one, hY, hR]
    have he' := congrArg intoL U_root
    simp only [map_add, map_mul, map_pow, map_one, map_zero] at he'
    linear_combination he'
  exact cubic_no_rat_root r (ratL.injective (hr.trans (map_zero ratL).symm))

private theorem row_finite_to_polynomial (i : ℕ) (hf : Set.Finite {j : ℕ | Odd (T i j)}) :
    ∃ p : R, coeff i P = pmap p := by
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨∑ j ∈ range (N + 1), Polynomial.monomial j (parity i j), ?_⟩
  apply PowerSeries.ext
  intro j
  simp only [P, coeff_grid, pmap, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · have hn : ¬ Odd (T i j) := by
      intro h
      exact hj (mem_range.mpr (by have hh := hN h; omega))
    exact (ZMod.natCast_eq_zero_iff (T i j) 2).mpr (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn))

private theorem rows_infinite (i : ℕ) : Set.Infinite {j : ℕ | Odd (T i j)} := by
  intro hf
  obtain ⟨p, hp⟩ := row_finite_to_polynomial i hf
  obtain ⟨b, q, hq, he⟩ := row_formula i
  rw [hp] at he
  have hY : pmap Y = t := by simp [pmap, Y, t]
  apply U_no_denominator (p := (Y^2)^(i+1)*p-b) hq
  simp only [map_sub, map_mul, map_pow, hY]
  linear_combination he

end

end VisibleParity

namespace OMA.R_oeis_a279212_R1

open OMA.S_oeis_a279212

/-- Every diagonal on or above the main diagonal contains infinitely many odd entries. -/
def H1 : Prop := ∀ d : ℕ, Set.Infinite {k : ℕ | Odd (T k (k + d))}

/-- Every strictly lower diagonal contains infinitely many odd entries. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → Set.Infinite {k : ℕ | Odd (T (k + d) k)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279212.main := by
  intro upper lower
  refine ⟨VisibleParity.columns_finite, VisibleParity.rows_infinite, fun d => ⟨upper d, ?_⟩⟩
  cases d with
  | zero => simpa using upper 0
  | succ d => exact lower (d + 1) (Nat.succ_pos d)

end OMA.R_oeis_a279212_R1
