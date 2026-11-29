import OMAReductions.R_mo_214595_R1_H2_R1

/-! Repeated squaring modulo a small divisor gives a periodic obstruction to
simultaneous primality of Serre's four numbers. The equalities at the beginning
and end of each cycle are verified by the kernel. -/
namespace OMA.SerrePeriodicDivisors
open OMA.R_mo_214595_R1_H2_R1

structure Row where
  divisor : ℕ
  offset : ℕ
  start : ℕ
  period : ℕ
  deriving DecidableEq, Repr

/-- Each row certifies a proper divisor at every exponent in its progression. -/
def rows : List Row := [
  ⟨23, 7, 5, 10⟩,
  ⟨103, 3, 1, 8⟩,
  ⟨149, 9, 3, 36⟩,
  ⟨163, 3, 21, 54⟩,
  ⟨197, 7, 18, 21⟩,
  ⟨1087, 3, 159, 180⟩,
  ⟨1297, 3, 57, 54⟩,
  ⟨4261, 3, 41, 140⟩,
  ⟨4337, 7, 54, 135⟩,
  ⟨5717, 9, 33, 84⟩,
  ⟨6571, 3, 33, 36⟩,
  ⟨10973, 7, 129, 420⟩,
  ⟨17669, 7, 39, 45⟩,
  ⟨22153, 9, 297, 420⟩,
  ⟨36457, 9, 66, 105⟩,
  ⟨38953, 3, 369, 540⟩,
  ⟨76441, 9, 63, 84⟩,
  ⟨245593, 3, 141, 378⟩,
  ⟨781999, 7, 405, 504⟩,
  ⟨799801, 7, 47, 140⟩]

private def residue (q : ℕ) : ℕ → ℕ
  | 0 => 10 % q
  | r + 1 => let a := residue q r; a * a % q

private lemma residue_eq (q n : ℕ) : residue q n = 10 ^ 2 ^ n % q := by
  induction n with
  | zero => simp [residue]
  | succ n ih =>
    rw [residue, ih, pow_succ 2 n, pow_mul, pow_two, Nat.mul_mod_mod, Nat.mod_mul_mod]

private lemma shift (q a b : ℕ) (h : residue q a = residue q b) (j : ℕ) :
    residue q (a+j) = residue q (b+j) := by
  induction j with
  | zero => simpa using h
  | succ j ih => exact congrArg (fun v : ℕ => v * v % q) ih

private lemma progression (q a t : ℕ) (h : residue q (a+t) = residue q a) (j : ℕ) :
    residue q (a+t*j) = residue q a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, show a+(t*j+t) = (a+t)+(t*j) by omega, shift q (a+t) a h, ih]

private def valid (c : Row) : Bool := decide (
  c.start ≤ 512 ∧ 2 ≤ c.divisor ∧ c.divisor < 1000000 ∧
  c.offset ∈ ({1,3,7,9} : Finset ℕ) ∧
  residue c.divisor (c.start+c.period) = residue c.divisor c.start ∧
  (residue c.divisor c.start + c.offset) % c.divisor = 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked : rows.all valid = true := by decide

theorem cover : H1 := by
  intro r hr hitr
  change rows.any (fun c => r % c.period == c.start % c.period) = true at hitr
  obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp hitr
  have v := List.all_eq_true.mp checked c hc
  simp only [valid, decide_eq_true_eq] at v
  obtain ⟨hs, hq, hb, hk, hperiod, hzero⟩ := v
  have he : c.start ≡ r [MOD c.period] := (beq_iff_eq.mp hm).symm
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : c.start ≤ r)).mp he
  have hres : residue c.divisor r = residue c.divisor c.start := by
    rw [hj, progression _ _ _ hperiod]
  have hd : c.divisor ∣ 10 ^ 2 ^ r + c.offset := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, ← residue_eq, hres, hzero]
  have hsize : 1000000 ≤ 10 ^ 2 ^ r := by
    calc 1000000 ≤ 10 ^ 2 ^ (3:ℕ) := by decide
         _ ≤ 10 ^ 2 ^ r := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨_, hk, Nat.not_prime_of_dvd_of_lt hd hq (by omega)⟩

end OMA.SerrePeriodicDivisors

theorem OMA.solution : OMA.R_mo_214595_R1_H2_R1.H1 :=
  OMA.SerrePeriodicDivisors.cover
