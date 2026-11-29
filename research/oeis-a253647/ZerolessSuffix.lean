import OMAStatements.S_oeis_a253647

/-! Four repetitions of any two-digit decimal block force a zero in one of
the first six positive powers, even in the presence of an arbitrary prefix. -/
namespace A253647Research
open OMA.S_oeis_a253647

private theorem zero_at (n j : ℕ) (size : 10 ^ j ≤ n)
    (digit : n / 10 ^ j % 10 = 0) : 0 ∈ Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    have hn : n ≠ 0 := by simp only [pow_zero] at size; omega
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    exact List.mem_cons.mpr (Or.inl (by simpa using digit.symm))
  | succ j ih =>
    have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) size)
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    apply List.mem_cons_of_mem
    apply ih
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
      simpa [pow_succ] using size
    · simpa [Nat.div_div_eq_div_mul, Nat.mul_comm 10, ← pow_succ] using digit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem witnesses : ∀ d : Fin 100, 10 ≤ d.val →
    ∃ k : Fin 7, 0 < k.val ∧ ∃ j : Fin 8,
      (d.val * 1010101) ^ k.val / 10 ^ j.val % 10 = 0 := by decide

theorem four_repeated_pairs (n d : ℕ) (lo : 10 ≤ d) (hi : d < 100)
    (tail : n % 10 ^ 8 = d * 1010101) : ¬ IsTerm n := by
  obtain ⟨k, hk, j, hz⟩ := witnesses ⟨d, hi⟩ lo
  have small : d * 1010101 < 10 ^ 8 := by omega
  have eqv : n ≡ d * 1010101 [MOD 10 ^ 8] := by
    change n % 10 ^ 8 = _ % _
    rwa [Nat.mod_eq_of_lt small]
  have divs : 10 ^ j.val * 10 ∣ 10 ^ 8 := by
    rw [← pow_succ]
    apply Nat.pow_dvd_pow
    exact j.isLt
  have eqdigit := ((eqv.pow k.val).of_dvd divs)
  change n ^ k.val % (10 ^ j.val * 10) = _ at eqdigit
  apply_fun (fun a : ℕ => a / 10 ^ j.val) at eqdigit
  simp only [Nat.mod_mul_right_div_self] at eqdigit
  have scale : 10 ^ j.val ≤ 10 ^ 7 :=
    Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)
  have large := Nat.mod_le n (10 ^ 8)
  rw [tail] at large
  have size : 10 ^ j.val ≤ n ^ k.val :=
    scale.trans ((show 10 ^ 7 ≤ n by omega).trans (Nat.le_pow hk))
  intro term
  exact (term k.val (by have := k.isLt; omega)).2
    (zero_at _ _ size (eqdigit.trans hz))

#print axioms four_repeated_pairs
end A253647Research
