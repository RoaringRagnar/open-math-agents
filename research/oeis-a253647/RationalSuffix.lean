import OMAStatements.S_oeis_a253647

/-! Decimal tails close to a fixed rational with reduced denominator dividing 99. -/
namespace A253647Period
open OMA.S_oeis_a253647

private def hasZero : ℕ → ℕ → Bool
  | 0, _ => false
  | l+1, x => x % 10 == 0 || hasZero l (x / 10)

private def Detects (d l i : ℕ) : Prop :=
  ∀ r : Fin d, Nat.Coprime d r.val → hasZero l ((i*r.val) % 10^l) = true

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

private theorem locate (l x : ℕ) (hit : hasZero l x = true) :
    ∃ j < l, x / 10^j % 10 = 0 := by
  induction l generalizing x with
  | zero => simp [hasZero] at hit
  | succ l ih =>
    simp only [hasZero, Bool.or_eq_true, beq_iff_eq] at hit
    rcases hit with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨j, hj, hd⟩ := ih _ h
      exact ⟨j+1, by omega, by simpa [Nat.div_div_eq_div_mul, Nat.mul_comm 10, ← pow_succ] using hd⟩

private theorem transfer_digit {a b j l : ℕ} (h : a ≡ b [MOD 10^l]) (hj : j < l) :
    a / 10^j % 10 = b / 10^j % 10 := by
  have e := h.of_dvd (Nat.pow_dvd_pow 10 (show j+1 ≤ l from hj))
  change a % 10^(j+1) = b % 10^(j+1) at e
  apply_fun (fun z : ℕ => z / 10^j) at e
  simpa only [pow_succ, Nat.mod_mul_right_div_self] using e

private theorem rational_digit {S D A t L I : ℕ} (hD : 0 < D)
    (small : A < 10^t) (cop : Nat.Coprime D A)
    (h : D*S ≡ A [MOD 10^t * 10^L]) (size : 10^(t+L) ≤ S)
    (inverse : I*D+1 ≡ 0 [MOD 10^L]) (detects : Detects D L I) :
    0 ∈ Nat.digits 10 S := by
  let cut := 10^t
  let M := 10^L
  let x := S / cut
  let u := S % cut
  let r := D*u / cut
  have hc : 0 < cut := by dsimp [cut]; positivity
  have smallCut : A < cut := small
  have hu : u < cut := Nat.mod_lt _ hc
  have split : D*S = D*u + cut*(D*x) := by
    conv_lhs => rw [← Nat.mod_add_div S cut]
    dsimp [u,x]
    ring
  have reduced := h.of_dvd (dvd_mul_right cut M)
  have rem : D*u % cut = A := by
    change D*S % cut = A % cut at reduced
    simpa [split, Nat.mod_eq_of_lt smallCut] using reduced
  have eqn : D*u = A+cut*r := by
    rw [← rem]; exact (Nat.mod_add_div _ cut).symm
  have bounded : r < D := (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mul_lt_mul_of_pos_left hu hD)
  have unit : Nat.Coprime D r := by
    let g := Nat.gcd D r
    have hgD : g ∣ D := Nat.gcd_dvd_left _ _
    have hgr : g ∣ r := Nat.gcd_dvd_right _ _
    have hgA : g ∣ A := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hgr cut)).mpr
      (eqn ▸ dvd_mul_of_dvd_left hgD u)
    exact Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd hgD hgA)
  have high : D*x+r ≡ 0 [MOD M] := by
    have divh := congrArg (fun z : ℕ => z/cut) (show D*S % (cut*M) = A % (cut*M) from h)
    have ds : D*S / cut = D*x+r := by
      rw [split, Nat.add_mul_div_left _ _ hc]; exact Nat.add_comm _ _
    change (D*x+r) % M = 0 % M
    simpa only [Nat.mod_mul_right_div_self, ds, Nat.div_eq_of_lt smallCut] using divh
  have e : x ≡ I*r [MOD M] := by
    have e1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 high
    have e2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 inverse
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    change (↑(D*x+r) : ZMod M) = ↑(0 : ℕ) at e1
    change (↑(I*D+1) : ZMod M) = ↑(0 : ℕ) at e2
    push_cast at *
    linear_combination (x : ZMod M)*e2 - (I : ZMod M)*e1
  obtain ⟨j,hj,hz⟩ := locate _ _ (detects ⟨r,bounded⟩ unit)
  have ee : x ≡ I*r % M [MOD M] := by simpa only [Nat.ModEq, Nat.mod_mod] using e
  have hd := (transfer_digit ee hj).trans hz
  apply zero_at S (t+j)
  · exact (Nat.pow_le_pow_right (by decide) (by omega : t+j ≤ t+L)).trans size
  · simpa only [x,cut,Nat.div_div_eq_div_mul, ← pow_add] using hd

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem checkBlocks {D L I B W : ℕ} (cap : D ≤ B*W) (pos : 0 < W)
    (cert : ∀ a : Fin B, ∀ b : Fin W, let r := a.val*W+b.val
      r < D → Nat.Coprime D r → hasZero L ((I*r) % 10^L) = true) : Detects D L I := by
  intro ⟨r,hr⟩ cop
  have ha : r / W < B := (Nat.div_lt_iff_lt_mul pos).2 (hr.trans_le cap)
  have split : r / W * W + r % W = r := by rw [Nat.mul_comm, Nat.div_add_mod]
  simpa only [split] using cert ⟨r/W,ha⟩ ⟨r%W,Nat.mod_lt _ pos⟩
    (by simpa only [split] using hr) (by simpa only [split] using cop)
private abbrev inv81 : ℕ := 12345679
private theorem detects81 : Detects 81 9 inv81 :=
  checkBlocks (B := 2) (W := 64) (by decide) (by decide) (by decide)
private abbrev inv121 : ℕ := 2644628099173553719
private theorem detects121 : Detects 121 19 inv121 :=
  checkBlocks (B := 2) (W := 64) (by decide) (by decide) (by decide)
private abbrev inv1089 : ℕ := 9182736455463728191
private theorem detects1089 : Detects 1089 20 inv1089 :=
  checkBlocks (B := 18) (W := 64) (by decide) (by decide) (by decide)
private abbrev inv9801 : ℕ := 53545556575859606162636465666768697071727374757677787980818283848586878889909192939495969799
private theorem detects9801 : Detects 9801 92 inv9801 :=
  checkBlocks (B := 154) (W := 64) (by decide) (by decide) (by decide)
private theorem even_power {a b m e : ℕ}
    (h : a ≡ b [MOD m] ∨ a+b ≡ 0 [MOD m]) : a^(2*e) ≡ b^(2*e) [MOD m] := by
  have sq : a^2 ≡ b^2 [MOD m] := by
    rcases h with h | h
    · exact h.pow 2
    · have z := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
      apply (ZMod.natCast_eq_natCast_iff _ _ _).1
      push_cast at z ⊢
      linear_combination ((a : ZMod m)-b)*z
  simpa only [pow_mul] using sq.pow e

private theorem exclude_even {q p e L I : ℕ} (hq : 0 < q) (he : 0 < e) (hk : 2*e ≤ 6)
    (cop : q.Coprime p) (inv : I*q^(2*e)+1 ≡ 0 [MOD 10^L])
    (cert : Detects (q^(2*e)) L I) :
    ∃ w, ∀ n, 10^w ≤ n →
      (q*n ≡ p [MOD 10^w] ∨ q*n+p ≡ 0 [MOD 10^w]) → ¬ IsTerm n := by
  let k := 2*e
  let t := Nat.log 10 (p^k)+1
  refine ⟨t+L, fun n large sign term => ?_⟩
  have hc := even_power (e := e) sign
  rw [mul_pow, pow_add] at hc
  have hz := rational_digit (S:=n^k) (D:=q^k) (A:=p^k) (t:=t) (L:=L) (I:=I)
    (by positivity) (Nat.lt_pow_succ_log_self (by decide) _) ((cop.pow_left k).pow_right k)
    hc (large.trans (Nat.le_pow (by dsimp [k]; omega))) inv cert
  exact (term k hk).2 hz

/-- An arbitrarily long decimal approximation to any fixed reduced fraction
with denominator dividing 99 must eventually put a zero in a positive power
of exponent at most four. The sign permits negative limiting numerators. -/
theorem rational_suffix (q p : ℕ) (hq : q ∈ [1,3,9,11,33,99]) (cop : q.Coprime p) :
    ∃ w, ∀ n, 10^w ≤ n →
      (q*n ≡ p [MOD 10^w] ∨ q*n+p ≡ 0 [MOD 10^w]) → ¬ IsTerm n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_even (e:=1) (L:=1) (I:=9) (by decide) (by decide) (by decide) cop (by decide)
      (by unfold Detects; decide)
  · exact exclude_even (e:=2) (L:=9) (I:=inv81) (by decide) (by decide) (by decide) cop (by decide) detects81
  · exact exclude_even (e:=1) (L:=9) (I:=inv81) (by decide) (by decide) (by decide) cop (by decide) detects81
  · exact exclude_even (e:=1) (L:=19) (I:=inv121) (by decide) (by decide) (by decide) cop (by decide) detects121
  · exact exclude_even (e:=1) (L:=20) (I:=inv1089) (by decide) (by decide) (by decide) cop (by decide) detects1089
  · exact exclude_even (e:=1) (L:=92) (I:=inv9801) (by decide) (by decide) (by decide) cop (by decide) detects9801

#print axioms rational_suffix
private theorem unreduced (a : ℕ) :
    ∃ w, ∀ n, 10^w ≤ n →
      (99*n ≡ a [MOD 10^w] ∨ 99*n+a ≡ 0 [MOD 10^w]) → ¬ IsTerm n := by
  let g := Nat.gcd 99 a
  let q := 99/g
  let p := a/g
  have h99 : g ∣ 99 := Nat.gcd_dvd_left _ _
  have ha : g ∣ a := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.pos_of_dvd_of_pos h99 (by decide)
  have qd : q ∣ 99 := Nat.div_dvd_of_dvd h99
  have qlt : q < 100 := by have := Nat.le_of_dvd (by decide : 0 < 99) qd; omega
  have options : ∀ z : Fin 100, z.val ∣ 99 → z.val ∈ [1,3,9,11,33,99] := by decide
  obtain ⟨w,H⟩ := rational_suffix q p (options ⟨q,qlt⟩ qd) (Nat.coprime_div_gcd_div_gcd hg)
  refine ⟨w, fun n size sign => H n size ?_⟩
  have unit := (Nat.Coprime.coprime_dvd_right h99 (by decide : Nat.Coprime 10 99)).pow_left w
  have qeq : g*q = 99 := Nat.mul_div_cancel' h99
  have peq : g*p = a := Nat.mul_div_cancel' ha
  rcases sign with pos | neg
  · left
    apply Nat.ModEq.cancel_left_of_coprime unit.gcd_eq_one
    simpa only [← Nat.mul_assoc,qeq,peq] using pos
  · right
    apply Nat.ModEq.cancel_left_of_coprime unit.gcd_eq_one
    simpa only [Nat.mul_add,← Nat.mul_assoc,qeq,peq,Nat.mul_zero] using neg

/-- Append a two-digit block repeatedly to an arbitrary decimal prefix. -/
def pairRun (pref d : ℕ) : ℕ → ℕ
  | 0 => pref
  | j+1 => 100 * pairRun pref d j + d

private theorem pair_identity (pref d r : ℕ) :
    99 * pairRun pref d r + d = 100^r * (99*pref+d) := by
  induction r with
  | zero => simp [pairRun]
  | succ r ih =>
    simp only [pairRun, pow_succ]
    linarith [congrArg (fun x : ℕ => 100*x) ih]

private theorem pair_size (pref d : ℕ) (hd : 0 < d) (r : ℕ) :
    10^r ≤ pairRun pref d (r+1) := by
  induction r with
  | zero => simp only [pairRun,pow_zero]; omega
  | succ r ih => rw [pow_succ, pairRun]; omega

/-- For every fixed suffix and every nonzero two-digit block, a uniform number
of repetitions excludes *every* prefix. Blocks below ten are padded on the left.
The suffix integer may have leading zeros up to the specified width. -/
theorem repeated_interior (d s b : ℕ) (hd : 0 < d) :
    ∃ R, ∀ pref r, R ≤ r → ¬ IsTerm (pairRun pref d r * 10^s + b) := by
  let u := 99*b
  let v := d*10^s
  let a := max u v - min u v
  obtain ⟨w,H⟩ := unreduced a
  refine ⟨w+1, fun pref r hr => ?_⟩
  let n := pairRun pref d r * 10^s + b
  have height : 10^w ≤ n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have low := (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : w ≤ j)).trans (pair_size pref d hd j)
    have scale := Nat.le_mul_of_pos_right (pairRun pref d (j+1)) (by positivity : 0 < 10^s)
    dsimp [n]; omega
  apply H n height
  have power : 10^w ∣ 100^r := by
    have h100 : 100 = 10^2 := by decide
    rw [h100, ← pow_mul]
    apply Nat.pow_dvd_pow; omega
  have id : 99*n+v = 100^r * ((99*pref+d)*10^s) + u := by
    dsimp [n,v,u]
    linear_combination 10^s * pair_identity pref d r
  have modid : 99*n+v ≡ u [MOD 10^w] := by
    rw [id]
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left power ((99*pref+d)*10^s))
    simpa only [zero_add] using hz.add_right u
  by_cases le : v ≤ u
  · left
    have ha : a+v = u := by dsimp [a]; omega
    exact Nat.ModEq.add_right_cancel' v (ha ▸ modid)
  · right
    have ha : v = a+u := by dsimp [a]; omega
    have rel := modid
    rw [ha, ← Nat.add_assoc] at rel
    exact Nat.ModEq.add_right_cancel' u (by simpa using rel)

#print axioms repeated_interior
end A253647Period
