import OMAStatements.S_mo_412802
open OMA.S_mo_412802 Function
private abbrev raw (c n : ℕ) := (affine c)^[n] (1,1)

private lemma follows (c : ℕ) (h :
    (∀ n, (orbit c n).1.Coprime (orbit c n).2) ∨
    (∀ n, (raw c n).1.Coprime (raw c n).2)) : ∀ n, orbit c n = raw c n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : (raw c n).1.Coprime (raw c n).2 := h.elim (fun w => ih ▸ w n) (· n)
    simp [orbit, ih, raw, iterate_succ_apply', affine, hc.gcd_eq_one]

private lemma castRaw (c p n : ℕ) :
    (((raw c n).1 : ZMod p), ((raw c n).2 : ZMod p)) =
      (affine (c : ZMod p))^[n] (1,1) := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    rw [iterate_succ_apply', ← ih]
    simp [raw, iterate_succ_apply', affine]

private lemma hitPrime (c p n : ℕ) (h : (affine (c : ZMod p))^[n] (1,1) = (0,0)) :
    p ∣ obstruction c := by
  let D (z : ZMod p × ZMod p) :=
    ((z.2+c)^2-(z.1+c)*(z.2+c)-(z.1+c)^2)^2
  have inv (k : ℕ) : D ((affine (c : ZMod p))^[k] (1,1)) = D (1,1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ← ih]
      generalize (affine (c : ZMod p))^[k] (1,1) = z
      dsimp [D,affine]
      ring
  have e := inv n
  rw [h] at e
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  dsimp [D] at e
  simp only [obstruction, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linear_combination -e

private lemma bounded (c p : ℕ) (hp : p.Prime) (h : avoidsZero c p) (n : ℕ) :
    (affine (c : ZMod p))^[n] (1,1) ≠ (0,0) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f := affine (c : ZMod p)
  let z : ZMod p × ZMod p := (1,1)
  have inj : Injective f := by
    rintro ⟨a,b⟩ ⟨d,e⟩ h
    change (b,a+b+c)=(e,d+e+c) at h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl,he⟩ := h
    exact ⟨add_right_cancel (add_right_cancel he),rfl⟩
  have pp : z ∈ periodicPts f := by rw [injective_iff_periodicPts_eq_univ.mp inj]; trivial
  have hb : minimalPeriod f z ≤ p^2 := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using (minimalPeriod_le_card (f:=f) (x:=z))
  have hn := h (n % minimalPeriod f z)
    ((Nat.mod_lt n (minimalPeriod_pos_of_mem_periodicPts pp)).trans_le hb)
  exact iterate_mod_minimalPeriod_eq (f:=f) (x:=z) (n:=n) ▸ hn

private lemma criterion (c : ℕ) : (∀ n, (orbit c n).1.Coprime (orbit c n).2) ↔
    ∀ p, p.Prime → p ∣ obstruction c → avoidsZero c p := by
  constructor
  · intro hall p hp _ j _ h
    have hj := hall j
    rw [follows c (.inl hall) j] at hj
    rw [← castRaw, Prod.mk.injEq] at h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(ZMod.natCast_eq_zero_iff _ _).mp h.1,
      (ZMod.natCast_eq_zero_iff _ _).mp h.2⟩) hj
  · intro test
    have hall (n : ℕ) : (raw c n).1.Coprime (raw c n).2 := by
      by_contra h
      obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hit : (affine (c : ZMod p))^[n] (1,1)=(0,0) := by
        rw [← castRaw, Prod.mk.injEq]
        exact ⟨(ZMod.natCast_eq_zero_iff _ _).mpr ha,(ZMod.natCast_eq_zero_iff _ _).mpr hb⟩
      exact bounded c p hp (test _ hp (hitPrime _ _ _ hit)) n hit
    intro n
    simpa [follows c (.inr hall) n] using hall n

/-- Check one period by traversing the modular orbit once. -/
private def safeRun {p : ℕ} [NeZero p] (c : ZMod p) (z : ZMod p × ZMod p) : ℕ → Bool
  | 0 => true
  | k+1 => decide (z ≠ (0,0)) && safeRun c (affine c z) k

private lemma safeSound {p : ℕ} [NeZero p] (c : ZMod p) (z : ZMod p × ZMod p)
    {k : ℕ} (h : safeRun c z k=true) : ∀ j < k, (affine c)^[j] z ≠ (0,0) := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    simp only [safeRun, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j => exact ih _ h.2 j (by omega)

private lemma nineSafe (p k : ℕ) [NeZero p] (hk : 0<k)
    (ret : IsPeriodicPt (affine (9 : ZMod p)) k (1,1))
    (safe : safeRun (9 : ZMod p) (1,1) k = true) : avoidsZero 9 p := by
  intro j _
  change (affine (9 : ZMod p))^[j] (1,1) ≠ (0,0)
  rw [← ret.iterate_mod_apply j]
  exact safeSound _ _ safe _ (Nat.mod_lt _ hk)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private lemma nine : ∀ n, (orbit 9 n).1.Coprime (orbit 9 n).2 := by
  apply (criterion 9).2
  intro p hp hd
  change p ∣ 19*181 at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 19)).mp h
    rcases e with e|rfl
    · exact (hp.ne_one e).elim
    · exact nineSafe 19 18 (by decide) (by decide) (by decide)
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 181)).mp h
    rcases e with e|rfl
    · exact (hp.ne_one e).elim
    · exact nineSafe 181 90 (by decide) (by decide) (by decide)

private lemma closedPair (c n : ℕ) :
    (raw c n).1+c=(c+1)*Nat.fib (n+1) ∧ (raw c n).2+c=(c+1)*Nat.fib (n+2) := by
  induction n with
  | zero => simp [raw, Nat.fib, Nat.add_comm]
  | succ n ih =>
    simp only [raw, iterate_succ_apply' (affine c) n, affine] at *
    refine ⟨ih.2,?_⟩
    rw [Nat.fib_add_two (n:=n+1), Nat.mul_add, ← ih.1, ← ih.2]
    omega

private lemma four (n : ℕ) : orbit 4 (n+15) =
    (45*(orbit 4 (n+9)).1,45*(orbit 4 (n+9)).2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have expand (k : ℕ) : orbit 4 (k+1) =
        ((orbit 4 k).2,(orbit 4 k).1+(orbit 4 k).2+
        4*Nat.gcd (orbit 4 k).1 (orbit 4 k).2) := rfl
    rw [show n+1+15=(n+15)+1 by omega, show n+1+9=(n+9)+1 by omega,
      expand (n+15), expand (n+9), ih]
    simp only [Nat.gcd_mul_left, Prod.mk.injEq, true_and]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_412802.main := by
  refine ⟨criterion,fun n => ⟨?_,nine n⟩,fun n => congrArg Prod.fst (four n)⟩
  rw [follows 9 (.inl nine) n]
  exact (closedPair 9 n).1
