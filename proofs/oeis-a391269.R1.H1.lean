import OMAReductions.R_oeis_a391269_R1

/-! At each step d·g(x)=2x+1 for a positive integer d. Around a cycle
of length k their product D exceeds 2^k, hence is at least 2^k+1.
If every entry were too large, a telescoping estimate would contradict
this unit gap. All comparisons below are in the natural numbers. -/
open OMA.S_oeis_a391269 OMA.R_oeis_a391269_R1

private theorem factor_step (x : ℕ) (hx : 0 < x) :
    0 < g x ∧ ∃ d : ℕ, 0 < d ∧ d * g x = 2*x+1 := by
  have hs : (2*x+1).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hmem : g x ∈ (2*x+1).primeFactors := by
    obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup _ hs (id : ℕ → ℕ)
    change (2*x+1).primeFactors.sup id ∈ _
    rw [he]
    exact hp
  have hp := Nat.prime_of_mem_primeFactors hmem
  obtain ⟨d,hd⟩ := Nat.dvd_of_mem_primeFactors hmem
  refine ⟨hp.pos,d,?_,by simpa [Nat.mul_comm] using hd.symm⟩
  by_contra! hz
  simp [show d=0 by omega] at hd

private theorem pos_iter (n : ℕ) (hn : 0<n) (i : ℕ) : 0<g^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih => simpa only [Function.iterate_succ_apply'] using (factor_step _ ih).1

theorem OMA.solution : OMA.R_oeis_a391269_R1.H1 := by
  intro n k hn hk hclosed
  by_contra! hlarge
  let B := k*(2^k+1)+1
  have hkB : k ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (k*2^k)]
  have aux (i : ℕ) (hi : i ≤ k) : ∃ D : ℕ, 0 < D ∧
      2^i*n ≤ D*g^[i] n ∧ (0 < i → 2^i*n < D*g^[i] n) ∧
      D*g^[i] n*(B-i) ≤ 2^i*n*B := by
    induction i with
    | zero => exact ⟨1,by decide,by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨D,hD,hl,_,hu⟩ := ih (by omega)
      let x := g^[i] n
      obtain ⟨d,_,hd⟩ := (factor_step _ (pos_iter n hn i)).2
      change d*g x=2*x+1 at hd
      have hx := hlarge i (by omega) (pos_iter n hn i)
      change k*(2^k+1) < 2*x+1 at hx
      have hsub : B-i = (B-(i+1))+1 := by omega
      have htail : B-(i+1) ≤ 2*x := by dsimp [B]; omega
      have hc : (2*x+1)*(B-(i+1)) ≤ 2*(x*(B-i)) := by rw [hsub]; nlinarith
      refine ⟨D*d,by positivity,?_,?_,?_⟩
      all_goals simp only [Function.iterate_succ_apply',pow_succ]
      · rw [Nat.mul_assoc D d,hd]; change 2^i*n ≤ D*x at hl; nlinarith
      · intro _; change _ < D*d*g x; rw [Nat.mul_assoc D d,hd]; change 2^i*n ≤ D*x at hl; nlinarith
      · change D*d*g x*(B-(i+1)) ≤ _
        calc
          D*d*g x*(B-(i+1)) = D*((2*x+1)*(B-(i+1))) := by rw [Nat.mul_assoc D d,hd]; ring
          _ ≤ D*(2*(x*(B-i))) := Nat.mul_le_mul_left _ hc
          _ = 2*(D*x*(B-i)) := by ring
          _ ≤ 2*(2^i*n*B) := Nat.mul_le_mul_left _ hu
          _ = _ := by ring
  obtain ⟨D,_,_,hl,hu⟩ := aux k le_rfl
  rw [hclosed] at hl hu
  have hD : 2^k+1 ≤ D := by have := Nat.lt_of_mul_lt_mul_right (hl hk); omega
  have hcancel : D*(B-k) ≤ 2^k*B := by
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_right_comm D n, Nat.mul_right_comm (2^k) n] using hu) hn
  have h := (Nat.mul_le_mul_right (B-k) hD).trans hcancel
  have heq : B-k+k=B := Nat.sub_add_cancel hkB
  have hfull : (2^k+1)*B ≤ 2^k*B+(2^k+1)*k := calc
    _ = (2^k+1)*(B-k)+(2^k+1)*k := by rw [← Nat.mul_add, heq]
    _ ≤ _ := Nat.add_le_add_right h _
  rw [Nat.add_mul,one_mul] at hfull
  have hf := Nat.le_of_add_le_add_left hfull
  rw [Nat.mul_comm (2^k+1) k] at hf
  dsimp [B] at hf
  omega
