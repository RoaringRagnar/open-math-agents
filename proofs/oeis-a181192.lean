import OMAStatements.S_oeis_a181192

open OMA.S_oeis_a181192 Finset

namespace FiveProof

private abbrev State := Fin 16
private def bit (s : State) (i : ℕ) : ℕ := (s.val / 2^i)%2
private def shape (s : State) : Fin 5 → ℕ :=
  let a := bit s 0
  let b := bit s 1
  let c := bit s 2
  let d := bit s 3
  ![a+b+c+d,b+c+d,c+d,d,0]
private def shifted (m : ℕ) (h : Fin 5 → ℕ) (i : Fin 5) := m+h i

private def code (h : Fin 5 → ℕ) : State :=
  ⟨((h 0-h 1)+2*(h 1-h 2)+4*(h 2-h 3)+8*(h 3-h 4))%16,by omega⟩
private def after (s : State) (c : Fin 5) := addCell (shape s) c
private def move (s : State) (c : Fin 5) := code (after s c)

private theorem recover : ∀ s c, allowed (after s c) = true →
    after s c = shifted (after s c 4) (shape (move s c)) := by decide

private def advance (v : State → ℕ) (s : State) :=
  ∑ c : Fin 5, if allowed (after s c) then v (move s c) else 0
private def walk : ℕ → State → ℕ
  | 0, s => if s=0 then 1 else 0
  | t+1, s => advance (walk t) s

private theorem translate (m : ℕ) (h : Fin 5 → ℕ) : allowed (shifted m h) = allowed h := by
  simp [allowed,shifted, Nat.add_assoc]

private theorem normCount (t m : ℕ) (s : State) :
    completions t (shifted m (shape s)) = walk t s := by
  induction t generalizing m s with
  | zero =>
    have base : ∀ z : State, (∀ i, shape z i = shape z 4) ↔ z=0 := by decide
    simp [completions,walk,shifted,base]
  | succ t ih =>
    simp only [completions,walk,advance]
    apply sum_congr rfl
    intro c _
    have e : addCell (shifted m (shape s)) c = shifted m (after s c) := by
      funext i; simp [addCell,shifted,after,Nat.add_assoc]
    rw [e,translate]
    split
    · rename_i ok
      have trans : shifted m (after s c) =
          shifted (m+after s c 4) (shape (move s c)) := by
        funext i
        have same := congrFun (recover s c ok) i
        change m + after s c i = (m + after s c 4) + shape (move s c) i
        change after s c i = after s c 4 + shape (move s c) i at same
        omega
      rw [trans,ih]
    · rfl

private theorem cardWalk (n : ℕ) : count n = walk (5*n) 0 := by
  have h : shifted 0 (shape 0) = fun _ => 0 := by decide
  simpa only [h,count] using normCount (5*n) 0 0

-- Materialize each sixteen-entry vector before the next transfer step.
private def table : ℕ → Vector ℕ 16
  | 0 => Vector.ofFn (walk 0)
  | t+1 => let v := table t
           Vector.ofFn (advance (fun s => v[s]))

private theorem table_spec (t : ℕ) : ∀ s : State, (table t)[s] = walk t s := by
  induction t with
  | zero => simp [table]
  | succ t ih => simp [table,walk,ih]

private theorem firstSteps :
    (table 5)[(0:State)] = 1 ∧ (table 10)[(0:State)] = 14 ∧ (table 15)[(0:State)] = 290 ∧
    ∀ s : State, (table 20)[s] + 40*(table 10)[s] + 8*(table 5)[s] =
      24*(table 15)[s] := by
  decide +kernel

private theorem propagated (t : ℕ) : ∀ s : State,
    walk (t+20) s + 40*walk (t+10) s + 8*walk (t+5) s = 24*walk (t+15) s := by
  induction t with
  | zero => simpa only [zero_add, table_spec] using firstSteps.2.2.2
  | succ t ih =>
    intro s
    change advance (walk (t+20)) s + 40*advance (walk (t+10)) s +
      8*advance (walk (t+5)) s = 24*advance (walk (t+15)) s
    simp only [advance, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro c _
    split <;> simp_all

private theorem recurrence (n : ℕ) :
    count (n+4) + 40*count (n+2) + 8*count (n+1) = 24*count (n+3) := by
  simpa only [cardWalk,Nat.mul_add] using propagated (5*n) 0

private theorem initial : count 1=1 ∧ count 2=14 ∧ count 3=290 := by
  simpa only [cardWalk, Nat.reduceMul, ← table_spec] using
    And.intro firstSteps.1 (And.intro firstSteps.2.1 firstSteps.2.2.1)

open PowerSeries in
private theorem gf :
    (let X : PowerSeries ℚ := X
     series * ((1-2*X)*(1-22*X-4*X^2)) = X*(1-10*X-6*X^2)) := by
  dsimp only
  let X : PowerSeries ℚ := PowerSeries.X
  have form :
      series * ((1-2*X)*(1-22*X-4*X^2)) =
        series - C (24:ℚ)*(series*X^1) + C (40:ℚ)*(series*X^2) +
          C (8:ℚ)*(series*X^3) := by simp only [map_ofNat]; ring
  have num : X*(1-10*X-6*X^2) = X^1 - C (10:ℚ)*X^2 - C (6:ℚ)*X^3 := by simp only [map_ofNat]; ring
  rw [form,num]
  apply PowerSeries.ext
  intro n
  dsimp only [X]
  simp only [map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow,series,coeff_mk]
  obtain h | h := lt_or_ge n 4
  · interval_cases n <;> norm_num [initial.1,initial.2.1,initial.2.2]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
    simp (disch := omega) only [if_pos,if_neg,Nat.reduceSubDiff,coeff_C,sub_zero]
    have hr : (count (m+4):ℚ) + 40*count (m+2) + 8*count (m+1) = 24*count (m+3) := by
      exact_mod_cast recurrence m
    linarith

private noncomputable def closed (n : ℕ) : ℝ :=
  (2:ℝ)^n/4 + ((11-5*Real.sqrt 5)^n*(2+Real.sqrt 5) +
    (-2+Real.sqrt 5)*(11+5*Real.sqrt 5)^n)/(4*Real.sqrt 5)

private theorem rootRec (a : ℝ) (h : a^3+40*a+8=24*a^2) (n : ℕ) :
    a^(n+4)+40*a^(n+2)+8*a^(n+1)=24*a^(n+3) := by
  linear_combination (norm := ring_nf) a^(n+1)*h

private theorem closedRec (n : ℕ) :
    closed (n+4) + 40*closed (n+2) + 8*closed (n+1) = 24*closed (n+3) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have r : ∀ e : ℝ, e=1 ∨ e= -1 → (11+e*5*Real.sqrt 5)^3 +
      40*(11+e*5*Real.sqrt 5)+8 = 24*(11+e*5*Real.sqrt 5)^2 := by
    rintro e (rfl|rfl) <;> ring_nf <;> nlinarith [congrArg (· * Real.sqrt 5) h]
  have plus := rootRec _ (r 1 (Or.inl rfl)) n
  have minus := rootRec _ (r (-1) (Or.inr rfl)) n
  simp only [one_mul,neg_mul,← sub_eq_add_neg] at plus minus
  unfold closed
  linear_combination (norm := ring_nf) (1/4:ℝ)*rootRec 2 (by norm_num) n +
    ((2+Real.sqrt 5)/(4*Real.sqrt 5))*minus +
    ((-2+Real.sqrt 5)/(4*Real.sqrt 5))*plus

private theorem exactValue (n : ℕ) (hn : 0<n) : (count n : ℝ) = closed n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 4
    · have root := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
      have hp : 0 < Real.sqrt 5 := by positivity
      interval_cases n <;> try omega
      all_goals norm_num [initial.1,initial.2.1,initial.2.2,closed] <;>
        field_simp <;> ring_nf <;> nlinarith [congrArg (· * Real.sqrt 5) root,
          congrArg (· ^ 2) root]
    · let m := n-4
      have e : n=m+4 := by dsimp [m]; omega
      have countRec : (count (m+4):ℝ) + 40*count (m+2) + 8*count (m+1) = 24*count (m+3) := by
        exact_mod_cast recurrence m
      rw [ih (m+1) (by omega) (by omega),ih (m+2) (by omega) (by omega),
        ih (m+3) (by omega) (by omega)] at countRec
      rw [e]; linarith [closedRec m]

end FiveProof

theorem OMA.solution : type_of% @OMA.S_oeis_a181192.main :=
  ⟨FiveProof.gf, FiveProof.exactValue⟩
