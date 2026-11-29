import OMAStatements.S_oeis_a289386
open OMA.S_oeis_a289386 Function Finset

/-- Store the length of each run minus one; the first run already contains
one bit and n additional copies when scanning begins. -/
private def scan (b : Bool) (n : ℕ) : List Bool → List ℕ
  | [] => [n]
  | x::xs => if x=b then scan b (n+1) xs else n::scan x 0 xs

private def decode (b : Bool) : List ℕ → List Bool
  | [] => []
  | n::ns => List.replicate (n+1) b ++ decode (!b) ns

private def code (w : List Bool) := scan true 0 (w++[false])

private lemma decode_scan (b : Bool) (n : ℕ) (w : List Bool) :
    decode b (scan b n w) = List.replicate (n+1) b ++ w := by
  induction w generalizing b n with
  | nil => simp [scan,decode]
  | cons x xs ih =>
    cases b <;> cases x <;> simp [scan,decode,ih,List.replicate_succ',List.append_assoc]

private lemma code_inj : Injective code := by
  intro w u h
  have e := congrArg (decode true) h
  simpa [code,decode_scan] using e

private lemma samePrefix (b : Bool) (n j : ℕ) (w : List Bool) :
    scan b n (List.replicate j b ++ w) = scan b (n+j) w := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,scan,if_pos rfl,ih]
    rw [show n+1+j=n+(j+1) by omega]


private lemma scanFlip (b : Bool) (n : ℕ) (w : List Bool) :
    scan (!b) n (w.map Bool.not) = scan b n w := by
  induction w generalizing b n with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=b
    · subst x
      simp only [List.map_cons,scan]
      exact ih b (n+1)
    · have hn : (!x) ≠ (!b) := by cases x <;> cases b <;> simp_all
      simp only [List.map_cons,scan,if_neg h,if_neg hn]
      rw [ih x 0]


private lemma lastRun (a b : Bool) (n j : ℕ) (w : List Bool) :
    scan a n (w ++ b :: List.replicate (j+1) (!b)) =
      scan a n (w++[b]) ++ [j] := by
  induction w generalizing a n with
  | nil =>
    cases a <;> cases b <;> simp [List.replicate_succ,scan,
      show ∀ k (c : Bool), scan c 0 (List.replicate k c)=[k] from by
        intro k c; simpa [scan] using samePrefix c 0 k []]
  | cons x xs ih => cases a <;> cases x <;> simp [scan,ih]

private lemma prefixRound (j : ℕ) (w : List Bool) :
    roundPos (List.replicate j true ++ w) = roundPos w ++ List.replicate j false := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ,roundPos,ih,List.append_assoc]; rw [← List.replicate_succ',List.replicate_succ]

private lemma firstZero (w : List Bool) :
    (∃ j u, w=List.replicate j true ++ false::u) ∨ w=List.replicate w.length true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b with
    | false => exact .inl ⟨0,w,rfl⟩
    | true =>
      rcases ih with ⟨j,u,rfl⟩|h
      · exact .inl ⟨j+1,u,by simp [List.replicate_succ]⟩
      · exact .inr (by simpa [List.replicate_succ] using congrArg (true::·) h)

private lemma conjugate (w : List Bool) : code (roundPos w)=(code w).rotate 1 := by
  rcases firstZero w with ⟨j,u,rfl⟩|h
  · simp only [code,prefixRound,roundPos,List.append_assoc,samePrefix,Nat.zero_add,
      List.cons_append,List.nil_append,scan]
    have e := lastRun true true 0 j (u.map Bool.not)
    have ef := scanFlip false 0 (u++[false])
    simp only [Bool.not_false,List.map_append,List.map_cons,List.map_nil] at ef
    rw [List.replicate_succ'] at e
    simpa [ef,List.rotate_cons_succ] using e
  · generalize hn : w.length=n at h
    subst w
    have p := prefixRound n []
    simp only [List.append_nil,roundPos,List.nil_append] at p
    rw [p]
    simp [code,samePrefix,scan,List.rotate_cons_succ,
      show List.replicate n false ++ [false] = false :: List.replicate n false by
        rw [← List.replicate_succ',List.replicate_succ],
      show scan false 0 (List.replicate n false)=[n] by
        simpa [scan] using samePrefix false 0 n []]

private lemma code_iter (w : List Bool) (t : ℕ) :
    code (roundPos^[t] w)=(code w).rotate t := by
  induction t with
  | zero => simp
  | succ t ih => rw [iterate_succ_apply',conjugate,ih,List.rotate_rotate]

private lemma parity (b : Bool) (n : ℕ) (w : List Bool) :
    (scan b n (w++[false])).length % 2 = if b then 0 else 1 := by
  induction w generalizing b n with
  | nil => cases b <;> simp [scan]
  | cons x xs ih =>
    cases b <;> cases x <;> simp only [List.cons_append,scan,if_true,if_false,
      Bool.false_eq_true,Bool.true_eq_false,List.length_cons] <;>
      first | apply ih | have h₁ := ih true 0; have h₂ := ih false 0; simp at h₁ h₂; omega

private lemma total (b : Bool) (s : List ℕ) : (decode b s).length = s.length+s.sum := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih => simp [decode,ih]; omega

private lemma upper (k t : ℕ) (hd : 2*Nat.lcmUpto ((k+1)/2) ∣ t) : restores k t := by
  intro w hw
  apply code_inj
  rw [code_iter]
  let s := code w
  have htotal := congrArg List.length (decode_scan true 0 (w++[false]))
  simp only [total,List.length_append,List.length_replicate,List.length_singleton,hw] at htotal
  change (code w).length + (code w).sum = _ at htotal
  have hsum : s.length+s.sum=k+2 := by dsimp [s]; omega
  have hpar := parity true 0 w
  change s.length%2=0 at hpar
  by_cases hmax : s.length=k+2
  · have hz : s.sum=0 := by omega
    have hr : s=List.replicate s.length 0 :=
      List.eq_replicate_of_mem (fun a ha => List.sum_eq_zero_iff.mp hz a ha)
    change s.rotate t=s
    conv_lhs => rw [hr,List.rotate_replicate]
    exact hr.symm
  · have hnon : s.length ≠ 0 := by
      intro h
      have e : s=[] := List.length_eq_zero_iff.mp h
      simp [e] at hsum
    have hm : s.length/2 ∈ Icc 1 ((k+1)/2) := by rw [mem_Icc]; omega
    have de : s.length/2 ∣ Nat.lcmUpto ((k+1)/2) := Finset.dvd_lcm hm
    have dt : s.length ∣ t := (show s.length ∣ 2*Nat.lcmUpto ((k+1)/2) by
      convert Nat.mul_dvd_mul_left 2 de using 1; omega).trans hd
    obtain ⟨q,hq⟩ := dt
    exact hq ▸ List.rotate_length_mul _ q

private def pairs : ℕ → List Bool
  | 0 => []
  | n+1 => false::true::pairs n

private lemma pairsLen (n : ℕ) : (pairs n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih]; omega

private lemma scanPairs (n a : ℕ) :
    scan true a (pairs n++[false])=a::List.replicate (2*n+1) 0 := by
  induction n generalizing a with
  | zero => simp [pairs,scan]
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega]
    simp [pairs,scan,ih,List.replicate_succ]

private lemma marker (a r t : ℕ) (ha : 0 < a) (hr :
    (a::List.replicate r 0).rotate t=a::List.replicate r 0) : r+1 ∣ t := by
  let s := a::List.replicate r 0
  have hm : t%(r+1) < s.length := by simpa [s] using Nat.mod_lt t (Nat.succ_pos r)
  have hrot : s.rotate (t%(r+1))=s := by simpa [s] using (List.rotate_mod s t).trans hr
  have e := congrArg List.head? hrot
  rw [List.head?_rotate hm] at e
  apply Nat.dvd_of_mod_eq_zero
  cases h : t%(r+1) with
  | zero => rfl
  | succ j =>
    rw [h] at e hm
    have hj : j < r := by simpa [s] using hm
    simp [s,hj] at e
    omega

private lemma lower (k t : ℕ) (hk : 0 < k) (h : restores k t) :
    2*Nat.lcmUpto ((k+1)/2) ∣ t := by
  have dv (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ (k+1)/2) : 2*i ∣ t := by
    let a := k+2-2*i
    let j := i-1
    let w := List.replicate a true ++ pairs j
    have hw : w.length=k := by simp only [w,List.length_append,List.length_replicate,pairsLen]; dsimp [a,j]; omega
    have hc : code w = a::List.replicate (2*j+1) 0 := by simp [code,w,List.append_assoc,samePrefix,scanPairs]
    have hr := code_iter w t
    rw [h w hw,hc] at hr
    have ha : 0 < a := by dsimp [a]; omega
    have q := marker _ _ _ ha hr.symm
    have he : 2*j+1+1=2*i := by dsimp [j]; omega
    rwa [he] at q
  obtain ⟨u,hu⟩ := (show 2∣t from by simpa using dv 1 le_rfl (by omega))
  rw [hu]
  apply Nat.mul_dvd_mul_left
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
  have hi' := dv i hi₁ hi₂
  rw [hu] at hi'
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hi'

/-- A prime power in (m,2m] contributes a carry when adding m to itself. -/
private lemma doubleLcm (m : ℕ) (hm : 0 < m) :
    Nat.lcmUpto (2*m) ∣ Nat.centralBinom m * Nat.lcmUpto m := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.mul_ne_zero
    (Nat.centralBinom_pos _).ne' (Nat.lcmUpto_ne_zero _))).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.centralBinom_pos _).ne' (Nat.lcmUpto_ne_zero _)]
  simp only [Finsupp.add_apply,Nat.factorization_lcmUpto _ hp]
  let e := p.log m+1
  have he : m < p^e := Nat.lt_pow_succ_log_self hp.one_lt m
  have he' : p.log (2*m) ≤ e := by
    have hp2 := hp.two_le
    have hhi : 2*m < p^(e+1) := by rw [pow_succ]; nlinarith
    have hh := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega : 2*m≠0)).mpr hhi
    omega
  by_cases heq : p.log (2*m) ≤ p.log m
  · omega
  have eq : p.log (2*m)=e := by dsimp [e] at *; omega
  have hpow : p^e ≤ 2*m := by rw [← eq]; exact Nat.pow_log_le_self _ (by omega)
  have carry : 0 < (Nat.centralBinom m).factorization p := by
    change 0 < ((2*m).choose m).factorization p
    rw [show 2*m=m+m by omega,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [e]; omega,?_⟩,?_⟩⟩
    · rw [← two_mul,eq]; omega
    · rw [Nat.mod_eq_of_lt he]; omega
  dsimp [e] at eq
  omega

private lemma powerBound (s : ℕ) : Nat.lcmUpto (2^s) ≤ 4^(2^s-1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    let m := 2^s
    have hm : 0 < m := by positivity
    have bound := Nat.le_of_dvd (Nat.mul_pos (Nat.centralBinom_pos m) (Nat.lcmUpto_pos m)) (doubleLcm m hm)
    have hprod := Nat.mul_le_mul (Nat.centralBinom_le_four_pow m) ih
    change Nat.lcmUpto (2^(s+1)) ≤ _
    rw [pow_succ',show 2*(2^s)-1=m+(m-1) by dsimp [m]; omega,pow_add]
    exact bound.trans hprod

theorem OMA.solution : type_of% @OMA.S_oeis_a289386.main := by
  refine ⟨fun k t hk => ⟨lower _ _ hk,upper _ _⟩,?_⟩
  intro M
  let m := 2^M
  have hm : 0 < m := by positivity
  have hbig : M ≤ 2*m := by have h := Nat.lt_two_pow_self (n:=M); dsimp [m]; omega
  refine ⟨2*m,hbig,2*Nat.lcmUpto m,Nat.mul_pos (by decide) (Nat.lcmUpto_pos m),?_,?_⟩
  · have hb := powerBound M
    change Nat.lcmUpto m ≤ 4^(m-1) at hb
    have e : (2:ℕ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
    rw [e,show m=(m-1)+1 by omega,pow_succ]
    have a : 0 < 4^(m-1) := by positivity
    nlinarith [show Nat.lcmUpto (m-1+1)=Nat.lcmUpto m by rw [Nat.sub_add_cancel (by omega)]]
  · apply upper
    rw [show (2*m+1)/2=m by omega]
