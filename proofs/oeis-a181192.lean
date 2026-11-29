import OMAStatements.S_oeis_a181192

/-!
An increasing filling is equivalent to a path of legal column-height profiles.
The first part proves this bijection directly from the four directed neighbor relations.
The second part computes the transfer recurrence on the sixteen translation classes.
-/
namespace OMA.S_oeis_a181192
def allowed (h : Fin 5 → ℕ) : Bool :=
  decide (∀ i : Fin 4, h i.succ ≤ h i.castSucc ∧ h i.castSucc ≤ h i.succ+1)

def addCell (h : Fin 5 → ℕ) (c i : Fin 5) : ℕ := h i + if i=c then 1 else 0

/-- Each choice of a column places the next integer. Ending with equal
heights after 5n moves fills precisely an n by 5 rectangle. Every
admissible filling gives exactly one such order of column choices. -/
def completions : ℕ → (Fin 5 → ℕ) → ℕ
  | 0, h => if ∀ i, h i = h 4 then 1 else 0
  | t+1, h => ∑ c : Fin 5,
      if allowed (addCell h c) then completions t (addCell h c) else 0

def count (n : ℕ) := completions (5*n) (fun _ => 0)

/-- The OEIS sequence starts at n=1, so the series has zero constant
coefficient. The denominator below has constant coefficient one. -/
noncomputable def series : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n=0 then 0 else (count n : ℚ)


end OMA.S_oeis_a181192
open OMA.S_oeis_a181192 Finset
namespace FiveBridge
private abbrev Pos (n : ℕ) := Fin n × Fin 5
private def listing {α : Type*} (r : α → α → Prop) (s : α → Prop)
    {t : ℕ} (f : Fin t → α) : Prop :=
  Function.Injective f ∧ (∀ x, (∃ i, f i = x) ↔ s x) ∧ ∀ i j, r (f i) (f j) → i < j

private theorem listingCons {α : Type*} {r : α → α → Prop} (irrefl : ∀ x, ¬r x x)
    (s : α → Prop) {t : ℕ} (p : α) (f : Fin t → α) :
    listing r s (Fin.cons (α := fun _ => α) p f) ↔
      s p ∧ (∀ q, s q → ¬r q p) ∧ listing r (fun q => s q ∧ q ≠ p) f := by
  constructor
  · rintro ⟨inj,covers,ordered⟩
    have fresh (i : Fin t) : f i ≠ p := by
      intro eq
      have ee : Fin.cons (α := fun _ => α) p f i.succ = Fin.cons (α := fun _ => α) p f 0 := by simpa using eq
      exact Fin.succ_ne_zero i (inj ee)
    refine ⟨(covers p).mp ⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro q hq e
      obtain ⟨j,rfl⟩ := (covers q).mpr hq
      exact (Fin.not_lt_zero j) (ordered j 0 e)
    · intro i j e
      exact Fin.succ_inj.mp (inj (show Fin.cons (α := fun _ => α) p f i.succ = Fin.cons (α := fun _ => α) p f j.succ by simpa using e))
    · intro q
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨(covers _).mp ⟨i.succ,by simp⟩, fresh i⟩
      · rintro ⟨hq,ne⟩
        obtain ⟨j,hj⟩ := (covers q).mpr hq
        refine Fin.cases ?_ (fun i eq => ⟨i,by simpa using eq⟩) j hj
        intro eq
        exact (ne eq.symm).elim
    · intro i j e
      exact Fin.succ_lt_succ_iff.mp (ordered i.succ j.succ (by simpa using e))
  · rintro ⟨hp,first,inj,covers,ordered⟩
    have value (i : Fin t) : s (f i) ∧ f i ≠ p := (covers _).mp ⟨i,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun u => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun v eq => ?_) j
        exact ((value v).2 eq.symm).elim
      · refine Fin.cases (fun eq => ?_) (fun v eq => ?_) j
        · exact ((value u).2 eq).elim
        · exact congrArg Fin.succ (inj (by simpa using eq))
    · intro q
      constructor
      · rintro ⟨i,rfl⟩
        exact Fin.cases hp (fun j => (value j).1) i
      · intro hq
        by_cases eq : q = p
        · exact ⟨0,eq.symm⟩
        · obtain ⟨i,hi⟩ := (covers q).mpr ⟨hq,eq⟩
          exact ⟨i.succ,by simpa using hi⟩
    · intro i j
      refine Fin.cases ?_ (fun u => ?_) i
      · refine Fin.cases (fun e => (irrefl p e).elim) (fun v _ => Fin.succ_pos v) j
      · refine Fin.cases (fun e => (first _ (value u).1 e).elim)
          (fun v e => Fin.succ_lt_succ_iff.mpr (ordered u v (by simpa using e))) j

private def remains {n : ℕ} (h : Fin 5 → ℕ) (p : Pos n) := h p.2 ≤ p.1.val
private def ideal {n : ℕ} (h : Fin 5 → ℕ) :=
  ∀ p q : Pos n, below p q → remains h p → remains h q

private theorem ideal_iff {n : ℕ} {h : Fin 5 → ℕ} (bounds : ∀ i, h i ≤ n) :
    ideal (n:=n) h ↔ allowed h = true := by
  simp only [allowed,decide_eq_true_eq]
  constructor
  · intro hi i
    constructor
    · by_contra! bad
      have bd := bounds i.succ
      let row : Fin n := ⟨h i.castSucc,by omega⟩
      have hh := hi (row,i.castSucc) (row,i.succ) (Or.inl ⟨rfl,rfl⟩) (Nat.le_refl _)
      change h i.succ ≤ h i.castSucc at hh
      omega
    · by_contra! bad
      have bd := bounds i.castSucc
      let row : Fin n := ⟨h i.succ,by omega⟩
      let next : Fin n := ⟨h i.succ+1,by omega⟩
      have hh := hi (row,i.succ) (next,i.castSucc) (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) (Nat.le_refl _)
      change h i.castSucc ≤ h i.succ+1 at hh
      omega
  · intro hh ⟨r,c⟩ ⟨z,d⟩ edge src
    change h c ≤ r.val at src
    change h d ≤ z.val
    rcases edge with ⟨row,col⟩ | ⟨row,col⟩ | ⟨row,col⟩ | ⟨row,col⟩
    all_goals change _ = _ at row col
    · have e : ∃ i : Fin 4, c=i.castSucc ∧ d=i.succ := by
        exact ⟨⟨c.val,by change d.val=c.val+1 at col; omega⟩, rfl, Fin.ext col⟩
      obtain ⟨i,rfl,rfl⟩ := e
      have := (hh i).1
      change z.val=r.val at row
      omega
    · change d.val=c.val at col
      obtain rfl := Fin.ext col
      change z.val=r.val+1 at row
      omega
    · have e : ∃ i : Fin 4, c=i.castSucc ∧ d=i.succ := by
        exact ⟨⟨c.val,by change d.val=c.val+1 at col; omega⟩, rfl, Fin.ext col⟩
      obtain ⟨i,rfl,rfl⟩ := e
      have := (hh i).1
      change z.val=r.val+1 at row
      omega
    · have e : ∃ i : Fin 4, d=i.castSucc ∧ c=i.succ := by
        exact ⟨⟨d.val,by change c.val=d.val+1 at col; omega⟩, rfl, Fin.ext col⟩
      obtain ⟨i,rfl,rfl⟩ := e
      have := (hh i).2
      change z.val=r.val+1 at row
      omega

private theorem irref {n} (p : Pos n) : ¬ below p p := by
  rcases p with ⟨r,c⟩
  simp [below]

private theorem boundsAdd {n} {h : Fin 5 → ℕ} (b : ∀ i, h i ≤ n) {c} (lt : h c < n) :
    ∀ i, addCell h c i ≤ n := by
  intro i
  by_cases e : i=c
  · subst i; simpa [addCell] using lt
  · simpa [addCell,e] using b i

private theorem removed {n} {h : Fin 5 → ℕ} {p : Pos n} (row : p.1.val=h p.2) (q : Pos n) :
    remains (addCell h p.2) q ↔ remains h q ∧ q ≠ p := by
  rcases q with ⟨r,c⟩; rcases p with ⟨z,d⟩
  change z.val=h d at row
  change h c + (if c=d then 1 else 0) ≤ r.val ↔ h c ≤ r.val ∧ (r,c) ≠ (z,d)
  by_cases e : c=d
  · subst c
    simp [Fin.ext_iff,row]
    omega
  · simp [e]

private theorem head_iff {n} {h : Fin 5 → ℕ} (b : ∀ i, h i ≤ n)
    (ok : allowed h=true) (p : Pos n) :
    (remains h p ∧ ∀ q, remains h q → ¬below q p) ↔
    (p.1.val=h p.2 ∧ allowed (addCell h p.2)=true) := by
  constructor
  · rintro ⟨hp,minimal⟩
    have row : p.1.val = h p.2 := by
      change h p.2 ≤ p.1.val at hp
      by_contra! diff
      let prev : Pos n := (⟨p.1.val-1,by have := p.1.isLt; omega⟩,p.2)
      exact minimal prev (show h p.2 ≤ p.1.val-1 by omega)
        (Or.inr (Or.inl ⟨by change p.1.val=p.1.val-1+1; omega,rfl⟩))
    refine ⟨row,(ideal_iff (boundsAdd b (row ▸ p.1.isLt))).mp ?_⟩
    intro u v ed hu
    have hu0 := ((removed row u).mp hu).1
    refine (removed row v).mpr ⟨(ideal_iff b).mpr ok u v ed hu0,?_⟩
    rintro rfl
    exact minimal u hu0 ed
  · rintro ⟨row,good⟩
    refine ⟨show h p.2 ≤ p.1.val by omega,?_⟩
    intro q hq ed
    have qq : q ≠ p := by rintro rfl; exact irref q ed
    have hd := (ideal_iff (boundsAdd b (row ▸ p.1.isLt))).mpr good q p ed ((removed row q).mpr ⟨hq,qq⟩)
    exact ((removed row p).mp hd).2 rfl

private theorem splitAt {n t} {h : Fin 5 → ℕ} (b : ∀ i, h i ≤ n) (ok : allowed h=true)
    (p : Pos n) (f : Fin t → Pos n) :
    listing below (remains h) (Fin.cons p f) ↔ p.1.val=h p.2 ∧
      allowed (addCell h p.2)=true ∧ listing below (remains (addCell h p.2)) f := by
  rw [listingCons irref]
  constructor
  · rintro ⟨hp,hm,tail⟩
    obtain ⟨row,step⟩ := (head_iff b ok p).mp ⟨hp,hm⟩
    have eq : remains (n:=n) (addCell h p.2) = fun q => remains h q ∧ q≠p :=
      funext fun q => propext (removed row q)
    exact ⟨row,step,eq ▸ tail⟩
  · rintro ⟨row,step,tail⟩
    obtain ⟨hp,hm⟩ := (head_iff b ok p).mpr ⟨row,step⟩
    have eq : remains (n:=n) (addCell h p.2) = fun q => remains h q ∧ q≠p :=
      funext fun q => propext (removed row q)
    exact ⟨hp,hm,eq ▸ tail⟩

private abbrev Orders (n t : ℕ) (h : Fin 5 → ℕ) :=
  {f : Fin t → Pos n // listing below (remains h) f}
private abbrev Step (n : ℕ) (h : Fin 5 → ℕ) :=
  {c : Fin 5 // h c < n ∧ allowed (addCell h c) = true}

private def orderSplit {n t} {h : Fin 5 → ℕ} (b : ∀ i, h i ≤ n) (ok : allowed h=true) :
    Orders n (t+1) h ≃ Σ c : Step n h, Orders n t (addCell h c.val) := by
  let headParts (l : Orders n (t+1) h) := (splitAt b ok (l.val 0) (Fin.tail l.val)).mp
    (by simpa only [Fin.cons_self_tail] using l.property)
  let toRight (l : Orders n (t+1) h) : Σ c : Step n h, Orders n t (addCell h c.val) :=
    ⟨⟨(l.val 0).2,(headParts l).1 ▸ (l.val 0).1.isLt,(headParts l).2.1⟩,
      ⟨Fin.tail l.val,(headParts l).2.2⟩⟩
  let toLeft (s : Σ c : Step n h, Orders n t (addCell h c.val)) : Orders n (t+1) h :=
    let p : Pos n := (⟨h s.1.val,s.1.property.1⟩,s.1.val)
    ⟨Fin.cons p s.2.val,(splitAt b ok p s.2.val).mpr ⟨rfl,s.1.property.2,s.2.property⟩⟩
  refine ⟨toRight,toLeft,?_,?_⟩
  · intro l
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Prod.ext
      · apply Fin.ext; exact (headParts l).1.symm
      · rfl
    · rfl
  · rintro ⟨⟨c,lt,step⟩,⟨f,hf⟩⟩
    rfl

private theorem sumAdd (h : Fin 5 → ℕ) (c : Fin 5) :
    ∑ i, addCell h c i = (∑ i, h i)+1 := by
  simp [addCell,Finset.sum_add_distrib]

private theorem overshoot {t n} {h : Fin 5 → ℕ} (mass : (∑ i,h i)+t=5*n)
    (bad : ∃ i, n<h i) : completions t h = 0 := by
  induction t generalizing h with
  | zero =>
    have no : ¬∀ i, h i = h 4 := by
      intro flat
      obtain ⟨i,hi⟩ := bad
      simp only [flat,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.add_zero] at mass
      rw [flat i] at hi
      omega
    simp [completions,no]
  | succ t ih =>
    rw [completions]
    apply Finset.sum_eq_zero
    intro c _
    split
    · apply ih
      · rw [sumAdd]; omega
      · obtain ⟨i,lt⟩ := bad
        exact ⟨i,lt_of_lt_of_le lt (Nat.le_add_right ..)⟩
    · rfl

private noncomputable def ordCount (n t : ℕ) (h : Fin 5 → ℕ) : ℕ := Nat.card (Orders n t h)

private theorem cardWalk {n t} {h : Fin 5 → ℕ} (b : ∀ i, h i ≤ n)
    (ok : allowed h=true) (mass : (∑ i,h i)+t=5*n) :
    ordCount n t h = completions t h := by
  classical
  induction t generalizing h with
  | zero =>
    have flat (i : Fin 5) : h i = n := by
      have small := b i
      by_contra! ne
      have lt : ∑ j, h j < ∑ _j : Fin 5, n :=
        Finset.sum_lt_sum (fun j _ => b j) ⟨i,Finset.mem_univ _,by omega⟩
      simp at lt
      omega
    have allflat : ∀ i, h i=h 4 := fun i => (flat i).trans (flat 4).symm
    let emptyList : Orders n 0 h := ⟨Fin.elim0,by
      refine ⟨fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i⟩
      intro p
      simp [remains,flat,Nat.not_le.mpr p.1.isLt]⟩
    have : Unique (Orders n 0 h) := ⟨⟨emptyList⟩,fun f => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
    simp [ordCount,completions,allflat]
  | succ t ih =>
    rw [ordCount,Nat.card_congr (orderSplit (n:=n) (t:=t) b ok),Nat.card_sigma,completions]
    let pred := fun c : Fin 5 => h c < n ∧ allowed (addCell h c)=true
    rw [← Finset.sum_subtype (p:=pred) (Finset.univ.filter pred) (by simp) (fun c => Nat.card (Orders n t (addCell h c)))]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases step : allowed (addCell h c)=true
    · by_cases lt : h c<n
      · simp [lt,step]
        simpa [ordCount] using ih (boundsAdd b lt) step (by rw [sumAdd]; omega)
      · have excess :=  overshoot (n:=n) (t:=t) (h:=addCell h c)
          (by rw [sumAdd]; omega) ⟨c,by simp [addCell]; omega⟩
        simp [lt,step,excess]
    · simp [step]

private noncomputable def allEquiv (n : ℕ) :
    {f : Fin n × Fin 5 ≃ Fin (n*5) // ∀ p q, below p q → f p<f q} ≃
    Orders n (n*5) (fun _ => 0) := by
  classical
  let fw (l : {f : Pos n ≃ Fin (n*5) // ∀ p q, below p q → f p<f q}) :
      Orders n (n*5) (fun _ => 0) :=
    ⟨l.val.symm, l.val.symm.injective,fun q => ⟨fun _ => Nat.zero_le _, fun _ => l.val.symm.surjective q⟩,
      fun i j ed => by simpa using l.property _ _ ed⟩
  let back (l : Orders n (n*5) (fun _ => 0)) :
      {f : Pos n ≃ Fin (n*5) // ∀ p q, below p q → f p<f q} :=
    let e := Equiv.ofBijective l.val ⟨l.property.1,fun q => (l.property.2.1 q).mpr (Nat.zero_le _)⟩
    ⟨e.symm, fun p q ed => l.property.2.2 _ _ (by change below (e (e.symm p)) (e (e.symm q)); simpa using ed)⟩
  refine ⟨fw,back,?_,?_⟩
  · intro l
    apply Subtype.ext
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro i
    rfl
  · intro l
    apply Subtype.ext
    rfl

theorem count_eq (n : ℕ) : a n = count n := by
  unfold a count
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (allEquiv n), Nat.mul_comm n 5]
  exact cardWalk (fun i => Nat.zero_le _) (by decide) (by simp)

end FiveBridge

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

theorem OMA.solution : type_of% @OMA.S_oeis_a181192.main := by
  open OMA.S_oeis_a181192 in
  constructor
  · simpa only [FiveBridge.count_eq, series] using FiveProof.gf
  · intro n hn
    rw [FiveBridge.count_eq]
    convert FiveProof.exactValue n hn using 1
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
    rfl
