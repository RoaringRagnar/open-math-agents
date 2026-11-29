import OMAReductions.R_oeis_a137051_R1

/-!
# Seven decimal positions exclude all additional small-alphabet pairs
At depth k keep precisely the root residues whose square and fourth power have
allowed digits in all k low positions. The seven-position survivors all have
at least four distinct digits on one side. Small roots are checked separately.
-/
namespace SquarePalette
open OMA.S_oeis_a137051

private def atPos (k n : ℕ) := n/10^k%10
private def allowed (d : ℕ) : Bool := [1,4,5,8,9].contains d
private def ok (k r : ℕ) : Bool := allowed (atPos k (r^2)) && allowed (atPos k (r^4))
private def roots : ℕ → List ℕ
  | 0 => [0]
  | k+1 => (roots k).flatMap fun a =>
      ((List.range 10).map (fun d => a+10^k*d)).filter (ok k)

private lemma stable (k depth n e : ℕ) (h : k<depth) :
    atPos k ((n%10^depth)^e) = atPos k (n^e) := by
  have eq := ((Nat.mod_modEq n (10^depth)).pow e).of_dvd (Nat.pow_dvd_pow 10 (by omega : k+1≤depth))
  change _ % (10^(k+1)) = _ % (10^(k+1)) at eq
  rw [pow_succ] at eq
  simpa only [atPos,Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v/10^k) eq

private lemma cover (k r : ℕ) (h : ∀ i<k, ok i r=true) : r%10^k ∈ roots k := by
  induction k with
  | zero => simp [roots,Nat.mod_one]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨r%10^k,ih (fun i hi => h i (by omega)),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply List.mem_map.mpr
      exact ⟨(r/10^k)%10,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by rw [pow_succ,Nat.mod_mul]⟩
    · simpa only [ok,stable k (k+1) r 2 (by omega),stable k (k+1) r 4 (by omega)] using h k (by omega)

private lemma atPos_mem (k n : ℕ) (hn : 10^k ≤ n) : atPos k n ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by simp at hn; omega)]
    simp [atPos]
  | succ k ih =>
    have hdiv : 10^k ≤ n/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr (by simpa [pow_succ] using hn)
    have pos : 0<10^(k+1) := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega)]
    apply List.mem_cons_of_mem
    simpa only [atPos,Nat.div_div_eq_div_mul,pow_succ'] using ih (n/10) hdiv

private def low (k n : ℕ) := ((List.range k).map (fun i => atPos i n)).toFinset

private lemma low_subset (k n : ℕ) (hn : 10^k≤n) : low k n ⊆ (Nat.digits 10 n).toFinset := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  apply List.mem_toFinset.mpr
  exact atPos_mem i n (le_trans (Nat.pow_le_pow_right (by decide) (by have := List.mem_range.mp hi; omega)) hn)

private lemma low_mod (k r e : ℕ) : low k ((r%10^k)^e)=low k (r^e) := by
  unfold low
  congr 1
  exact List.map_congr_left (fun i hi => stable i k r e (List.mem_range.mp hi))

private lemma root_mem (k r : ℕ) (hr : 10^k≤r^2) (hs : 10^k≤r^4)
    (a : UsesDigits (r^2)) (b : UsesDigits (r^4)) : r%10^k ∈ roots k := by
  apply cover
  intro i hi
  have le := Nat.pow_le_pow_right (n:=10) (by decide) (Nat.le_of_lt hi)
  have a' := a _ (atPos_mem i _ (le.trans hr))
  have b' := b _ (atPos_mem i _ (le.trans hs))
  simpa [ok,allowed,Finset.mem_insert,Finset.mem_singleton] using And.intro a' b'

private def clean (n : ℕ) := (Nat.digits 10 n).all allowed
private lemma clean_of {n : ℕ} (h : UsesDigits n) : clean n=true := by
  apply List.all_eq_true.mpr
  intro d hd
  simpa [allowed,Finset.mem_insert,Finset.mem_singleton] using h d hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma small_check : ∀ r ∈ (List.range 100 ++ roots 4),
    r≠0 → clean (r^2)=true → clean (r^4)=true → (Nat.digits 10 (r^4)).toFinset.card≤3 → r=1 ∨ r=3 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma seven_check : ∀ r ∈ roots 7, 3 < (low 7 (r^2)).card ∨ 3 < (low 7 (r^4)).card := by
  decide

theorem sparse : OMA.R_oeis_a137051_R1.H1 := by
  intro r hr ha hb hc hd
  by_cases h : r<10000
  · apply small_check r _ (by omega) (clean_of ha) (clean_of hb) hd
    by_cases h' : r<100
    · exact List.mem_append_left _ (List.mem_range.mpr h')
    · have h100 : 100≤r := by omega
      have h2 := Nat.pow_le_pow_left h100 2
      have h4 := Nat.pow_le_pow_left h100 4
      have hm := root_mem 4 r (by norm_num at *; omega) (by norm_num at *; omega) ha hb
      exact List.mem_append_right _ (by simpa [Nat.mod_eq_of_lt h] using hm)
  · have h10000 : 10000≤r := by omega
    have h2 : 10^7≤r^2 := (by decide : 10^7≤10000^2).trans (Nat.pow_le_pow_left h10000 2)
    have h4 : 10^7≤r^4 := (by decide : 10^7≤10000^4).trans (Nat.pow_le_pow_left h10000 4)
    have he := seven_check _ (root_mem 7 r h2 h4 ha hb)
    rw [low_mod,low_mod] at he
    have := Finset.card_le_card (low_subset _ _ h2)
    have := Finset.card_le_card (low_subset _ _ h4)
    omega
end SquarePalette

/-!
The full five-digit alphabet has a different behavior. Starting with the
compatible suffixes 441 and 481, each state reaches a fork with two viable
children, and each state lifts to simultaneous square and fourth-power
residues. Hence an argument from trailing digits alone cannot terminate.
-/

namespace SquareDigits

def digit (n : ℕ) : Prop := n=1 ∨ n=4 ∨ n=5 ∨ n=8 ∨ n=9
instance (n : ℕ) : Decidable (digit n) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

/-- The square ends in r and its fourth power ends in s, with p the next place value. -/
structure State where
  p : ℕ
  r : ℕ
  s : ℕ
  q : ℕ

def Valid (x : State) : Prop :=
  40 ∣ x.p ∧ x.p % 3=1 ∧ x.r % 10=1 ∧ x.r^2=x.s+x.p*x.q ∧
  ∃ w t u : ℤ, w=10*t+1 ∧ w^2=(x.r:ℤ)+(x.p:ℤ)*u

def total (x : State) (d : ℕ) := x.q + 2*x.r*d + x.p*d^2
def extend (x : State) (d : ℕ) : State :=
  ⟨10*x.p, x.r+x.p*d, x.s+x.p*(total x d%10), total x d/10⟩
def Legal (x : State) (d : ℕ) : Prop := digit d ∧ digit (total x d%10)

lemma total_mod {x : State} (hx : Valid x) (d : ℕ) :
    total x d % 10 = (x.q%10+2*d)%10 := by
  obtain ⟨⟨k,hp⟩,_,hr,_,_⟩ := hx
  obtain ⟨a,ha⟩ : ∃ a, x.r=10*a+1 := ⟨x.r/10,by omega⟩
  unfold total
  rw [hp,ha,show x.q+2*(10*a+1)*d+40*k*d^2=x.q+2*d+10*(2*a*d+4*k*d^2) by ring]
  simp [Nat.add_mod]

lemma valid_extend {x : State} (hx : Valid x) (d : ℕ) : Valid (extend x d) := by
  obtain ⟨⟨k,hp⟩,h3,hr,hs,w,t,u,hw,hu⟩ := hx
  have hdiv := Nat.mod_add_div (total x d) 10
  refine ⟨⟨10*k,by change 10*x.p=_; rw [hp]; ring⟩,?_,?_,?_,?_⟩
  · change (10*x.p)%3=1; omega
  · change (x.r+x.p*d)%10=1; rw [hp,show 40*k*d=10*(4*k*d) by ring]; simpa using hr
  · change (x.r+x.p*d)^2 = x.s+x.p*(total x d%10)+10*x.p*(total x d/10)
    calc (x.r+x.p*d)^2 = x.s+x.p*(total x d) := by unfold total; nlinarith only [hs]
         _ = _ := by
           conv_lhs => rw [← hdiv]
           ring
  · let j : ℤ := (d:ℤ)-u
    refine ⟨w+20*(k:ℤ)*j,t+2*(k:ℤ)*j,j*t+(k:ℤ)*j^2,?_,?_⟩
    · rw [hw]; ring
    · change _ = ((x.r+x.p*d:ℕ):ℤ)+((10*x.p:ℕ):ℤ)*_
      rw [hp] at hu ⊢
      push_cast at hu ⊢
      dsimp [j]
      linear_combination hu + (40*(k:ℤ)*((d:ℤ)-u))*hw

private lemma choices (c : ℕ) (hc : c<10) :
    (∃ a b : ℕ, a≠b ∧ digit a ∧ digit b ∧ digit ((c+2*a)%10) ∧ digit ((c+2*b)%10)) ∨
    (c=4 ∧ digit 5 ∧ (c+2*5)%10=4) := by
  interval_cases c <;> first
    | exact Or.inl ⟨4,9,by decide⟩
    | exact Or.inl ⟨1,8,by decide⟩
    | exact Or.inl ⟨5,8,by decide⟩
    | exact Or.inr (by decide)

inductive Reach (x : State) : State → Prop
  | refl : Reach x x
  | step {y : State} : Reach x y → ∀ d, Legal y d → Reach x (extend y d)

lemma Reach.trans {x y z : State} (h : Reach x y) (h' : Reach y z) : Reach x z := by
  induction h' with
  | refl => exact h
  | step _ d hd ih => exact ih.step d hd

def measure (x : State) : ℤ := 81*(x.q:ℤ)-90*(x.r:ℤ)+25*(x.p:ℤ)+36

lemma forced_measure {x : State} (h : total x 5%10=4) :
    10 * measure (extend x 5) = measure x := by
  have hq : 10*(total x 5/10)+4=total x 5 := by omega
  have cast := congrArg (fun n : ℕ => (n:ℤ)) hq
  simp only [total,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at cast
  unfold measure extend
  simp only [total,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination 81*cast

/-- Every compatible suffix has two different compatible extensions at some later digit. -/
theorem eventually_branches (x : State) (hx : Valid x) :
    ∃ y, Reach x y ∧ ∃ a b, a≠b ∧ Legal y a ∧ Legal y b := by
  generalize hm : (measure x).natAbs = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rcases choices (x.q%10) (Nat.mod_lt _ (by decide)) with ⟨a,b,hab,ha,hb,hA,hB⟩ | ⟨_,h5,he⟩
    · exact ⟨x,.refl,a,b,hab,⟨ha,by rwa [total_mod hx]⟩,⟨hb,by rwa [total_mod hx]⟩⟩
    · have h4 : total x 5%10=4 := (total_mod hx 5).trans he
      have e := forced_measure h4
      have en := congrArg Int.natAbs e
      rw [Int.natAbs_mul] at en
      have pos : measure x ≠ 0 := by
        intro h0
        have hp := hx.2.1
        unfold measure at h0
        omega
      have lt : (measure (extend x 5)).natAbs < m := by
        change 10*(measure (extend x 5)).natAbs=(measure x).natAbs at en
        have := Int.natAbs_ne_zero.mpr pos
        omega
      obtain ⟨y,hy,hs⟩ := ih _ lt (extend x 5) (valid_extend hx 5) rfl
      exact ⟨y,(Reach.step (.refl : Reach x x) 5 ⟨h5,by rw [h4]; decide⟩).trans hy,hs⟩
end SquareDigits

namespace SquareDigits

def Clean (p r : ℕ) : Prop :=
  p = 10^(Nat.digits 10 r).length ∧ r < p ∧ ∀ d ∈ Nat.digits 10 r, digit d

private lemma clean_push {p r d : ℕ} (h : Clean p r) (hd : digit d) :
    Clean (10*p) (r+p*d) := by
  obtain ⟨hp,hr,ha⟩ := h
  have hlo : 0<d := by rcases hd with h|h|h|h|h <;> omega
  have hhi : d<10 := by rcases hd with h|h|h|h|h <;> omega
  have one : Nat.digits 10 d = [d] := Nat.digits_of_lt 10 d (by omega) hhi
  have eq : Nat.digits 10 (r+p*d) = Nat.digits 10 r ++ [d] := by
    rw [hp,← Nat.digits_append_digits (by decide : 0<10),one]
  refine ⟨?_,?_,?_⟩
  · rw [eq,List.length_append,hp]; simp [pow_succ,Nat.mul_comm]
  · have := Nat.mul_le_mul_left p (show d+1≤10 by omega)
    nlinarith only [this,hr]
  · intro z hz
    rw [eq,List.mem_append] at hz
    rcases hz with hz|hz
    · exact ha _ hz
    · simp only [List.mem_singleton] at hz
      simpa only [hz] using hd

def Good (x : State) : Prop := Valid x ∧ Clean x.p x.r ∧ Clean x.p x.s

lemma good_step {x : State} (hx : Good x) {d : ℕ} (h : Legal x d) : Good (extend x d) :=
  ⟨valid_extend hx.1 _,clean_push hx.2.1 h.1,clean_push hx.2.2 h.2⟩

theorem reach_good {x y : State} (hx : Good x) (h : Reach x y) : Good y := by
  induction h with
  | refl => exact hx
  | step _ _ hd ih => exact good_step ih hd

lemma start_good : Good ⟨1000,441,481,194⟩ := by
  refine ⟨⟨by decide,by decide,by decide,by decide,21,2,0,by decide,by decide⟩,?_,?_⟩ <;>
    unfold Clean <;> decide

private lemma has_child (x : State) (h : Valid x) : ∃ d, Legal x d := by
  rcases choices (x.q%10) (Nat.mod_lt _ (by decide)) with ⟨a,b,_,ha,_,hA,_⟩ | ⟨_,h5,he⟩
  · exact ⟨a,ha,by rwa [total_mod h]⟩
  · exact ⟨5,h5,by rw [total_mod h,he]; decide⟩

theorem arbitrarily_long (x : State) (hx : Good x) (j : ℕ) :
    ∃ y, Reach x y ∧ Good y ∧ y.p = x.p*10^j := by
  induction j with
  | zero => exact ⟨x,.refl,hx,by simp⟩
  | succ j ih =>
    obtain ⟨y,hr,hy,he⟩ := ih
    obtain ⟨d,hd⟩ := has_child y hy.1
    exact ⟨extend y d,hr.step d hd,good_step hy hd,by change 10*y.p= _; rw [he,pow_succ]; ring⟩

/-- These are simultaneous square and fourth-power residues of an ordinary integer. -/
theorem actual_roots (x : State) (hx : Good x) : ∃ w : ℤ,
    w^2 % (x.p:ℤ)=(x.r:ℤ) ∧ w^4 % (x.p:ℤ)=(x.s:ℤ) := by
  obtain ⟨w,t,u,_,he⟩ := hx.1.2.2.2.2
  have q := congrArg (fun v : ℕ => (v:ℤ)) hx.1.2.2.2.1
  push_cast at q
  have hr : (x.r:ℤ) % (x.p:ℤ) = (x.r:ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx.2.1.2.1)
  have hs : (x.s:ℤ) % (x.p:ℤ) = (x.s:ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx.2.2.2.1)
  refine ⟨w,by rw [he,Int.add_mul_emod_self_left,hr],?_⟩
  rw [show w^4 = (w^2)^2 by ring,he,show ((x.r:ℤ)+x.p*u)^2=(x.r:ℤ)^2+(x.p:ℤ)*(2*x.r*u+x.p*u^2) by ring,
    Int.add_mul_emod_self_left,q,Int.add_mul_emod_self_left,hs]

end SquareDigits

theorem OMA.solution : OMA.R_oeis_a137051_R1.H1 := SquarePalette.sparse
