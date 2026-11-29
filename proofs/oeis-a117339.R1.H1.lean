import OMAReductions.R_oeis_a117339_R1

namespace LargestFactorOrbit
open OMA.S_oeis_a117339

private lemma lastD (l : List ℕ) (h : l≠[]) : l.getLastD 1=l.getLast h := by
  cases l with
  | nil => contradiction
  | cons x xs => rfl

private lemma composite (n : ℕ) (hn : 2 ≤ n) (hc : ¬n.Prime) :
    0 < reduceSum n ∧ 2*reduceSum n ≤ n := by
  have ne := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
  let p := n.primeFactorsList.getLast ne
  have mem : p ∈ n.primeFactorsList := List.getLast_mem ne
  have hp := (Nat.prime_of_mem_primeFactorsList mem).two_le
  have hd := Nat.dvd_of_mem_primeFactorsList mem
  have he : reduceSum n = n/p := by
    change (if n.Prime then n else n/n.primeFactorsList.getLastD 1) = n/n.primeFactorsList.getLast ne
    rw [if_neg hc,lastD _ ne]
  rw [he]
  constructor
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  · have h := Nat.mul_le_mul_right (n/p) hp
    rwa [Nat.mul_comm p _,Nat.div_mul_cancel hd] at h

private lemma fixedPower (a : ℕ) (ha : 0 < a) (hc : ¬(a+a).Prime)
    (he : reduceSum (a+a)=a) : ∃ e : ℕ, 0 < e ∧ a=2^e := by
  let n := a+a
  have hn : 2 ≤ n := by dsimp [n]; omega
  have ne := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
  let p := n.primeFactorsList.getLast ne
  have mem : p ∈ n.primeFactorsList := List.getLast_mem ne
  have hd := Nat.dvd_of_mem_primeFactorsList mem
  have hdiv : n/p=a := by
    change (if n.Prime then n else n/n.primeFactorsList.getLastD 1) = a at he
    rw [if_neg hc,lastD _ ne] at he
    exact he
  have hp : p=2 := by
    have eq := Nat.div_mul_cancel hd
    rw [hdiv] at eq
    change a*p=a+a at eq
    exact Nat.eq_of_mul_eq_mul_left ha (by simpa [Nat.mul_two] using eq)
  have allTwo (q : ℕ) (hq : q ∈ n.primeFactorsList) : q=2 := by
    have hle : q≤p := (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList n)).rel_getLast hq
    have := (Nat.prime_of_mem_primeFactorsList hq).two_le
    omega
  have rep : n.primeFactorsList = List.replicate n.primeFactorsList.length 2 :=
    List.eq_replicate_iff.mpr ⟨rfl,allTwo⟩
  have hpow := Nat.prod_primeFactorsList (show n≠0 by omega)
  rw [rep,List.prod_replicate] at hpow
  obtain ⟨e,ee⟩ : ∃ e, n.primeFactorsList.length=e+1 :=
    ⟨n.primeFactorsList.length-1,by have := List.length_pos_iff.mpr ne; omega⟩
  rw [ee,pow_succ] at hpow
  change 2^e*2=a+a at hpow
  have hz : a ≠ 1 := by rintro rfl; exact hc (by decide)
  have epos : 0 < e := by
    cases e with
    | zero => norm_num at hpow; omega
    | succ e => omega
  exact ⟨e,epos,by omega⟩

private def Good (x y : ℕ) : Prop :=
  (x=y ∧ reduceSum (x+y)=x ∧ ∃ e : ℕ, 0<e ∧ x=2^e) ∨ (0<x ∧ x<y ∧ y.Prime)

private lemma enter (M a b : ℕ) (hm : max a b = M) (ha : 0<a) (hb : 0<b) :
    ∃ i : ℕ, i ≤ 2*M ∧ Good (term a b i) (term a b (i+1)) := by
  induction M using Nat.strong_induction_on generalizing a b with
  | h M ih =>
    have am : a ≤ M := hm ▸ le_max_left _ _
    have bm : b ≤ M := hm ▸ le_max_right _ _
    by_cases prime : (a+b).Prime
    · exact ⟨1,by omega,Or.inr ⟨hb,by simpa [term,reduceSum,prime] using (show b<a+b by omega),
        by simpa [term,reduceSum,prime] using prime⟩⟩
    let c := reduceSum (a+b)
    have cs := composite (a+b) (by omega) prime
    change 0<c ∧ 2*c≤a+b at cs
    by_cases fixed : a=b ∧ c=a
    · obtain ⟨rfl,hc⟩ := fixed
      exact ⟨0,by omega,Or.inl ⟨rfl,hc,fixedPower _ ha prime hc⟩⟩
    have cm : c < M := by omega
    by_cases second : (b+c).Prime
    · have hstep : reduceSum (b+c)=b+c := by simp [reduceSum,second]
      refine ⟨2,by omega,Or.inr ?_⟩
      change 0<c ∧ c<reduceSum (b+c) ∧ (reduceSum (b+c)).Prime
      rw [hstep]
      exact ⟨cs.1,by omega,second⟩
    let d := reduceSum (b+c)
    have ds := composite (b+c) (by omega) second
    change 0<d ∧ 2*d≤b+c at ds
    have dm : d<M := by omega
    obtain ⟨i,hi,good⟩ := ih (max c d) (max_lt cm dm) c d rfl cs.1 ds.1
    refine ⟨2+i,by have := max_lt cm dm; omega,?_⟩
    change Good (term (term a b 2) (term a b 3) i) (term (term a b 2) (term a b 3) (i+1)) at good
    simpa only [OMA.R_oeis_a117339_R1.shift, Nat.add_assoc] using good
end LargestFactorOrbit

theorem OMA.solution : OMA.R_oeis_a117339_R1.H1 := by
  intro a b ha hb
  exact LargestFactorOrbit.enter (max a b) a b rfl ha hb
