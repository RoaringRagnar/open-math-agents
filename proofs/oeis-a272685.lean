import OMAStatements.S_oeis_a272685

/-! A finite Chinese remainder construction isolates each eligible decimal suffix as the least one. -/

namespace LeastSuffix

theorem missed_square {F : Type*} [Field F] [Fintype F] [NeZero (2 : F)]
    {c : F} (hc : c ≠ 0) : ∃ x : F, ¬IsSquare (x^2+c) := by
  classical
  by_contra! allsq
  choose y hy using allsq
  let s (x : F) := y x - x
  have product (x : F) : s x*(y x+x)=c := by
    have := hy x
    unfold s
    linear_combination -this
  have nonzero (x : F) : s x ≠ 0 := by
    intro h
    exact hc (by simpa [h] using (product x).symm)
  have inj : Function.Injective s := by
    intro a b eq
    have h : s a*(y a+a)=s a*(y b+b) := by rw [product,eq,product]
    have e := mul_left_cancel₀ (nonzero a) h
    change y a-a=y b-b at eq
    have k : (2:F)*(a-b)=0 := by linear_combination e-eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (NeZero.ne _))
  obtain ⟨x,hx⟩ := (Finite.surjective_of_injective inj) 0
  exact nonzero x hx

end LeastSuffix

namespace LeastSuffix

/-- The scalar multiples of squares that occur as decimal place values are squares modulo p. -/
theorem good_prime (L : ℕ) : ∃ p : ℕ, p.Prime ∧ L < p ∧ 10 < p ∧ IsSquare (10 : ZMod p) := by
  let A := (L+11).factorial
  have pos : 0 < A := Nat.factorial_pos _
  let T := 10*A^2-1
  have positive : 0 < 10*A^2 := by positivity
  have big : 1 < T := by dsimp [T]; have := Nat.pow_pos pos (n:=2); omega
  obtain ⟨p,prime,dvd⟩ := Nat.exists_prime_and_dvd (by omega : T ≠ 1)
  have rel : T+1=10*A^2 := Nat.sub_add_cancel positive
  have high : L+11 < p := by
    by_contra! le
    have fac : p ∣ A := Nat.dvd_factorial prime.pos le
    have pd : p ∣ 10*A^2 := dvd_mul_of_dvd_right (fac.trans (dvd_pow_self A (by decide : 2 ≠ 0))) _
    rw [←rel] at pd
    exact prime.not_dvd_one ((Nat.dvd_add_iff_right dvd).mpr pd)
  have az : (T:ZMod p)=0 := (ZMod.natCast_eq_zero_iff T p).mpr dvd
  have e : (T:ZMod p)+1=10*(A:ZMod p)^2 := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using congrArg (fun v : ℕ => (v : ZMod p)) rel
  rw [az,zero_add] at e
  refine ⟨p,prime,by omega,by omega,10*A,?_⟩
  linear_combination 10*e

theorem avoid_quadratic {F : Type*} [Field F] [Fintype F] [NeZero (2:F)]
    (D E k t u h : F) (dn : D ≠ 0) (hn : h ≠ 0) (sq : h^2*D=E)
    (root : u^2=D+k) (apart : E*k ≠ D*t) :
    ∃ b : F, ¬ IsSquare (E*(D*b^2+2*u*b+1)+t) := by
  let c := t-h^2*k
  have cn : c ≠ 0 := by
    intro eq
    apply apart
    unfold c at eq
    rw [←sq]
    linear_combination -D*eq
  obtain ⟨x,hx⟩ := missed_square cn
  let b := (x/h-u)/D
  refine ⟨b,?_⟩
  have xx : h*(D*b+u)=x := by dsimp [b]; field_simp; ring
  have expand : E*(D*b^2+2*u*b+1)+t=x^2+c := by
    rw [←xx,←sq]
    unfold c
    linear_combination -h^2*root
  rwa [expand]

end LeastSuffix

namespace LeastSuffix

def candidatePrefix (d u b : ℕ) := 10^d*b^2+2*u*b+1
def suffixValue (d e u t b : ℕ) := 10^e*candidatePrefix d u b+t

theorem obstruction {d e k t u : ℕ} (root : u^2=10^d+k)
    (apart : 10^e*k ≠ 10^d*t) (M : ℕ) :
    ∃ p r : ℕ, p.Prime ∧ M < p ∧ ∀ b, b ≡ r [MOD p] → ¬IsSquare (suffixValue d e u t b) := by
  obtain ⟨p,prime,large,p10,square⟩ := good_prime (M+10^e*k+10^d*t)
  letI : Fact p.Prime := ⟨prime⟩
  have cast_ne (z : ℕ) (hz : 0 < z) (le : z < p) : (z : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hz le
  letI : NeZero (2:ZMod p) := ⟨by exact_mod_cast cast_ne 2 (by decide) (by omega)⟩
  obtain ⟨v,hv⟩ := square
  have ten : (10:ZMod p) ≠ 0 := by exact_mod_cast cast_ne 10 (by decide) p10
  have vn : v ≠ 0 := fun h => ten (by simpa [h] using hv)
  have sq (n : ℕ) : (v^n)^2=(10:ZMod p)^n := by
    rw [hv,←sq,←pow_mul,Nat.mul_comm,pow_mul]
  let h := v^e/v^d
  have ratio : h^2*(10:ZMod p)^d=(10:ZMod p)^e := by
    rw [←sq e,←sq d]
    dsimp [h]; field_simp
  have rz : (u:ZMod p)^2=(10:ZMod p)^d+k := by
    simpa using congrArg (fun a : ℕ => (a:ZMod p)) root
  have ne : (10:ZMod p)^e*k ≠ (10:ZMod p)^d*t := by
    intro eq
    apply apart
    have h : ((10^e*k:ℕ):ZMod p)=((10^d*t:ℕ):ZMod p) := by simpa using eq
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega)
  obtain ⟨r,hr⟩ := avoid_quadratic _ _ _ _ _ h (pow_ne_zero d ten)
    (div_ne_zero (pow_ne_zero _ vn) (pow_ne_zero _ vn)) ratio rz ne
  refine ⟨p,r.val,prime,by omega,?_⟩
  intro b hb hs
  have bc : (b:ZMod p)=r := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hb).trans (ZMod.natCast_zmod_val r)
  obtain ⟨z,hz⟩ := hs
  apply hr
  refine ⟨(z:ZMod p),?_⟩
  have eq := congrArg (fun a : ℕ => (a:ZMod p)) hz
  simpa [suffixValue,candidatePrefix,bc] using eq

end LeastSuffix

namespace LeastSuffix

/-- Select a congruence class that excludes all the finitely many unwanted suffixes. -/
theorem simultaneously (s : Finset ℕ) (bad : ℕ → ℕ → Prop)
    (localObstruction : ∀ t∈s, ∀ M : ℕ, ∃ p r : ℕ, p.Prime ∧ M < p ∧
      ∀ b, b ≡ r [MOD p] → ¬bad t b) :
    ∃ N R : ℕ, 0 < N ∧ ∀ t∈s, ∀ b, b ≡ R [MOD N] → ¬bad t b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simp⟩
  | @insert t s hx ih =>
    obtain ⟨N,R,pos,old⟩ := ih (fun t ht => localObstruction t (Finset.mem_insert_of_mem ht))
    obtain ⟨p,r,hp,le,fail⟩ := localObstruction t (Finset.mem_insert_self _ _) N
    have co := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos le)).symm
    let B := Nat.chineseRemainder co R r
    refine ⟨N*p,B,Nat.mul_pos pos hp.pos,?_⟩
    intro x hx b hb
    rcases Finset.mem_insert.mp hx with rfl | prior
    · exact fail b ((hb.of_dvd (dvd_mul_left p N)).trans B.prop.2)
    · exact old x prior b ((hb.of_dvd (dvd_mul_right N p)).trans B.prop.1)
end LeastSuffix

namespace LeastSuffix
open OMA.S_oeis_a272685

theorem two_val_sq {n : ℕ} (s : IsSquare n) : Even (n.factorization 2) := by
  obtain ⟨v,rfl⟩ := s
  rw [←pow_two,Nat.factorization_pow,Finsupp.smul_apply]
  exact ⟨v.factorization 2,by simp [two_mul]⟩

theorem apart_lengths {k t : ℕ} (hk : InA272684 k) (ht : InA272671 t) (lt : t < k) :
    10^(len t)*k ≠ 10^(len k)*t := by
  have kle := hk.1.1
  have tpos := ht.1
  let l := len k-len t
  have le : len t ≤ len k := by
    simpa [len,kle.ne',tpos.ne'] using (Nat.le_length_digits_le (b:=10) t k lt.le)
  have delta : len t+l=len k := Nat.add_sub_of_le le
  have power : 10^(len k) = 10^(len t)*10^l := by rw [←pow_add,delta]
  intro scaled
  rw [power,mul_assoc] at scaled
  have shift : k=10^l*t := Nat.eq_of_mul_eq_mul_left (by positivity) scaled
  have pos : 0 < l := by
    by_contra! zero
    have eq : l=0 := by omega
    simp_all
  have shiftCat : cat 1 k=10^l*(cat 1 t) := by
    simp only [cat,one_mul,power]
    calc
      10^(len t)*10^l+k = 10^(len t)*10^l+10^l*t := congrArg _ shift
      _ = _ := by ring
  have sq := two_val_sq hk.1.2
  rw [shiftCat,Nat.factorization_mul (by positivity) (by simp [cat]),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply] at sq
  have v10 : (10:ℕ).factorization 2=1 := by decide +kernel
  rw [v10] at sq
  have other := two_val_sq ht.2
  obtain ⟨a,ha⟩ := sq
  obtain ⟨b,hb⟩ := other
  simp only [nsmul_eq_mul,mul_one] at ha
  have parity (k v a b : ℕ) (h1 : k+v=a+a) (h2 : v=b+b) : k=2*(k/2) := by omega
  have ev : l=2*(l/2) := parity l _ a b ha hb
  apply hk.2
  refine ⟨l/2,t,by omega,ht,?_⟩
  calc
    k = 10^l*t := shift
    _ = (10^2)^(l/2)*t := by rw [←pow_mul,←ev]
    _ = 100^(l/2)*t := rfl

end LeastSuffix

namespace LeastSuffix
open OMA.S_oeis_a272685

theorem least_suffix (k : ℕ) (hk : InA272684 k) : ∃ m : ℕ, IsLeast (squareSuffixes m) k := by
  classical
  obtain ⟨u,hu⟩ := hk.1.2
  have root : u^2=10^(len k)+k := by simpa [cat,pow_two] using hu.symm
  let S := (Finset.range k).filter InA272671
  let bad := fun t b => IsSquare (suffixValue (len k) (len t) u t b)
  obtain ⟨N,B,_,avoid⟩ := simultaneously S bad (by
    intro t ht M
    obtain ⟨less,eligible⟩ := Finset.mem_filter.mp ht
    exact obstruction root (apart_lengths hk eligible (Finset.mem_range.mp less)) M)
  refine ⟨candidatePrefix (len k) u B,⟨hk.1,?_⟩,?_⟩
  · refine ⟨10^(len k)*B+u,?_⟩
    unfold cat candidatePrefix
    linear_combination -root
  · intro t ht
    by_contra! lt
    have present : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,ht.1⟩
    apply avoid t present B (Nat.ModEq.refl _)
    simpa only [bad,suffixValue,cat,mul_comm] using ht.2
end LeastSuffix

theorem OMA.solution : type_of% @OMA.S_oeis_a272685.main := LeastSuffix.least_suffix
