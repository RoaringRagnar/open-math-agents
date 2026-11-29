import OMAReductions.R_oeis_a379603_R1_H3_R1
namespace OddSquareMaximum
open OMA.S_oeis_a379603 OMA.R_oeis_a379603_R1

private lemma headroom (n k : ℕ) (hn : 5≤n)
    (h : k < 10^(2*n+1)-(10*evenValue n+6)) : 3*k+11≤50*10^n := by
  let B := 10^n
  have M : 10^(2*n+1)=10*B^2 := by dsimp [B]; rw [pow_succ',mul_comm 2 n,pow_mul]
  have e : 100^n=B^2 := by dsimp [B]; rw [←pow_mul,mul_comm, pow_mul]; rfl
  obtain ⟨m,hm⟩ := three_dvd_five_pow_add_one n
  change 5*B+1=3*m at hm
  have hB : 100000≤B := Nat.pow_le_pow_right (by decide : 0<10) hn
  have pos : m≤B^2 := by nlinarith only [hm,hB,Nat.mul_le_mul hB hB]
  unfold evenValue at h
  rw [e,M,hm,Nat.mul_div_cancel_left _ (by decide)] at h
  change 3*k+11≤50*B
  omega

end OddSquareMaximum


private lemma small_low (n x : ℕ) (h : ∀ i : ℕ, x/10^i%10≤3) :
    3*(x%10^n)<10^n := by
  induction n generalizing x with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hh := ih (x/10) (by
      intro i; rw [Nat.div_div_eq_div_mul,←pow_succ']; exact h (i+1))
    have last := h 0
    simp at last
    have dec : x % 10^(n+1) = x%10 + 10*((x/10)%10^n) := by
      rw [pow_succ',Nat.mod_mul]
    rw [dec,pow_succ']; omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma menu_table : ∀ a : Fin 34, ∀ q : Fin 28, ∀ b : Fin 100,
    (a:ℕ)%10≤3 → 6≤(b:ℕ)%10 → 6≤(b:ℕ)/10 →
    10*(3*(a:ℕ))^2 < 36*(100*(q:ℕ)+(b:ℕ)+1) →
    36000000*(100*(q:ℕ)+(b:ℕ)) ≤ 10*(1000*(3*(a:ℕ)+1)+1)^2 →
    (q:ℕ) ∈ ({2,3,22,25,27}:Finset ℕ) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a379603_R1_H3_R1.H1 := by
  intro n k hn hk bound low high
  let B := 10^n
  let T := 10^(2*n-1)
  let M := 10^(2*n+1)
  let q := k^2/M
  let R := k^2%M
  let C := 2*k-q-1
  let a := C/B
  let b := R/T
  change q ∈ _
  change ∀ i : ℕ, C/10^i%10≤3 at high
  have hB : 100000≤B := Nat.pow_le_pow_right (n:=10) (by decide) hn
  have ht : 0<T := by dsimp [T]; positivity
  have mEq : M=10*B^2 := by dsimp [M,B]; rw [pow_succ',mul_comm 2 n,pow_mul]
  have tEq : 10*T=B^2 := by
    dsimp [T,B]; rw [← pow_succ',show 2*n-1+1=2*n by omega,mul_comm 2 n,pow_mul]
  have mT : M=100*T := by rw [mEq,← tEq]; ring
  have upper := OddSquareMaximum.headroom n k hn bound
  change 3*k+11≤50*B at upper
  have qBound : q<28 := by
    apply (Nat.div_lt_iff_lt_mul (by dsimp [M]; positivity)).mpr
    rw [mEq]
    have hh := Nat.mul_le_mul (show 3*k≤50*B by omega) (show 3*k≤50*B by omega)
    nlinarith only [hh,Nat.mul_le_mul hB hB]
  have qk : q<k := by
    apply (Nat.div_lt_iff_lt_mul (by dsimp [M]; positivity)).mpr
    have h : k<M := by rw [mEq]; nlinarith only [upper,hB,Nat.mul_le_mul hB hB]
    simpa [sq] using Nat.mul_lt_mul_of_pos_left h hk
  have ce : C+q+1=2*k := by dsimp [C]; omega
  have head := Nat.div_add_mod C B
  change B*a+C%B=C at head
  have small := small_low n C high
  change 3*(C%B)<B at small
  have maxA : a<34 := by
    by_contra! h
    have := Nat.mul_le_mul_left B h
    nlinarith only [this,head,ce,upper,Nat.zero_le (C%B),Nat.zero_le q]
  have da : a%10≤3 := high n
  have rem := Nat.div_add_mod (k^2) M
  change M*q+R=k^2 at rem
  have rr : R<M := Nat.mod_lt _ (by dsimp [M]; positivity)
  have bb : b<100 := (Nat.div_lt_iff_lt_mul ht).mpr (by rwa [←mT])
  have bot := low (2*n-1) (by omega)
  change 6≤b%10 at bot
  have top := low (2*n) (by omega)
  have big : 10^(2*n)=T*10 := by dsimp [T]; rw [←pow_succ,show 2*n-1+1=2*n by omega]
  change 6≤R/10^(2*n)%10 at top
  rw [big,←Nat.div_div_eq_div_mul] at top
  change 6≤b/10%10 at top
  rw [Nat.mod_eq_of_lt (by omega : b/10<10)] at top
  have bl := Nat.div_mul_le_self R T
  change b*T≤R at bl
  have bu : R<(b+1)*T := by simpa [b,mul_comm] using Nat.lt_mul_div_succ R ht
  have remL : T*(100*q+b)≤k^2 := by rw [mT] at rem; nlinarith only [rem,bl]
  have remU : k^2<T*(100*q+b+1) := by rw [mT] at rem; nlinarith only [rem,bu]
  have L : 3*a*B ≤ 6*k := by nlinarith only [head,ce,Nat.zero_le (C%B),Nat.zero_le q]
  have U : 1000*(6*k)≤(1000*(3*a+1)+1)*B := by
    nlinarith only [head,ce,small,qBound,hB]
  have lo : 10*(3*a)^2<36*(100*q+b+1) := by
    by_contra! bad
    have left := Nat.mul_le_mul L L
    have right := Nat.mul_le_mul_right T bad
    nlinarith only [left,remU,right,congrArg (fun v : ℕ => v*(3*a)^2) tEq]
  have hi : 36000000*(100*q+b)≤10*(1000*(3*a+1)+1)^2 := by
    by_contra! bad
    have left := Nat.mul_le_mul U U
    have right := Nat.mul_lt_mul_of_pos_right bad ht
    nlinarith only [left,remL,right,congrArg (fun v : ℕ => v*(1000*(3*a+1)+1)^2) tEq]
  exact menu_table ⟨a,maxA⟩ ⟨q,qBound⟩ ⟨b,bb⟩ da bot top lo hi
