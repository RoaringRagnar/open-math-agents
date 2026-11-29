import OMAReductions.R_mo_94765_R1_H2_R1

namespace CarryPair
open OMA.R_mo_94765_R1_H2_R1
open OMA.R_mo_94765_R1 (ds_split ds_block ds_complement ds_small)
open OMA.S_mo_94765

private lemma carry_free (x d : ℕ) (h : x%10+d < 10) :
    digitSum (x+d) = digitSum x+d := by
  rw [ds_split (x+d), ds_split x, show (x+d)/10 = x/10 by omega]
  omega

private lemma extremal (k w b u v e : ℕ) (hk : 0 < k)
    (hb : 10^k ≤ b) (hb' : b < 10^k*10) (htail : b%10+b/10^k < 10)
    (he : 0 < e) (he10 : e%10 ≠ 0) (heq : e/10^w ≤ b/10^k)
    (hu : 0 < u) (hv : 0 < v) (hs : u+v = 10^w) (hle : 10^w ≤ 10^k)
    (hbnd : u*b+e = 10^w*10^k) : (∃ w u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = 10^w ∧ 10^w ≤ 10^k ∧
    digitSum (u*b) + digitSum (v*b) = digitSum b + 9*(k+w)) := by
  refine ⟨w,u,v,hu,hv,hs,hle,?_⟩
  let P := 10^k
  let A := 10^w
  let d := b/P
  let r := b%P
  let q := e/A
  let z := e%A
  have hp : 0 < P := by positivity
  have hA : 0 < A := by positivity
  have hd0 : 0 < d := (Nat.div_pos hb hp)
  have hd : d < 10 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [P,Nat.mul_comm] using hb')
  have hbval : r+P*d=b := Nat.mod_add_div _ _
  have heval : z+A*q=e := Nat.mod_add_div _ _
  have hr := Nat.mod_lt b hp
  have hz := Nat.mod_lt e hA
  have hp10 : P % 10 = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=k) (by omega)
    simp [P,pow_succ]
  have hprev : b-P = P*(d-1)+r := by
    have h' : d-1+1=d := by omega
    have := congrArg (P * ·) h'
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hdigit : digitSum b = digitSum (b-P)+1 := by
    have hleft := ds_block k d r hr
    rw [show 10^k*d+r=b by change P*d+r=b; omega, ds_small d hd] at hleft
    rw [hprev, ds_block k (d-1) r hr, ds_small (d-1) (by omega)]
    omega
  have hlast : (b-P)%10=b%10 := by omega
  have hqcarry : (b-P)%10+q < 10 := by
    change q ≤ d at heq
    change b%10+d < 10 at htail
    omega
  have eqV : v*b = A*((b-P)+q)+z := by
    change u*b+e = A*P at hbnd
    have hdiff : b-P+P=b := Nat.sub_add_cancel hb
    have htotal : u*b+v*b=A*b := by rw [← Nat.add_mul,hs]
    nlinarith only [htotal, hbnd, heval, congrArg (A * ·) hdiff]
  have hvdigit : digitSum (v*b) = digitSum (b-P)+digitSum e := by
    rw [eqV, ds_block w _ _ hz, carry_free _ _ hqcarry]
    conv_rhs => rw [show e = A*q+z by omega, ds_block w _ _ hz,
      ds_small q (by change q ≤ d at heq; omega)]
    omega
  have htot : u*b+e=10^(k+w) := by simpa [pow_add,Nat.mul_comm] using hbnd
  have hcomp := ds_complement (k+w) (e-1) (by omega)
  rw [show 10^(k+w)-1-(e-1)=u*b by omega] at hcomp
  have hsucc := carry_free (e-1) 1 (by omega)
  rw [show e-1+1=e by omega] at hsucc
  omega

private theorem family : H1 := by
  intro k b hk hb hb' _ htail hc
  let P := 10^k
  have hp : 0 < P := by positivity
  have hp10 : 10 ≤ P := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hb0 : 0 < b := by change P ≤ b at hb; omega
  let t := (P*P-1)/b
  have hsq : b ≤ P*P-1 := by
    change b < P*10 at hb'
    nlinarith only [hb',Nat.mul_le_mul_left P hp10, Nat.sub_add_cancel (show 1 ≤ P*P from Nat.mul_pos hp hp)]
  have ht : 0 < t := Nat.div_pos hsq hb0
  have htlow : t*b < P*P := by
    have := Nat.div_mul_le_self (P*P-1) b
    dsimp [t]
    omega
  have htg : P*P ≤ t*b+b := by
    have := Nat.mod_add_div (P*P-1) b
    have := Nat.mod_lt (P*P-1) hb0
    dsimp [t]; rw [Nat.mul_comm _ b]; omega
  have htP : t < P := by
    by_contra! h
    exact (not_le_of_gt htlow) (Nat.mul_le_mul h hb)
  obtain ⟨j,u,hunit,htu⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 10 (by decide)
  have hu : 0 < u := by by_contra! h; simp [show u=0 by omega] at htu; omega
  have hj : j < k := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) h
    have := Nat.mul_le_mul_left (10^j) hu
    change t < 10^k at htP
    omega
  let w := k-j
  let A := 10^w
  let J := 10^j
  have hw : 0 < w := by dsimp [w]; omega
  have hJ : 0 < J := by positivity
  have hfac : J*A=P := by
    dsimp [J,A,w,P]
    rw [← pow_add, show j+(k-j)=k by omega]
  have huA : u < A := by
    apply (Nat.mul_lt_mul_left hJ).mp
    change 10^j*u < J*A
    rwa [← htu,hfac]
  have hscaled : u*b < A*P := by
    apply (Nat.mul_lt_mul_left hJ).mp
    simpa only [← Nat.mul_assoc, hfac, show J*u=t from htu.symm] using htlow
  let e := A*P-u*b
  have he : 0 < e := Nat.sub_pos_of_lt hscaled
  have hbe : u*b+e=A*P := by dsimp [e]; omega
  have he10 : e%10 ≠ 0 := by
    have h0 : A%10=0 := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (n:=w) (by omega)
      simp [A,hi,pow_succ]
    have hnot : ¬ 10 ∣ u*b := fun h => hunit (hc.symm.dvd_mul_right.mp h)
    have hdec : (A*P)%10=0 := by simp [Nat.mul_mod,h0]
    omega
  have heJ : J*e ≤ b := by
    have h := congrArg (J * ·) hbe
    simp only [Nat.mul_add, ← Nat.mul_assoc, hfac, show J*u=t from htu.symm] at h
    omega
  have hq : e/A ≤ b/P := by
    have hA : 0 < A := by positivity
    apply (Nat.le_div_iff_mul_le hp).2
    have h := Nat.mul_le_mul_left J (Nat.div_mul_le_self e A)
    calc
      e / A * P = J * (e / A * A) := by rw [← hfac]; ring
      _ ≤ J*e := h
      _ ≤ b := heJ
  exact extremal k w b u (A-u) e hk hb hb' htail he he10 hq hu (Nat.sub_pos_of_lt huA)
    (by change u+(A-u)=A; omega)
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by dsimp [w]; omega)) hbe

end CarryPair

theorem OMA.solution : OMA.R_mo_94765_R1_H2_R1.H1 := CarryPair.family
