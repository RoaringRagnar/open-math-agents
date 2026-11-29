import OMAReductions.R_oeis_a192993_R1_H2_R1

namespace TripleSquareGap

private lemma even_jump (a y m r : ℕ) (hr : 0<r) (hrm : r < m^2)
    (h : y^2=a^2*m^2+r) : 4*a^2 < m^2 := by
  have lt : a*m<y := by
    by_contra! h'
    have hh := Nat.pow_le_pow_left h' 2
    rw [mul_pow] at hh
    omega
  have next := Nat.pow_le_pow_left (show a*m+1≤y by omega) 2
  have hm : 0 < m := by by_contra! hh; interval_cases m; simp at hrm
  have small : 2*a < m := by
    by_contra! fail
    have lower := Nat.mul_le_mul_right m fail
    nlinarith
  have sq_lt := Nat.pow_lt_pow_left small (by decide : (2:ℕ)≠0)
  nlinarith

/-- The first square in three nested square prefixes occupies at most as
many digits as the two intervening blocks together. -/
theorem first_square_bound (a y z b c B C : ℕ) (hB : 0<B) (ub : B<10^b)
    (hC : 0<C) (uc : C<10^c)
    (hy : y^2=a^2*10^b+B) (hz : z^2=y^2*10^c+C) : 4*a^2<10^(b+c) := by
  have jump (A Y j R : ℕ) (even : Even j) (hr : 0<R) (ur : R<10^j)
      (hh : Y^2=A^2*10^j+R) : 4*A^2<10^j := by
    obtain ⟨k,rfl⟩ := even
    rw [← two_mul, mul_comm 2 k, pow_mul] at ur hh ⊢
    exact even_jump _ _ _ _ hr ur hh
  by_cases eb : Even b
  · exact (jump _ _ _ _ eb hB ub hy).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases ec : Even c
  · have q := jump _ _ _ _ ec hC uc hz
    have pos : 0<10^b := by positivity
    have ay : a^2≤y^2 := by nlinarith [Nat.le_mul_of_pos_right (a^2) pos]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ay)
      (q.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have even : Even (b+c) := Nat.even_add.mpr (by simp [eb,ec])
  have id : z^2=a^2*10^(b+c)+(B*10^c+C) := by rw [hz,hy,pow_add]; ring
  apply jump _ _ _ _ even (by positivity) _ id
  rw [pow_add]
  have := Nat.mul_le_mul_right (10^c) (show B+1≤10^b by omega)
  nlinarith
end TripleSquareGap

namespace TripleSquareGap
/-- If t digits separate the outer two cuts, the number d of primitive
trailing digits satisfies 2^d < 320 * 10^t. -/
theorem length_limit (x z d t : ℕ) (hz : z^2 < 10^(d+t))
    (bounds : ∀ k : ℕ, 2*k+2≤d →
      if 5 ∣ x then 2^(2*k+1)*5^(k+1) ≤ 2*z else 5^(2*k+2) ≤ 2*z) :
    2^d < 320*10^t := by
  by_cases hd : d<2
  · have : 0<10^t := by positivity
    interval_cases d <;> simp <;> omega
  let k := d/2-1
  have low : 2*k+2≤d := by dsimp [k]; omega
  have high : d≤2*k+3 := by dsimp [k]; omega
  have h := bounds k low
  have sep : 10*20^k≤2*z := by
    split_ifs at h
    · convert h using 1
      rw [pow_succ,pow_succ,pow_mul,show 20=2^2*5 by decide,mul_pow]
      ring
    · have h' : 20^k≤25^k := Nat.pow_le_pow_left (by decide) _
      rw [pow_add,pow_mul] at h
      norm_num at h
      omega
  have a : 100*400^k ≤ 4*z^2 := by
    have s := Nat.pow_le_pow_left sep 2
    rw [mul_pow,mul_pow,← pow_mul,mul_comm k 2,pow_mul] at s
    norm_num at s
    exact s
  have b : z^2 < 1000*100^k*10^t := calc
    z^2 < 10^(d+t) := hz
    _ ≤ 10^(2*k+3+t) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_add,pow_add,pow_mul]; ring
  have small : 4^k<40*10^t := by
    by_contra! bad
    have lower := Nat.mul_le_mul_left (100*100^k) bad
    rw [show 400=100*4 by decide,mul_pow] at a
    have pos : 0<100^k := by positivity
    nlinarith only [lower,a,b]
  calc
    2^d ≤ 2^(2*k+3) := Nat.pow_le_pow_right (by decide) high
    _ = 8*4^k := by rw [pow_add,pow_mul]; ring
    _ < _ := by omega
end TripleSquareGap

namespace TripleSquareGap

/-- A positive divisor of 9*10^d has only these three prime factors. -/
private lemma factor_list (d A : ℕ) (h : A ∣ 9*10^d) :
    ∃ i≤2, ∃ j≤d, ∃ k≤d, A=3^i*2^j*5^k := by
  rw [show 10=2*5 by decide,mul_pow] at h
  obtain ⟨m,n,hm,hn,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨r,s,hr,hs,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hn
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3) (m:=2)).mp hm
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hr
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hs
  exact ⟨i,hi,j,hj,k,hk,by ring⟩

private def valid (d i j k : ℕ) : Bool := Id.run do
  let P := 10^d
  let A := 3^i*2^j*5^k
  let B := 9*P/A
  let v := (B-A)/2
  let w := 69*P+v^2
  return decide (j≤d ∧ k≤d ∧ A<B ∧ (B-A)%2=0 ∧
    v%10≠0 ∧ v^2<P ∧ (∃ a : Fin 13, (a:ℕ)^2%13=w%13) ∧
    (∃ a : Fin 29, (a:ℕ)^2%29=w%29))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma finite_test : ∀ d : Fin 15, ∀ i : Fin 3, ∀ j k : Fin 15,
    valid d i j k = false := by decide

/-- No normalized tail extends the three nested square prefixes 1, 16, 169
to three splits. The finite certificate enumerates divisors, not all tails. -/
theorem no_169 (v u w d : ℕ) (hv : 0<v) (primitive : ¬10 ∣ v)
    (hd : (Nat.digits 10 (v^2)).length=d) (hu : u^2=9*10^d+v^2)
    (hw : w^2=69*10^d+v^2)
    (bound : ∀ k : ℕ, 2*k+2 ≤ d →
      if 5 ∣ v then 2^(2*k+1)*5^(k+1)≤2*w else 5^(2*k+2)≤2*w) : False := by
  have power : 0<10^d := by positivity
  have vu : v<u := by by_contra! h; have := Nat.pow_le_pow_left h 2; omega
  have uw : u<w := by by_contra! h; have := Nat.pow_le_pow_left h 2; omega
  have vv : v^2<10^d := (Nat.digits_length_le_iff (by decide) _).mp hd.le
  have wz : w^2<10^(d+2) := by rw [pow_add]; norm_num; omega
  have limit := length_limit v w d 2 wz bound
  have short : d<15 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0<2) h
    norm_num at hh limit
    omega
  have identity : (u-v)*(u+v)=9*10^d := by
    have pos := Nat.sub_add_cancel vu.le
    nlinarith [congrArg (fun m : ℕ => m*m) pos]
  have ad : u-v ∣ 9*10^d := by rw [← identity]; exact dvd_mul_right _ _
  obtain ⟨i,hi,j,hj,k,hk,he⟩ := factor_list d _ ad
  have quotient : 9*10^d/(3^i*2^j*5^k)=u+v := by
    rw [← he,← identity,Nat.mul_div_cancel_left _ (by omega)]
  have delta : (u+v)-(3^i*2^j*5^k)=2*v := by omega
  have test := finite_test ⟨d,short⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
  have vmod : v%10≠0 := by omega
  have sqmod (p : ℕ) (hp : 0<p) : ∃ a : Fin p, (a:ℕ)^2%p=w^2%p := by
    exact ⟨⟨w%p,Nat.mod_lt _ hp⟩,(Nat.pow_mod w 2 p).symm⟩
  have gapPos : 3^i*2^j*5^k<u+v := by omega
  simp [valid,quotient,delta,← hw,vmod,hj,hk,vv,gapPos,sqmod 13 (by decide),sqmod 29 (by decide)] at test

end TripleSquareGap
namespace TripleSquareGap

private lemma prefix_table : ∀ a : Fin 5, ∀ y : Fin 14, ∀ z : Fin 42,
    0<(a:ℕ) → (y:ℕ)^2/10=(a:ℕ)^2 → (z:ℕ)^2/10=(y:ℕ)^2 →
    (y:ℕ)^2%10≠0 → (z:ℕ)^2%10≠0 →
    (a:ℕ)=1 ∧ (y:ℕ)=4 ∧ (z:ℕ)=13 := by decide

/-- The only three positive nested square prefixes ending at three consecutive
decimal positions and followed at each cut by a nonzero digit are 1, 16 and 169. -/
theorem consecutive_prefixes (a y z B C : ℕ) (ha : 0<a) (hB : 0<B) (ub : B<10)
    (hC : 0<C) (uc : C<10) (hy : y^2=a^2*10+B) (hz : z^2=y^2*10+C) :
    a=1 ∧ B=6 ∧ C=9 := by
  have small := first_square_bound a y z 1 1 B C hB ub hC uc hy hz
  norm_num at small
  have aa : a<5 := by nlinarith
  have yy : y<14 := by nlinarith
  have zz : z<42 := by nlinarith
  have p := prefix_table ⟨a,aa⟩ ⟨y,yy⟩ ⟨z,zz⟩ ha (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  change a=1 ∧ y=4 ∧ z=13 at p
  obtain ⟨rfl,rfl,rfl⟩ := p
  norm_num at hy hz
  omega
end TripleSquareGap

namespace TripleSquareGap
/- Removing one digit from a suffix transfers that digit to the prefix. -/
private lemma move_digit (a b x y P : ℕ) (_hP : 0<P) (hxy : x^2<y^2)
    (hy : y^2 < 10*P) (equal : b^2*P+x^2 = a^2*(10*P)+y^2) :
    ∃ C : ℕ, 0<C ∧ C<10 ∧ b^2=a^2*10+C ∧ y^2=C*P+x^2 := by
  have growing : a^2*10<b^2 := by
    by_contra! not_lt
    have hh := Nat.mul_le_mul_right P not_lt
    nlinarith only [hh,equal,hxy]
  let C := b^2-a^2*10
  have transfer : a^2*10+C=b^2 := by dsimp [C]; omega
  have tail : y^2=C*P+x^2 := by
    nlinarith only [equal,congrArg (fun m : ℕ => m*P) transfer]
  have small : C<10 := by
    by_contra! h
    have := Nat.mul_le_mul_right P h
    omega
  exact ⟨C,by omega,small,transfer.symm,tail⟩
end TripleSquareGap

theorem OMA.solution : OMA.R_oeis_a192993_R1_H2_R1.H1 := by
  intro N x y z sx sy sz xy yz primitive bound hdy hdz
  obtain ⟨hx,c,hc,sc⟩ := sx
  obtain ⟨_,b,_,sb⟩ := sy
  obtain ⟨_,a,ha,sa⟩ := sz
  let d := (Nat.digits 10 (x^2)).length
  let P := 10^d
  have hP : 0<P := by dsimp [P]; positivity
  have pY : 10^(Nat.digits 10 (y^2)).length=10*P := by rw [hdy,pow_succ']
  have pZ : 10^(Nat.digits 10 (z^2)).length=10*(10*P) := by rw [hdz,pow_succ',pow_succ']
  have yl : y^2<10*P := by
    rw [← pY]; exact (Nat.digits_length_le_iff (by decide) _).mp le_rfl
  have zl : z^2<10*(10*P) := by
    rw [← pZ]; exact (Nat.digits_length_le_iff (by decide) _).mp le_rfl
  rw [pY] at sb
  rw [pZ] at sa
  obtain ⟨C,hC,uc,cc,yy⟩ := TripleSquareGap.move_digit b c x y P hP
    (Nat.pow_lt_pow_left xy (by decide)) yl (sc.trans sb.symm)
  obtain ⟨B,hB,ub,bb,zz⟩ := TripleSquareGap.move_digit a b y z (10*P) (by positivity)
    (Nat.pow_lt_pow_left yz (by decide)) zl (sb.trans sa.symm)
  obtain ⟨_,rfl,rfl⟩ := TripleSquareGap.consecutive_prefixes a b c B C ha hB ub hC uc bb cc
  apply TripleSquareGap.no_169 x y z d hx primitive rfl yy _ bound
  calc
    z^2 = 6*(10*P)+(9*P+x^2) := by rw [zz,yy]
    _ = 69*10^d+x^2 := by unfold P; ring
