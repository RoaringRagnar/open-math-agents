import OMAReductions.R_oeis_a192993_R1

namespace TripleSquareGap

private lemma half_power {p : ℤ} (hp : Prime p) (k : ℕ) (a b : ℤ)
    (h : p^(2*k) ∣ a*b) : p^k ∣ a ∨ p^k ∣ b := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    by_cases ha : p ∣ a
    · by_cases hb : p ∣ b
      · obtain ⟨u,rfl⟩ := ha
        obtain ⟨v,rfl⟩ := hb
        have exp : 2*(k+1)=2+2*k := by omega
        rw [exp,pow_add,show p*u*(p*v)=p^2*(u*v) by ring] at h
        have h' := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp h
        rcases ih u v h' with g|g
        · exact Or.inl (by simpa [pow_succ',mul_assoc] using mul_dvd_mul_left p g)
        · exact Or.inr (by simpa [pow_succ',mul_assoc] using mul_dvd_mul_left p g)
      · exact Or.inl ((pow_dvd_pow p (by omega : k+1≤2*(k+1))).trans
          (hp.pow_dvd_of_dvd_mul_right _ hb h))
    · exact Or.inr ((pow_dvd_pow p (by omega : k+1≤2*(k+1))).trans
        (hp.pow_dvd_of_dvd_mul_left _ ha h))

private lemma five_sign (k : ℕ) (x y : ℤ) (hx : ¬5 ∣ x)
    (h : (5:ℤ)^k ∣ y^2-x^2) : (5:ℤ)^k ∣ y-x ∨ (5:ℤ)^k ∣ y+x := by
  rw [show y^2-x^2=(y-x)*(y+x) by ring] at h
  have hp : Prime (5:ℤ) := by norm_num
  by_cases hm : (5:ℤ) ∣ y-x
  · have hn : ¬(5:ℤ) ∣ y+x := by omega
    exact Or.inl (hp.pow_dvd_of_dvd_mul_right k hn h)
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left k hm h)

private lemma two_sign (k : ℕ) (x y : ℤ) (hx : ¬2 ∣ x)
    (h : (2:ℤ)^(k+1) ∣ y^2-x^2) : (2:ℤ)^k ∣ y-x ∨ (2:ℤ)^k ∣ y+x := by
  rw [show y^2-x^2=(y-x)*(y+x) by ring] at h
  have hp : Prime (2:ℤ) := by norm_num
  by_cases hm : (2:ℤ) ∣ y-x
  · have cut (u v : ℤ) (hu : ¬2 ∣ u) (hh : (2:ℤ)^(k+1) ∣ 2*(u*v)) : (2:ℤ)^k ∣ v := by
      rw [pow_succ'] at hh
      exact hp.pow_dvd_of_dvd_mul_left k hu ((mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp hh)
    obtain ⟨m,hm'⟩ := hm
    by_cases m_even : 2 ∣ m
    · have hs : y+x=2*(m+x) := by omega
      have ho : ¬2 ∣ m+x := by omega
      apply Or.inl
      apply cut (m+x) (y-x) ho
      rwa [hs,show (y-x)*(2*(m+x))=2*((m+x)*(y-x)) by ring] at h
    · apply Or.inr
      apply cut m (y+x) m_even
      rwa [hm',mul_assoc] at h
  · exact Or.inr ((pow_dvd_pow (2:ℤ) k.le_succ).trans
        (hp.pow_dvd_of_dvd_mul_left _ hm h))


private lemma gap (M a b Z : ℤ) (hne : a ≠ b) (ha : -Z≤a ∧ a≤Z)
    (hb : -Z≤b ∧ b≤Z) (h : M ∣ b-a) : M≤2*Z := by
  by_cases hh : a<b
  · have := Int.le_of_dvd (by omega : 0<b-a) h
    omega
  · have hd : M ∣ a-b := by simpa using (dvd_neg.mpr h : M ∣ -(b-a))
    have := Int.le_of_dvd (by omega : 0<a-b) hd
    omega

private lemma orient (M x y : ℤ) (h : M ∣ y-x ∨ M ∣ y+x) :
    ∃ u : ℤ, (u=y ∨ u= -y) ∧ M ∣ u-x := by
  rcases h with h|h
  · exact ⟨y,Or.inl rfl,h⟩
  · exact ⟨-y,Or.inr rfl,by rw [show -y-x= -(y+x) by ring]; exact dvd_neg.mpr h⟩

private lemma two_classes (M K x y z : ℤ) (hx : 0<x) (hxy : x<y) (hyz : y<z)
    (cop : IsCoprime M K)
    (ym : M ∣ y-x ∨ M ∣ y+x) (zm : M ∣ z-x ∨ M ∣ z+x)
    (yk : K ∣ y-x ∨ K ∣ y+x) (zk : K ∣ z-x ∨ K ∣ z+x) : M*K ≤ 2*z := by
  obtain ⟨u,hu,hum⟩ := orient M x y ym
  obtain ⟨v,hv,hvm⟩ := orient M x z zm
  have flip (s r : ℤ) (hs : s=r ∨ s= -r) (h : K ∣ r-x ∨ K ∣ r+x) :
      K ∣ s-x ∨ K ∣ s+x := by
    rcases hs with rfl|rfl
    · exact h
    · rcases h with h|h
      · right
        rw [show -r+x= -(r-x) by ring]; exact dvd_neg.mpr h
      · left
        rw [show -r-x= -(r+x) by ring]; exact dvd_neg.mpr h
  have uk := flip u y hu yk
  have vk := flip v z hv zk
  rcases uk with uk|uk
  · exact gap _ x u z (by omega) (by omega) (by omega) (cop.mul_dvd hum uk)
  rcases vk with vk|vk
  · exact gap _ x v z (by omega) (by omega) (by omega) (cop.mul_dvd hvm vk)
  have hm : M ∣ v-u := by rw [show v-u=(v-x)-(u-x) by ring]; exact dvd_sub hvm hum
  have hk : K ∣ v-u := by rw [show v-u=(v+x)-(u+x) by ring]; exact dvd_sub vk uk
  exact gap _ u v z (by omega) (by omega) (by omega) (cop.mul_dvd hm hk)

/-- Three distinct positive square roots whose squares have the same final
2k+2 digits cannot all be small when the first root is odd. -/
theorem odd_gap (k : ℕ) (x y z : ℤ) (hx : 0<x) (hxy : x<y) (hyz : y<z)
    (odd : ¬2 ∣ x) (h : (10:ℤ)^(2*k+2) ∣ y^2-x^2)
    (g : (10:ℤ)^(2*k+2) ∣ z^2-x^2) : (2:ℤ)^(2*k+1)*5^(k+1) ≤ 2*z := by
  have tw : (2:ℤ)^(2*k+2) ∣ 10^(2*k+2) := pow_dvd_pow_of_dvd (by decide) _
  have fi : (5:ℤ)^(2*k+2) ∣ 10^(2*k+2) := pow_dvd_pow_of_dvd (by decide) _
  have half (u : ℤ) (h' : (10:ℤ)^(2*k+2) ∣ u^2-x^2) :
      (5:ℤ)^(k+1) ∣ u-x ∨ (5:ℤ)^(k+1) ∣ u+x := by
    apply half_power (by norm_num : Prime (5:ℤ))
    rw [show 2*(k+1)=2*k+2 by omega,show (u-x)*(u+x)=u^2-x^2 by ring]; exact fi.trans h'
  have cop : IsCoprime (2:ℤ) 5 := ⟨-2,1,by decide⟩
  exact two_classes _ _ _ _ _ hx hxy hyz cop.pow (two_sign _ _ _ odd (tw.trans h))
    (two_sign _ _ _ odd (tw.trans g)) (half _ h) (half _ g)

/-- If five does not divide the first root, two distinct roots already force a gap. -/
theorem unit_five_gap (d : ℕ) (x y : ℤ) (hx : 0<x) (hxy : x<y)
    (unit : ¬5 ∣ x) (h : (10:ℤ)^d ∣ y^2-x^2) : (5:ℤ)^d ≤ 2*y := by
  have f : (5:ℤ)^d ∣ 10^d := pow_dvd_pow_of_dvd (by decide) _
  obtain ⟨u,hu,hm⟩ := orient _ _ _ (five_sign _ _ _ unit (f.trans h))
  exact gap _ x u y (by omega) (by omega) (by omega) hm

end TripleSquareGap

open OMA.R_oeis_a192993_R1

private lemma suffixCongruence {N x y d : ℕ} (sx : (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N)) (sy : (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N))
    (hxy : x≤y) (hd : d≤(Nat.digits 10 (x^2)).length) : (10:ℤ)^d ∣ (y:ℤ)^2-(x:ℤ)^2 := by
  have one {u : ℕ} (s : (0<u ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (u^2)).length)+u^2=N)) (hu : d≤(Nat.digits 10 (u^2)).length) :
      (10:ℤ)^d ∣ (N:ℤ)-(u:ℤ)^2 := by
    obtain ⟨_,a,_,ha⟩ := s
    have h : (a:ℤ)^2*10^(Nat.digits 10 (u^2)).length+(u:ℤ)^2=N := by exact_mod_cast ha
    rw [← h,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (10:ℤ) hu) _
  have hx := one sx hd
  have hy := one sy (hd.trans (Nat.le_length_digits_le _ _ _ (Nat.pow_le_pow_left hxy _)))
  rw [show (y:ℤ)^2-x^2=(N-x^2)-(N-y^2) by ring]
  exact dvd_sub hx hy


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

theorem OMA.solution : OMA.R_oeis_a192993_R1.H1 := by
  intro N x y z sx sy sz hxy hyz primitive k hk
  have hx : (0:ℤ)<x := by exact_mod_cast sx.1
  have hy : (x:ℤ)<y := by exact_mod_cast hxy
  have hz : (y:ℤ)<z := by exact_mod_cast hyz
  have congrZ := suffixCongruence sx sz (by omega) hk
  split_ifs with h
  · have odd : ¬(2:ℤ) ∣ (x:ℤ) := by
      have oddNat : ¬2 ∣ x := by omega
      exact_mod_cast oddNat
    exact_mod_cast TripleSquareGap.odd_gap k x y z hx hy hz odd (suffixCongruence sx sy hxy.le hk) congrZ
  · have unit : ¬(5:ℤ) ∣ (x:ℤ) := by exact_mod_cast h
    exact_mod_cast TripleSquareGap.unit_five_gap _ x z hx (hy.trans hz) unit congrZ
