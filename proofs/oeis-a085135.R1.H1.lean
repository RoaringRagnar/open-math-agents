import OMAReductions.R_oeis_a085135_R1

/-! Write n=a·10^r+b, with leading digit a and nonzero remainder b.
Moving a to the units place produces y=10b+a. Consequently
10n+a=y+a·10^(r+1), with y>a and 10^(r+1)>1. -/
open OMA.S_oeis_a085135 OMA.R_oeis_a085135_R1

theorem OMA.solution : OMA.R_oeis_a085135_R1.H1 := by
  intro n hn hr ht
  let ds := Nat.digits 10 n
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  let a := ds.getLast hne
  let tail := ds.dropLast
  have hds : tail ++ [a] = ds := List.dropLast_append_getLast hne
  have ha : a ≠ 0 := Nat.getLast_digit_ne_zero 10 hn.ne'
  have ha10 : a < 10 := Nat.digits_lt_base (by decide : 1 < 10) (List.getLast_mem hne)
  have hvalue : n = Nat.ofDigits 10 tail + 10^tail.length*a := by
    calc n = Nat.ofDigits 10 ds := (Nat.ofDigits_digits _ _).symm
         _ = _ := by rw [← hds, Nat.ofDigits_append, Nat.ofDigits_singleton]
  have hb : 0 < Nat.ofDigits 10 tail := by
    by_contra! h
    apply ht
    exact ⟨a,tail.length,by omega,by omega,by simpa [show Nat.ofDigits 10 tail = 0 by omega,Nat.mul_comm] using hvalue⟩
  have hs := hr tail.length
  change Is7Smooth (Nat.ofDigits 10 (ds.rotate tail.length)) at hs
  rw [← hds,List.rotate_append_length_eq] at hs
  change Is7Smooth (a+10*Nat.ofDigits 10 tail) at hs
  have hnsm := hr 0
  simp only [List.rotate_zero,Nat.ofDigits_digits] at hnsm
  have hz : Is7Smooth (10^(tail.length+1)) := by
    refine ⟨by positivity,?_⟩
    intro p hp hd
    have hdiv := hp.dvd_of_dvd_pow hd
    have hh : p ∣ 2*5 := hdiv
    rcases hp.dvd_mul.mp hh with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    · exact (Nat.le_of_dvd (by decide : 0 < 5) h).trans (by decide)
  refine ⟨a,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hnsm,_,_,hs,hz,by omega,?_,?_⟩
  · rw [pow_succ]
    have : 0 < 10^tail.length := by positivity
    omega
  · rw [hvalue,pow_succ]; ring
