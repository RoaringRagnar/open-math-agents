import OMAReductions.R_oeis_a373617_R1
import Mathlib

namespace OMA.S_oeis_a373617

/-- Every integer up to a certified span can be made from distinct divisors. -/
def Covers (d span : ℕ) : Prop := ∀ m ≤ span, ∃ t : Finset ℕ, (∀ x ∈ t, x ∣ d) ∧ ∑ x ∈ t, x = m

theorem practical_of_cover {d : ℕ} (hd : 0 < d) (h : Covers d d) : IsPractical d := by
  refine ⟨hd, ?_⟩
  intro m hm
  obtain ⟨t, ht, hs⟩ := h m hm
  exact ⟨t, fun x hx => Nat.mem_divisors.mpr ⟨ht x hx, hd.ne'⟩, hs⟩

/-- A cofactor that does not divide the base makes a disjoint second copy of every certified divisor.
The two spans overlap exactly when the radix is at most the old span plus one. -/
theorem covers_extend {d s q : ℕ} (hd : Covers d s) (hq : 1 < q) (hb : q ≤ s+1)
    (fresh : ¬ q ∣ d) : Covers (d*q) ((q+1)*s) := by
  intro m hm
  let b := min s (m/q)
  let a := m - q*b
  have hqpos : 0 < q := by omega
  have hbm : q*b ≤ m := calc
    q*b ≤ q*(m/q) := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ m := Nat.mul_div_le m q
  have hab : a + q*b = m := Nat.sub_add_cancel hbm
  have ha : a ≤ s := by
    by_cases h : m/q ≤ s
    · have hmod : m%q < q := Nat.mod_lt _ hqpos
      have hsum := Nat.mod_add_div m q
      dsimp [a,b]; rw [min_eq_right h]; omega
    · have hx : b = s := min_eq_left (by omega)
      rw [hx] at hab
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  obtain ⟨A,hA,sumA⟩ := hd a ha
  obtain ⟨B,hB,sumB⟩ := hd b (min_le_left _ _)
  let f : ℕ ↪ ℕ := ⟨fun v => q*v, fun _ _ hh => Nat.eq_of_mul_eq_mul_left hqpos hh⟩
  have dis : Disjoint A (B.map f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx'
    have hqd : q ∣ d := (dvd_mul_right q v).trans (hA _ hx)
    exact fresh hqd
  refine ⟨A ∪ B.map f, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (hA v hv).trans (dvd_mul_right d q)
    · obtain ⟨v,hmem,rfl⟩ := Finset.mem_map.mp hv
      change q*v ∣ d*q
      rw [Nat.mul_comm d q]
      exact Nat.mul_dvd_mul_left q (hB v hmem)
  · rw [Finset.sum_union dis,Finset.sum_map]
    change (∑ v ∈ A, v) + (∑ v ∈ B, q*v) = m
    rw [← Finset.mul_sum,sumA,sumB,hab]


end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

/-- Descending distinct divisors, with no gap in their attainable subset sums. -/
def coinsOK (d : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (x ∣ d ∧ x ≤ xs.sum + 1) && xs.all (fun y => decide (y < x)) && coinsOK d xs

theorem coins_make {d : ℕ} {xs : List ℕ} (ok : coinsOK d xs = true) :
    ∀ m ≤ xs.sum, ∃ t : Finset ℕ, (∀ v ∈ t, v ∈ xs ∧ v ∣ d) ∧ ∑ v ∈ t, v = m := by
  induction xs with
  | nil =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst m
    exact ⟨∅, by simp, by simp⟩
  | cons x xs ih =>
    simp only [coinsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨hxd,hgap⟩,hsmall⟩,hxs⟩ := ok
    intro m hm
    simp only [List.sum_cons] at hm
    by_cases h : m ≤ xs.sum
    · obtain ⟨t, ht,hs⟩ := ih hxs m h
      exact ⟨t, fun v hv => ⟨List.mem_cons_of_mem _ (ht v hv).1, (ht v hv).2⟩, hs⟩
    · obtain ⟨t,ht,hs⟩ := ih hxs (m-x) (by omega)
      have hx : x ∉ t := fun hx => (Nat.lt_irrefl _) (hsmall _ (ht x hx).1)
      refine ⟨insert x t, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact ⟨List.mem_cons_self,hxd⟩
        · exact ⟨List.mem_cons_of_mem _ (ht v hv).1,(ht v hv).2⟩
      · rw [Finset.sum_insert hx,hs]; omega

theorem covers_of_coins {d : ℕ} {ds : List ℕ} (ok : coinsOK d ds = true) : Covers d ds.sum := by
  intro m hm
  obtain ⟨t,ht,hs⟩ := coins_make ok m hm
  exact ⟨t,fun v hv => (ht v hv).2,hs⟩

/-- For small bases check both members of each possible divisor pair. -/
def pairsOK (d : ℕ) (ds : List ℕ) : Bool := (List.range 101).all fun i =>
  decide (i ∣ d → i ∈ ds ∧ d/i ∈ ds)

theorem divisor_list_complete {d q : ℕ} {ds : List ℕ} (hd : 0 < d) (hb : d ≤ 10000)
    (hp : pairsOK d ds = true) (hq : q ∣ d) : q ∈ ds := by
  simp only [pairsOK,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  by_cases h : q < 101
  · exact (hp q h hq).1
  obtain ⟨r,hr⟩ := hq
  have hr' : r < 101 := by
    by_contra! hlarge
    have := Nat.mul_le_mul (show 101 ≤ q by omega) hlarge
    omega
  have hrpos : 0 < r := by by_contra! hz; simp [show r = 0 by omega] at hr; omega
  have hrd : r ∣ d := ⟨q,by simpa [Nat.mul_comm] using hr⟩
  have heq : d/r = q := by rw [hr,Nat.mul_div_cancel _ hrpos]
  exact heq ▸ (hp r hr' hrd).2

end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

/-- A linear pass over the descending divisor list. The first component carries the suffix sum. -/
def coinScan (d : ℕ) : List ℕ → ℕ × Bool
  | [] => (0,true)
  | x::xs =>
    let rest := coinScan d xs
    (x+rest.1, rest.2 && decide (x ∣ d ∧ x ≤ rest.1+1 ∧ xs.headD 0 < x))

theorem coinScan_spec (d : ℕ) (ds : List ℕ) : (coinScan d ds).1 = ds.sum ∧
    ((coinScan d ds).2 = true → coinsOK d ds = true ∧ ∀ y ∈ ds, y ≤ ds.headD 0) := by
  induction ds with
  | nil => simp [coinScan,coinsOK]
  | cons x xs ih =>
    obtain ⟨hs,hok⟩ := ih
    constructor
    · simp [coinScan,hs]
    · intro h
      simp only [coinScan,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hc,hmax⟩ := hok h.1
      constructor
      · simp only [coinsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
        exact ⟨⟨⟨h.2.1,hs ▸ h.2.2.1⟩, fun y hy => lt_of_le_of_lt (hmax y hy) h.2.2.2⟩,hc⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_rfl
        · exact le_of_lt (lt_of_le_of_lt (hmax y hy) h.2.2.2)

end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

def spread (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => if n = 0 then 0 else
    let h := n/2
    let x := spread d t h
    let pair := x ||| (x <<< (d*h))
    if n%2 = 0 then pair else pair ||| (1 <<< (d*(2*h)))

end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

theorem bit_shift_iff {x s i : ℕ} : (x <<< s).testBit i = true ↔ s ≤ i ∧ x.testBit (i-s) = true := by simp

theorem spread_sound {d n t i : ℕ} (hi : (spread d t n).testBit i = true) :
    ∃ q < n, i = d*q := by
  induction t generalizing n i with
  | zero => simp [spread] at hi
  | succ t ih =>
    by_cases hn : n = 0
    · simp [spread,hn] at hi
    let h := n/2
    let x := spread d t h
    let pair := x ||| (x <<< (d*h))
    have hp : pair.testBit i = true → ∃ q < n, i = d*q := by
      intro hbit
      change (x ||| (x <<< (d*h))).testBit i = true at hbit
      rw [Nat.testBit_or,Bool.or_eq_true] at hbit
      rcases hbit with ha|hb
      · obtain ⟨q,hq,heq⟩ := ih ha
        exact ⟨q,by dsimp [h] at hq; omega,heq⟩
      · obtain ⟨hs,hb⟩ := bit_shift_iff.mp hb
        obtain ⟨q,hq,heq⟩ := ih hb
        refine ⟨h+q,by dsimp [h] at *; omega,?_⟩
        rw [Nat.mul_add]; omega
    by_cases heven : n%2 = 0
    · apply hp
      simpa [spread,hn,heven,pair,x,h] using hi
    · change (spread d (t+1) n).testBit i = true at hi
      have hbits : (pair ||| (1 <<< (d*(2*h)))).testBit i = true := by simpa [spread,hn,heven,pair,x,h] using hi
      rw [Nat.testBit_or,Bool.or_eq_true] at hbits
      rcases hbits with b|b
      · exact hp b
      · obtain ⟨sle, b⟩ := bit_shift_iff.mp b
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp b
        exact ⟨2*h,by dsimp [h]; omega,by omega⟩

end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

def lowerQ (lo d : ℕ) := max 1 ((lo+d-1)/d)

def upperQ (lo width d span : ℕ) := min ((lo+width-1)/d) (span+1)

def localBad (lo d start cap : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc q => if 1 < q ∧ start ≤ q ∧ q ≤ cap
    then acc ||| (1 <<< (d*q-lo)) else acc) 0

def localRow (lo width d span : ℕ) (ds : List ℕ) : ℕ :=
  let start := lowerQ lo d
  let cap := upperQ lo width d span
  if start ≤ cap then
    let cand := spread d 16 (cap+1-start) <<< (d*start-lo)
    let bad := localBad lo d start cap ds
    cand ^^^ (bad &&& cand)
  else 0

theorem bad_local_bit {lo d b c q : ℕ} {ds : List ℕ} (h : q ∈ ds) (h1 : 1 < q)
    (hb : b ≤ q) (hc : q ≤ c) : (localBad lo d b c ds).testBit (d*q-lo) = true := by
  let f := fun (a v : ℕ) => if 1 < v ∧ b ≤ v ∧ v ≤ c then a ||| (1 <<< (d*v-lo)) else a
  suffices aux : ∀ (ys : List ℕ) (a : ℕ), a.testBit (d*q-lo) = true ∨ q ∈ ys →
      (ys.foldl f a).testBit (d*q-lo) = true by exact aux ds 0 (Or.inr h)
  intro ys
  induction ys with
  | nil => simp
  | cons z zs ih =>
    intro a ha
    apply ih
    rcases ha with ha|ha
    · left; by_cases hz : 1 < z ∧ b ≤ z ∧ z ≤ c <;> simp [f,hz,ha]
    · rcases List.mem_cons.mp ha with rfl|ha
      · left; simp [f,h1,hb,hc]
      · exact Or.inr ha

theorem lowerQ_spec {lo d : ℕ} (hd : 0 < d) : lo ≤ d * lowerQ lo d := by
  have hmod := Nat.mod_lt (lo+d-1) hd
  have he := Nat.mod_add_div (lo+d-1) d
  have hle : (lo+d-1)/d ≤ lowerQ lo d := le_max_right _ _
  have hm := Nat.mul_le_mul_left d hle
  omega

theorem localRow_sound {lo width d i : ℕ} {ds : List ℕ} (hd : 0 < d) (hbound : d ≤ 10000)
    (hds : coinsOK d ds = true) (hspan : d ≤ ds.sum) (hp : pairsOK d ds = true)
    (hi : (localRow lo width d ds.sum ds).testBit i = true) : IsPractical (lo+i) := by
  let b := lowerQ lo d
  let c := upperQ lo width d ds.sum
  by_cases hbc : b ≤ c
  · let cand := spread d 16 (c+1-b) <<< (d*b-lo)
    have hh : (cand.testBit i ^^ ((localBad lo d b c ds).testBit i && cand.testBit i)) = true := by
      simpa only [localRow,← show lowerQ lo d = b from rfl,← show upperQ lo width d ds.sum = c from rfl,
        if_pos (show lowerQ lo d ≤ upperQ lo width d ds.sum from hbc),Nat.testBit_xor,Nat.testBit_and] using hi
    have hc : cand.testBit i = true := by cases h : cand.testBit i <;> simp_all
    have hbad : (localBad lo d b c ds).testBit i = false := by cases h : (localBad lo d b c ds).testBit i <;> simp_all
    obtain ⟨hdiff,hbit⟩ := bit_shift_iff.mp hc
    obtain ⟨r,hr,heq⟩ := spread_sound hbit
    have hstart : lo ≤ d*b := lowerQ_spec hd
    have hval : lo+i = d*(b+r) := by rw [Nat.mul_add]; omega
    have hcap : b+r ≤ c := by omega
    have hupper : b+r ≤ ds.sum+1 := hcap.trans (min_le_right _ _)
    have hpos : 1 ≤ b := le_max_left _ _
    have cov := covers_of_coins hds
    rw [hval]
    by_cases hq : b+r = 1
    · rw [hq,Nat.mul_one]
      exact practical_of_cover hd (fun m hm => cov m (hm.trans hspan))
    have hn : ¬ b+r ∣ d := by
      intro dvd
      have hm := divisor_list_complete hd hbound hp dvd
      have he := bad_local_bit (lo := lo) (d := d) hm (by omega : 1 < b+r) (by omega : b ≤ b+r) hcap
      have idx : d*(b+r)-lo = i := by omega
      rw [idx,hbad] at he
      contradiction
    apply practical_of_cover (Nat.mul_pos hd (by omega))
    have H := covers_extend cov (by omega : 1 < b+r) hupper hn
    intro m hm
    apply H m
    calc m ≤ d*(b+r) := hm
         _ ≤ ds.sum*(b+r) := Nat.mul_le_mul_right _ hspan
         _ ≤ (b+r+1)*ds.sum := by rw [Nat.add_mul,Nat.mul_comm ds.sum]; omega
  · simp only [localRow,if_neg (show ¬ lowerQ lo d ≤ upperQ lo width d ds.sum from hbc),Nat.zero_testBit] at hi
    contradiction

end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

abbrev BaseRow := ℕ × ℕ × List ℕ

def rowOK (r : BaseRow) := decide (0 < r.1 ∧ r.1 ≤ 10000 ∧ r.1 ≤ r.2.1 ∧ r.2.1 = r.2.2.sum) &&
    (coinScan r.1 r.2.2).2 && pairsOK r.1 r.2.2

theorem joinedValid (a b : List BaseRow) (ha : a.all rowOK = true) (hb : b.all rowOK = true) :
    (a ++ b).all rowOK = true := by simp [List.all_append,ha,hb]

def SoundAt (lo a : ℕ) : Prop := ∀ i, a.testBit i = true → IsPractical (lo+i)

def paintChunk (lo width a : ℕ) (rows : List BaseRow) : ℕ :=
  rows.foldl (fun acc r => acc ||| localRow lo width r.1 r.2.1 r.2.2) a

theorem paintChunk_sound {lo width a : ℕ} {rows : List BaseRow} (ha : SoundAt lo a)
    (ok : rows.all rowOK = true) : SoundAt lo (paintChunk lo width a rows) := by
  induction rows generalizing a with
  | nil => exact ha
  | cons r rs ih =>
    have h : rowOK r = true ∧ rs.all rowOK = true := by simpa only [List.all_cons,Bool.and_eq_true] using ok
    obtain ⟨hr,ht⟩ := h
    apply ih (ok := ht)
    intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with hi|hi
    · exact ha i hi
    · simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at hr
      rw [hr.1.1.2.2.2] at hi
      exact localRow_sound hr.1.1.1 hr.1.1.2.1 ((coinScan_spec r.1 r.2.2).2 hr.1.2).1 (hr.1.1.2.2.2 ▸ hr.1.1.2.2.1) hr.2 hi

theorem checkedChunk {lo w a : ℕ} {rows : List BaseRow} (ok : rows.all rowOK = true)
    (he : a = paintChunk lo w 0 rows) : SoundAt lo a := by
  rw [he]
  apply paintChunk_sound _ ok
  intro i hi
  simp at hi

end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617
private def divisors75410568 : List ℕ := [75410568, 37705284, 25136856, 18852642, 12568428, 9426321, 8378952, 6284214, 4189476, 3142107, 2792984, 2094738, 1396492, 1047369, 698246, 593784, 349123, 296892, 197928, 148446, 98964, 74223, 65976, 49482, 32988, 27432, 24741, 21992, 16494, 13716, 10996, 9144, 8247, 6858, 5498, 4572, 3429, 3048, 2749, 2286, 1524, 1143, 1016, 762, 508, 381, 254, 216, 127, 108, 72, 54, 36, 27, 24, 18, 12, 9, 8, 6, 4, 3, 2, 1]
theorem extra75429777 : IsRepresentable 75429777 := by
  refine ⟨75410568,57,practical_of_cover (by decide) ?_,by decide⟩
  have H := covers_of_coins (d := 75410568) (ds := divisors75410568) (by decide +kernel)
  exact fun m hm => H m (hm.trans (by decide +kernel))
private def divisors77513376 : List ℕ := [77513376, 38756688, 25837792, 19378344, 12918896, 9689172, 6459448, 4844586, 3229724, 2422293, 1614862, 807431, 520224, 260112, 173408, 130056, 86704, 65028, 43352, 32514, 21676, 16257, 14304, 10838, 7152, 5419, 4768, 3576, 2384, 1788, 1192, 894, 596, 447, 298, 149, 96, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1]
theorem extra77515447 : IsRepresentable 77515447 := by
  refine ⟨77513376,19,practical_of_cover (by decide) ?_,by decide⟩
  have H := covers_of_coins (d := 77513376) (ds := divisors77513376) (by decide +kernel)
  exact fun m hm => H m (hm.trans (by decide +kernel))
end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

def RepresentableAt (low a : ℕ) := ∀ i, a.testBit i = true → IsRepresentable (low+i)

/-- Read the precomputed practical bits at the offset that remains after subtracting a polygonal. -/
def sample (chunks : ℕ → ℕ) (w low k : ℕ) :=
  let p := polygonal k
  if p ≤ low then
    let s := low-p
    let j := s/w
    let r := s%w
    (chunks j >>> r) ||| (chunks (j+1) <<< (w-r))
  else chunks 0 <<< (p-low)

theorem sample_sound {chunks : ℕ → ℕ} {w low k : ℕ} (hw : 0 < w)
    (hc : ∀ j, SoundAt (j*w) (chunks j)) : RepresentableAt low (sample chunks w low k) := by
  intro i hi
  let p := polygonal k
  by_cases hp : p ≤ low
  · let s := low-p
    let j := s/w
    let r := s%w
    have hdiv : r + j*w = s := by simpa [r,j,Nat.mul_comm] using Nat.mod_add_div s w
    have hr : r < w := Nat.mod_lt _ hw
    have htt : ((chunks j >>> r) ||| (chunks (j+1) <<< (w-r))).testBit i = true := by
      simpa only [sample,if_pos (show polygonal k ≤ low from hp)] using hi
    rw [Nat.testBit_or,Bool.or_eq_true] at htt
    rcases htt with h|h
    · rw [Nat.testBit_shiftRight] at h
      exact ⟨_,k,hc j _ h,by change j*w+(r+i)+p = low+i; dsimp [s] at hdiv; omega⟩
    · obtain ⟨hshift,bit⟩ := bit_shift_iff.mp h
      refine ⟨_,k,hc (j+1) _ bit,?_⟩
      change (j+1)*w+(i-(w-r))+p = low+i
      rw [Nat.add_mul,Nat.one_mul]
      dsimp [s] at hdiv
      omega
  · have h : (chunks 0 <<< (p-low)).testBit i = true := by
      simpa only [sample,if_neg (show ¬ polygonal k ≤ low from hp)] using hi
    obtain ⟨ha,hb⟩ := bit_shift_iff.mp h
    refine ⟨_,k,hc 0 _ hb,?_⟩
    change 0*w+(i-(p-low))+p = low+i
    omega

def exceptionBit (low w n : ℕ) := if low ≤ n ∧ n < low+w then 1 <<< (n-low) else 0

theorem exceptionBit_sound {low w n : ℕ} (hn : IsRepresentable n) : RepresentableAt low (exceptionBit low w n) := by
  intro i h
  by_cases hv : low ≤ n ∧ n < low+w
  · simp only [exceptionBit,if_pos hv] at h
    obtain ⟨his,ho⟩ := bit_shift_iff.mp h
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ho
    exact (show low+i = n by omega) ▸ hn
  · simp [exceptionBit,hv] at h

theorem rep_or {low a b : ℕ} (ha : RepresentableAt low a) (hb : RepresentableAt low b) :
    RepresentableAt low (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

def coverSteps (chunks : ℕ → ℕ) (w low : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, a => a
  | k, t+1, a => coverSteps chunks w low (k+1) t (a ||| sample chunks w low k)

theorem coverSteps_sound {chunks : ℕ → ℕ} {w low a k t : ℕ} (hw : 0 < w)
    (hc : ∀ j, SoundAt (j*w) (chunks j)) (ha : RepresentableAt low a) :
    RepresentableAt low (coverSteps chunks w low k t a) := by
  induction t generalizing k a with
  | zero => exact ha
  | succ t ih => exact ih (rep_or ha (sample_sound hw hc))

def Window (low len : ℕ) := ∀ n, low ≤ n → n < low+len → IsRepresentable n

def certifiedBits (chunks : ℕ → ℕ) (w low len k count : ℕ) :=
  let a := exceptionBit low len 75429777 ||| exceptionBit low len 77515447
  coverSteps chunks w low k count a

theorem window_checked {chunks : ℕ → ℕ} {w low len k count : ℕ} (hw : 0 < w)
    (hc : ∀ j, SoundAt (j*w) (chunks j))
    (ok : certifiedBits chunks w low len k count &&& ((1 <<< len)-1) = (1 <<< len)-1) :
    Window low len := by
  intro n hn hu
  have ha := coverSteps_sound (k := k) (t := count) hw hc
    (rep_or (exceptionBit_sound (low := low) (w := len) extra75429777)
            (exceptionBit_sound (low := low) (w := len) extra77515447))
  have he := congrArg (fun a : ℕ => a.testBit (n-low)) ok
  have target : ((1 <<< len)-1).testBit (n-low) = true := by
    rw [Nat.shiftLeft_eq]; simp [show n-low < len by omega]
  simp only [Nat.testBit_and,target,Bool.and_true] at he
  have hrep := ha (n-low) he
  simpa [Nat.add_sub_cancel' hn] using hrep

theorem mergeWindow {lo a b : ℕ} (h₁ : Window lo a) (h₂ : Window (lo+a) b) : Window lo (a+b) := by
  intro n hl hu
  by_cases h : n < lo+a
  · exact h₁ n hl h
  · exact h₂ n (by omega) (by omega)

end OMA.S_oeis_a373617

namespace OMA.S_oeis_a373617

private def baseData (d : ℕ) : BaseRow :=
  let small := (List.range 101).filter fun i => 0 < i ∧ i*i ≤ d ∧ d%i=0
  let ds := (small.map (fun i => d/i)).filter (fun i => i*i > d) ++ small.reverse
  (d,ds.sum,ds)

private def bases0 : List BaseRow := eval% (([1,2,4,6,8,12,16,18,20,24,28,30,32,36,40,42,48,54,56,60,64,66,72,78] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid0 : bases0.all rowOK = true := by decide +kernel

private def bases1 : List BaseRow := eval% (([80,84,88,90,96,100,104,108,112,120,126,128,132,140,144,150,156,160,162,168,176,180,192,196] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid1 : bases1.all rowOK = true := by decide +kernel

private def bases2 : List BaseRow := eval% (([198,200,204,208,210,216,220,224,228,234,240,252,256,260,264,270,272,276,280,288,294,300,304,306] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid2 : bases2.all rowOK = true := by decide +kernel

private def bases3 : List BaseRow := eval% (([308,312,320,324,330,336,340,342,348,352,360,364,368,378,380,384,390,392,396,400,408,414,416,420] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid3 : bases3.all rowOK = true := by decide +kernel

private def bases4 : List BaseRow := eval% (([432,440,448,450,456,460,462,464,468,476,480,486,496,500,504,510,512,520,522,528,532,540,544,546] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid4 : bases4.all rowOK = true := by decide +kernel

private def bases5 : List BaseRow := eval% (([552,558,560,570,576,580,588,594,600,608,612,616,620,624,630,640,644,648,660,666,672,680,684,690] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid5 : bases5.all rowOK = true := by decide +kernel

private def bases6 : List BaseRow := eval% (([696,700,702,704,714,720,726,728,736,740,744,750,756,760,768,780,784,792,798,800,810,812,816,820] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid6 : bases6.all rowOK = true := by decide +kernel

private def bases7 : List BaseRow := eval% (([828,832,840,858,860,864,868,870,880,882,888,896,900,912,918,920,924,928,930,936,952,960,966,968] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid7 : bases7.all rowOK = true := by decide +kernel

private def bases8 : List BaseRow := eval% (([972,980,984,990,992,1000,1008,1014,1020,1024,1026,1032,1036,1040,1044,1050,1056,1064,1080,1088,1092,1100,1104,1110] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid8 : bases8.all rowOK = true := by decide +kernel

private def bases9 : List BaseRow := eval% (([1116,1120,1122,1128,1134,1140,1144,1148,1152,1160,1170,1176,1184,1188,1200,1204,1216,1218,1224,1230,1232,1240,1242,1248] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid9 : bases9.all rowOK = true := by decide +kernel

private def bases10 : List BaseRow := eval% (([1254,1260,1272,1280,1288,1290,1296,1300,1302,1312,1316,1320,1326,1332,1344,1350,1352,1360,1368,1372,1376,1380,1386,1392] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid10 : bases10.all rowOK = true := by decide +kernel

private def bases11 : List BaseRow := eval% (([1400,1404,1408,1410,1416,1428,1440,1452,1456,1458,1464,1470,1472,1476,1480,1482,1484,1488,1496,1500,1504,1512,1518,1520] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid11 : bases11.all rowOK = true := by decide +kernel

private def bases12 : List BaseRow := eval% (([1530,1536,1540,1548,1554,1560,1566,1568,1584,1590,1596,1600,1620,1624,1632,1638,1640,1650,1656,1664,1672,1674,1680,1692] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid12 : bases12.all rowOK = true := by decide +kernel

private def bases13 : List BaseRow := eval% (([1696,1700,1710,1716,1720,1722,1728,1736,1740,1760,1764,1768,1770,1776,1782,1792,1794,1800,1806,1820,1824,1830,1836,1840] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid13 : bases13.all rowOK = true := by decide +kernel

private def bases14 : List BaseRow := eval% (([1848,1856,1860,1872,1880,1888,1890,1900,1904,1908,1914,1920,1932,1936,1944,1950,1952,1960,1968,1974,1976,1980,1984,1998] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid14 : bases14.all rowOK = true := by decide +kernel

private def bases15 : List BaseRow := eval% (([2000,2010,2016,2024,2028,2040,2046,2048,2052,2058,2064,2070,2072,2080,2088,2100,2106,2112,2120,2124,2128,2130,2142,2156] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid15 : bases15.all rowOK = true := by decide +kernel

private def bases16 : List BaseRow := eval% (([2160,2176,2178,2184,2190,2196,2200,2208,2214,2220,2226,2232,2240,2244,2250,2256,2262,2268,2280,2288,2296,2300,2304,2310] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid16 : bases16.all rowOK = true := by decide +kernel

private def bases17 : List BaseRow := eval% (([2320,2322,2340,2352,2360,2368,2376,2380,2392,2394,2400,2408,2412,2418,2420,2430,2432,2436,2440,2442,2448,2460,2464,2478] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid17 : bases17.all rowOK = true := by decide +kernel

private def bases18 : List BaseRow := eval% (([2480,2484,2496,2500,2508,2520,2538,2544,2548,2550,2552,2556,2560,2562,2574,2576,2580,2592,2600,2604,2610,2624,2628,2632] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid18 : bases18.all rowOK = true := by decide +kernel

private def bases19 : List BaseRow := eval% (([2640,2646,2652,2660,2664,2680,2688,2700,2704,2706,2720,2728,2730,2736,2744,2752,2754,2760,2772,2784,2790,2800,2808,2814] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid19 : bases19.all rowOK = true := by decide +kernel

private def bases20 : List BaseRow := eval% (([2816,2820,2832,2838,2840,2844,2850,2856,2860,2862,2880,2886,2898,2900,2904,2912,2916,2920,2928,2940,2944,2952,2960,2964] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid20 : bases20.all rowOK = true := by decide +kernel

private def bases21 : List BaseRow := eval% (([2968,2970,2976,2982,2988,2992,3000,3008,3016,3024,3036,3040,3042,3060,3066,3072,3078,3080,3096,3100,3102,3108,3120,3132] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid21 : bases21.all rowOK = true := by decide +kernel

private def bases22 : List BaseRow := eval% (([3136,3150,3160,3168,3180,3186,3192,3198,3200,3204,3216,3220,3224,3234,3240,3248,3256,3264,3276,3280,3294,3300,3304,3312] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid22 : bases22.all rowOK = true := by decide +kernel

private def bases23 : List BaseRow := eval% (([3318,3320,3328,3330,3332,3344,3348,3354,3360,3366,3380,3384,3388,3392,3400,3402,3408,3416,3420,3432,3440,3444,3450,3456] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid23 : bases23.all rowOK = true := by decide +kernel

private def bases24 : List BaseRow := eval% (([3468,3472,3480,3486,3498,3500,3504,3510,3520,3528,3536,3540,3552,3560,3564,3570,3584,3588,3600,3608,3612,3618,3630,3640] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid24 : bases24.all rowOK = true := by decide +kernel

private def bases25 : List BaseRow := eval% (([3648,3654,3660,3666,3672,3680,3690,3696,3700,3712,3720,3724,3726,3738,3740,3744,3750,3752,3760,3762,3776,3780,3784,3792] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid25 : bases25.all rowOK = true := by decide +kernel

private def bases26 : List BaseRow := eval% (([3800,3808,3816,3822,3828,3834,3840,3848,3864,3870,3872,3876,3888,3894,3900,3904,3906,3920,3936,3942,3948,3952,3960,3968] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid26 : bases26.all rowOK = true := by decide +kernel

private def bases27 : List BaseRow := eval% (([3976,3978,3984,3990,3996,4000,4004,4020,4026,4032,4048,4050,4056,4060,4074,4080,4088,4092,4096,4100,4104,4116,4128,4134] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid27 : bases27.all rowOK = true := by decide +kernel

private def bases28 : List BaseRow := eval% (([4136,4140,4144,4158,4160,4176,4180,4200,4212,4224,4230,4240,4248,4256,4260,4264,4266,4272,4284,4288,4290,4300,4312,4320] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid28 : bases28.all rowOK = true := by decide +kernel

private def bases29 : List BaseRow := eval% (([4332,4340,4350,4352,4356,4368,4374,4380,4392,4400,4410,4416,4420,4422,4424,4428,4440,4446,4452,4464,4472,4480,4482,4488] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid29 : bases29.all rowOK = true := by decide +kernel

private def bases30 : List BaseRow := eval% (([4500,4508,4512,4524,4536,4544,4554,4560,4576,4590,4592,4600,4602,4608,4620,4624,4640,4644,4648,4650,4656,4662,4664,4672] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid30 : bases30.all rowOK = true := by decide +kernel

private def bases31 : List BaseRow := eval% (([4680,4686,4692,4698,4700,4704,4720,4732,4736,4740,4752,4758,4760,4770,4784,4788,4800,4806,4816,4818,4824,4830,4836,4840] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid31 : bases31.all rowOK = true := by decide +kernel

private def bases32 : List BaseRow := eval% (([4848,4860,4864,4872,4880,4884,4888,4896,4900,4914,4920,4928,4940,4944,4950,4956,4960,4968,4980,4984,4992,4998,5000,5016] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid32 : bases32.all rowOK = true := by decide +kernel

private def bases33 : List BaseRow := eval% (([5022,5040,5056,5060,5070,5076,5082,5088,5096,5100,5104,5112,5120,5124,5130,5136,5148,5152,5160,5166,5168,5180,5184,5192] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid33 : bases33.all rowOK = true := by decide +kernel

private def bases34 : List BaseRow := eval% (([5200,5202,5208,5214,5220,5226,5232,5236,5238,5244,5248,5250,5256,5264,5280,5292,5300,5304,5310,5312,5320,5328,5340,5346] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid34 : bases34.all rowOK = true := by decide +kernel

private def bases35 : List BaseRow := eval% (([5360,5368,5376,5382,5400,5408,5412,5418,5424,5432,5440,5454,5456,5460,5472,5478,5488,5490,5500,5504,5508,5512,5520,5538] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid35 : bases35.all rowOK = true := by decide +kernel

private def bases36 : List BaseRow := eval% (([5544,5550,5562,5568,5580,5586,5600,5610,5616,5628,5632,5640,5656,5664,5670,5676,5680,5684,5688,5694,5696,5700,5712,5720] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid36 : bases36.all rowOK = true := by decide +kernel

private def bases37 : List BaseRow := eval% (([5724,5740,5742,5760,5768,5772,5776,5778,5780,5796,5800,5808,5814,5820,5824,5832,5840,5850,5852,5856,5874,5880,5886,5888] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid37 : bases37.all rowOK = true := by decide +kernel

private def bases38 : List BaseRow := eval% (([5896,5900,5904,5916,5920,5922,5928,5936,5940,5952,5964,5976,5980,5984,5992,5994,6000,6006,6016,6020,6030,6032,6048,6060] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid38 : bases38.all rowOK = true := by decide +kernel

private def bases39 : List BaseRow := eval% (([6072,6076,6080,6084,6090,6100,6102,6104,6120,6132,6136,6138,6144,6150,6156,6160,6162,6174,6180,6188,6192,6200,6204,6208] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid39 : bases39.all rowOK = true := by decide +kernel

private def bases40 : List BaseRow := eval% (([6210,6216,6240,6248,6256,6264,6270,6272,6300,6318,6320,6324,6328,6336,6344,6348,6360,6372,6380,6384,6390,6396,6400,6402] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid40 : bases40.all rowOK = true := by decide +kernel

private def bases41 : List BaseRow := eval% (([6408,6420,6424,6426,6432,6440,6448,6450,6460,6464,6468,6474,6480,6496,6498,6500,6510,6512,6528,6534,6540,6552,6560,6570] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid41 : bases41.all rowOK = true := by decide +kernel

private def bases42 : List BaseRow := eval% (([6580,6588,6592,6600,6608,6612,6624,6630,6636,6640,6642,6656,6660,6664,6666,6678,6688,6696,6700,6708,6720,6732,6750,6760] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid42 : bases42.all rowOK = true := by decide +kernel

private def bases43 : List BaseRow := eval% (([6762,6768,6776,6780,6784,6786,6798,6800,6804,6816,6820,6832,6840,6848,6860,6864,6880,6888,6900,6912,6916,6930,6936,6942] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid43 : bases43.all rowOK = true := by decide +kernel

private def bases44 : List BaseRow := eval% (([6944,6952,6960,6966,6968,6972,6976,6984,6992,6996,7000,7008,7020,7038,7040,7050,7056,7062,7068,7072,7080,7084,7098,7100] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid44 : bases44.all rowOK = true := by decide +kernel

private def bases45 : List BaseRow := eval% (([7104,7110,7120,7128,7140,7168,7176,7182,7194,7200,7216,7220,7224,7232,7236,7252,7254,7260,7272,7280,7290,7296,7300,7304] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid45 : bases45.all rowOK = true := by decide +kernel

private def bases46 : List BaseRow := eval% (([7308,7320,7326,7332,7344,7350,7360,7380,7384,7392,7400,7410,7416,7420,7424,7434,7440,7448,7452,7458,7470,7476,7480,7488] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid46 : bases46.all rowOK = true := by decide +kernel

private def bases47 : List BaseRow := eval% (([7500,7504,7520,7524,7540,7548,7552,7560,7566,7568,7584,7590,7592,7600,7614,7616,7620,7632,7644,7650,7656,7668,7680,7686] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid47 : bases47.all rowOK = true := by decide +kernel

private def bases48 : List BaseRow := eval% (([7696,7700,7704,7722,7728,7740,7744,7752,7760,7770,7776,7788,7800,7808,7812,7820,7830,7832,7840,7848,7854,7860,7866,7872] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid48 : bases48.all rowOK = true := by decide +kernel

private def bases49 : List BaseRow := eval% (([7878,7884,7888,7896,7900,7904,7920,7936,7938,7950,7952,7956,7968,7980,7986,7992,8000,8004,8008,8010,8034,8036,8040,8052] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid49 : bases49.all rowOK = true := by decide +kernel

private def bases50 : List BaseRow := eval% (([8060,8064,8080,8092,8096,8100,8112,8118,8120,8128,8136,8140,8148,8160,8176,8184,8190,8192,8200,8208,8216,8220,8232,8240] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid50 : bases50.all rowOK = true := by decide +kernel

private def bases51 : List BaseRow := eval% (([8250,8256,8260,8262,8268,8272,8280,8288,8300,8316,8320,8340,8346,8352,8360,8364,8370,8372,8382,8400,8424,8428,8432,8436] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid51 : bases51.all rowOK = true := by decide +kernel

private def bases52 : List BaseRow := eval% (([8442,8448,8460,8464,8480,8484,8496,8500,8502,8512,8514,8520,8526,8528,8532,8536,8540,8544,8550,8556,8560,8568,8576,8580] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid52 : bases52.all rowOK = true := by decide +kernel

private def bases53 : List BaseRow := eval% (([8586,8600,8610,8624,8632,8640,8646,8652,8658,8664,8670,8680,8694,8700,8704,8712,8720,8730,8736,8740,8748,8760,8772,8778] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid53 : bases53.all rowOK = true := by decide +kernel

private def bases54 : List BaseRow := eval% (([8784,8800,8814,8816,8820,8832,8840,8844,8848,8850,8856,8874,8880,8888,8892,8900,8904,8910,8928,8932,8940,8944,8946,8960] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid54 : bases54.all rowOK = true := by decide +kernel

private def bases55 : List BaseRow := eval% (([8964,8970,8976,8988,9000,9016,9020,9024,9030,9040,9042,9044,9048,9060,9064,9072,9088,9090,9100,9108,9114,9120,9126,9144] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid55 : bases55.all rowOK = true := by decide +kernel

private def bases56 : List BaseRow := eval% (([9150,9152,9156,9174,9180,9184,9198,9200,9204,9212,9216,9234,9240,9248,9256,9270,9280,9282,9288,9296,9300,9306,9312,9324] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid56 : bases56.all rowOK = true := by decide +kernel

private def bases57 : List BaseRow := eval% (([9328,9344,9348,9360,9372,9380,9384,9396,9400,9408,9416,9420,9424,9432,9438,9440,9450,9460,9464,9472,9480,9486,9492,9500] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid57 : bases57.all rowOK = true := by decide +kernel

private def bases58 : List BaseRow := eval% (([9504,9516,9520,9522,9540,9548,9558,9568,9570,9576,9588,9592,9594,9600,9604,9612,9620,9630,9632,9636,9648,9660,9672,9680] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid58 : bases58.all rowOK = true := by decide +kernel

private def bases59 : List BaseRow := eval% (([9690,9696,9700,9702,9720,9728,9744,9750,9760,9768,9776,9780,9792,9800,9804,9810,9828,9840,9856,9860,9864,9870,9880,9882] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid59 : bases59.all rowOK = true := by decide +kernel

private def bases60 : List BaseRow := eval% (([9888,9900,9906,9912,9918,9920,9936,9940,9944,9954,9960,9968,9984,9990,9996,10000] : List ℕ).map baseData)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid60 : bases60.all rowOK = true := by decide +kernel

private def group1to3 : List BaseRow := bases1 ++ bases2

private theorem okGroup1to3 : group1to3.all rowOK = true := joinedValid bases1 bases2 valid1 valid2

private def group0to3 : List BaseRow := bases0 ++ group1to3

private theorem okGroup0to3 : group0to3.all rowOK = true := joinedValid bases0 group1to3 valid0 okGroup1to3

private def group3to5 : List BaseRow := bases3 ++ bases4

private theorem okGroup3to5 : group3to5.all rowOK = true := joinedValid bases3 bases4 valid3 valid4

private def group5to7 : List BaseRow := bases5 ++ bases6

private theorem okGroup5to7 : group5to7.all rowOK = true := joinedValid bases5 bases6 valid5 valid6

private def group3to7 : List BaseRow := group3to5 ++ group5to7

private theorem okGroup3to7 : group3to7.all rowOK = true := joinedValid group3to5 group5to7 okGroup3to5 okGroup5to7

private def group0to7 : List BaseRow := group0to3 ++ group3to7

private theorem okGroup0to7 : group0to7.all rowOK = true := joinedValid group0to3 group3to7 okGroup0to3 okGroup3to7

private def group7to9 : List BaseRow := bases7 ++ bases8

private theorem okGroup7to9 : group7to9.all rowOK = true := joinedValid bases7 bases8 valid7 valid8

private def group9to11 : List BaseRow := bases9 ++ bases10

private theorem okGroup9to11 : group9to11.all rowOK = true := joinedValid bases9 bases10 valid9 valid10

private def group7to11 : List BaseRow := group7to9 ++ group9to11

private theorem okGroup7to11 : group7to11.all rowOK = true := joinedValid group7to9 group9to11 okGroup7to9 okGroup9to11

private def group11to13 : List BaseRow := bases11 ++ bases12

private theorem okGroup11to13 : group11to13.all rowOK = true := joinedValid bases11 bases12 valid11 valid12

private def group13to15 : List BaseRow := bases13 ++ bases14

private theorem okGroup13to15 : group13to15.all rowOK = true := joinedValid bases13 bases14 valid13 valid14

private def group11to15 : List BaseRow := group11to13 ++ group13to15

private theorem okGroup11to15 : group11to15.all rowOK = true := joinedValid group11to13 group13to15 okGroup11to13 okGroup13to15

private def group7to15 : List BaseRow := group7to11 ++ group11to15

private theorem okGroup7to15 : group7to15.all rowOK = true := joinedValid group7to11 group11to15 okGroup7to11 okGroup11to15

private def group0to15 : List BaseRow := group0to7 ++ group7to15

private theorem okGroup0to15 : group0to15.all rowOK = true := joinedValid group0to7 group7to15 okGroup0to7 okGroup7to15

private def group16to18 : List BaseRow := bases16 ++ bases17

private theorem okGroup16to18 : group16to18.all rowOK = true := joinedValid bases16 bases17 valid16 valid17

private def group15to18 : List BaseRow := bases15 ++ group16to18

private theorem okGroup15to18 : group15to18.all rowOK = true := joinedValid bases15 group16to18 valid15 okGroup16to18

private def group18to20 : List BaseRow := bases18 ++ bases19

private theorem okGroup18to20 : group18to20.all rowOK = true := joinedValid bases18 bases19 valid18 valid19

private def group20to22 : List BaseRow := bases20 ++ bases21

private theorem okGroup20to22 : group20to22.all rowOK = true := joinedValid bases20 bases21 valid20 valid21

private def group18to22 : List BaseRow := group18to20 ++ group20to22

private theorem okGroup18to22 : group18to22.all rowOK = true := joinedValid group18to20 group20to22 okGroup18to20 okGroup20to22

private def group15to22 : List BaseRow := group15to18 ++ group18to22

private theorem okGroup15to22 : group15to22.all rowOK = true := joinedValid group15to18 group18to22 okGroup15to18 okGroup18to22

private def group22to24 : List BaseRow := bases22 ++ bases23

private theorem okGroup22to24 : group22to24.all rowOK = true := joinedValid bases22 bases23 valid22 valid23

private def group24to26 : List BaseRow := bases24 ++ bases25

private theorem okGroup24to26 : group24to26.all rowOK = true := joinedValid bases24 bases25 valid24 valid25

private def group22to26 : List BaseRow := group22to24 ++ group24to26

private theorem okGroup22to26 : group22to26.all rowOK = true := joinedValid group22to24 group24to26 okGroup22to24 okGroup24to26

private def group26to28 : List BaseRow := bases26 ++ bases27

private theorem okGroup26to28 : group26to28.all rowOK = true := joinedValid bases26 bases27 valid26 valid27

private def group28to30 : List BaseRow := bases28 ++ bases29

private theorem okGroup28to30 : group28to30.all rowOK = true := joinedValid bases28 bases29 valid28 valid29

private def group26to30 : List BaseRow := group26to28 ++ group28to30

private theorem okGroup26to30 : group26to30.all rowOK = true := joinedValid group26to28 group28to30 okGroup26to28 okGroup28to30

private def group22to30 : List BaseRow := group22to26 ++ group26to30

private theorem okGroup22to30 : group22to30.all rowOK = true := joinedValid group22to26 group26to30 okGroup22to26 okGroup26to30

private def group15to30 : List BaseRow := group15to22 ++ group22to30

private theorem okGroup15to30 : group15to30.all rowOK = true := joinedValid group15to22 group22to30 okGroup15to22 okGroup22to30

private def group0to30 : List BaseRow := group0to15 ++ group15to30

private theorem okGroup0to30 : group0to30.all rowOK = true := joinedValid group0to15 group15to30 okGroup0to15 okGroup15to30

private def group31to33 : List BaseRow := bases31 ++ bases32

private theorem okGroup31to33 : group31to33.all rowOK = true := joinedValid bases31 bases32 valid31 valid32

private def group30to33 : List BaseRow := bases30 ++ group31to33

private theorem okGroup30to33 : group30to33.all rowOK = true := joinedValid bases30 group31to33 valid30 okGroup31to33

private def group33to35 : List BaseRow := bases33 ++ bases34

private theorem okGroup33to35 : group33to35.all rowOK = true := joinedValid bases33 bases34 valid33 valid34

private def group35to37 : List BaseRow := bases35 ++ bases36

private theorem okGroup35to37 : group35to37.all rowOK = true := joinedValid bases35 bases36 valid35 valid36

private def group33to37 : List BaseRow := group33to35 ++ group35to37

private theorem okGroup33to37 : group33to37.all rowOK = true := joinedValid group33to35 group35to37 okGroup33to35 okGroup35to37

private def group30to37 : List BaseRow := group30to33 ++ group33to37

private theorem okGroup30to37 : group30to37.all rowOK = true := joinedValid group30to33 group33to37 okGroup30to33 okGroup33to37

private def group37to39 : List BaseRow := bases37 ++ bases38

private theorem okGroup37to39 : group37to39.all rowOK = true := joinedValid bases37 bases38 valid37 valid38

private def group39to41 : List BaseRow := bases39 ++ bases40

private theorem okGroup39to41 : group39to41.all rowOK = true := joinedValid bases39 bases40 valid39 valid40

private def group37to41 : List BaseRow := group37to39 ++ group39to41

private theorem okGroup37to41 : group37to41.all rowOK = true := joinedValid group37to39 group39to41 okGroup37to39 okGroup39to41

private def group41to43 : List BaseRow := bases41 ++ bases42

private theorem okGroup41to43 : group41to43.all rowOK = true := joinedValid bases41 bases42 valid41 valid42

private def group43to45 : List BaseRow := bases43 ++ bases44

private theorem okGroup43to45 : group43to45.all rowOK = true := joinedValid bases43 bases44 valid43 valid44

private def group41to45 : List BaseRow := group41to43 ++ group43to45

private theorem okGroup41to45 : group41to45.all rowOK = true := joinedValid group41to43 group43to45 okGroup41to43 okGroup43to45

private def group37to45 : List BaseRow := group37to41 ++ group41to45

private theorem okGroup37to45 : group37to45.all rowOK = true := joinedValid group37to41 group41to45 okGroup37to41 okGroup41to45

private def group30to45 : List BaseRow := group30to37 ++ group37to45

private theorem okGroup30to45 : group30to45.all rowOK = true := joinedValid group30to37 group37to45 okGroup30to37 okGroup37to45

private def group45to47 : List BaseRow := bases45 ++ bases46

private theorem okGroup45to47 : group45to47.all rowOK = true := joinedValid bases45 bases46 valid45 valid46

private def group47to49 : List BaseRow := bases47 ++ bases48

private theorem okGroup47to49 : group47to49.all rowOK = true := joinedValid bases47 bases48 valid47 valid48

private def group45to49 : List BaseRow := group45to47 ++ group47to49

private theorem okGroup45to49 : group45to49.all rowOK = true := joinedValid group45to47 group47to49 okGroup45to47 okGroup47to49

private def group49to51 : List BaseRow := bases49 ++ bases50

private theorem okGroup49to51 : group49to51.all rowOK = true := joinedValid bases49 bases50 valid49 valid50

private def group51to53 : List BaseRow := bases51 ++ bases52

private theorem okGroup51to53 : group51to53.all rowOK = true := joinedValid bases51 bases52 valid51 valid52

private def group49to53 : List BaseRow := group49to51 ++ group51to53

private theorem okGroup49to53 : group49to53.all rowOK = true := joinedValid group49to51 group51to53 okGroup49to51 okGroup51to53

private def group45to53 : List BaseRow := group45to49 ++ group49to53

private theorem okGroup45to53 : group45to53.all rowOK = true := joinedValid group45to49 group49to53 okGroup45to49 okGroup49to53

private def group53to55 : List BaseRow := bases53 ++ bases54

private theorem okGroup53to55 : group53to55.all rowOK = true := joinedValid bases53 bases54 valid53 valid54

private def group55to57 : List BaseRow := bases55 ++ bases56

private theorem okGroup55to57 : group55to57.all rowOK = true := joinedValid bases55 bases56 valid55 valid56

private def group53to57 : List BaseRow := group53to55 ++ group55to57

private theorem okGroup53to57 : group53to57.all rowOK = true := joinedValid group53to55 group55to57 okGroup53to55 okGroup55to57

private def group57to59 : List BaseRow := bases57 ++ bases58

private theorem okGroup57to59 : group57to59.all rowOK = true := joinedValid bases57 bases58 valid57 valid58

private def group59to61 : List BaseRow := bases59 ++ bases60

private theorem okGroup59to61 : group59to61.all rowOK = true := joinedValid bases59 bases60 valid59 valid60

private def group57to61 : List BaseRow := group57to59 ++ group59to61

private theorem okGroup57to61 : group57to61.all rowOK = true := joinedValid group57to59 group59to61 okGroup57to59 okGroup59to61

private def group53to61 : List BaseRow := group53to57 ++ group57to61

private theorem okGroup53to61 : group53to61.all rowOK = true := joinedValid group53to57 group57to61 okGroup53to57 okGroup57to61

private def group45to61 : List BaseRow := group45to53 ++ group53to61

private theorem okGroup45to61 : group45to61.all rowOK = true := joinedValid group45to53 group53to61 okGroup45to53 okGroup53to61

private def group30to61 : List BaseRow := group30to45 ++ group45to61

private theorem okGroup30to61 : group30to61.all rowOK = true := joinedValid group30to45 group45to61 okGroup30to45 okGroup45to61

private def allBases : List BaseRow := group0to30 ++ group30to61

private theorem validBases : allBases.all rowOK = true := joinedValid group0to30 group30to61 okGroup0to30 okGroup30to61

private def chunk0 : ℕ := eval% (paintChunk 0 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound0 : SoundAt 0 chunk0 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk1 : ℕ := eval% (paintChunk 262144 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound1 : SoundAt 262144 chunk1 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk2 : ℕ := eval% (paintChunk 524288 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound2 : SoundAt 524288 chunk2 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk3 : ℕ := eval% (paintChunk 786432 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound3 : SoundAt 786432 chunk3 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk4 : ℕ := eval% (paintChunk 1048576 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound4 : SoundAt 1048576 chunk4 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk5 : ℕ := eval% (paintChunk 1310720 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound5 : SoundAt 1310720 chunk5 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk6 : ℕ := eval% (paintChunk 1572864 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound6 : SoundAt 1572864 chunk6 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk7 : ℕ := eval% (paintChunk 1835008 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound7 : SoundAt 1835008 chunk7 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk8 : ℕ := eval% (paintChunk 2097152 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound8 : SoundAt 2097152 chunk8 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk9 : ℕ := eval% (paintChunk 2359296 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound9 : SoundAt 2359296 chunk9 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk10 : ℕ := eval% (paintChunk 2621440 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound10 : SoundAt 2621440 chunk10 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk11 : ℕ := eval% (paintChunk 2883584 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound11 : SoundAt 2883584 chunk11 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk12 : ℕ := eval% (paintChunk 3145728 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound12 : SoundAt 3145728 chunk12 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk13 : ℕ := eval% (paintChunk 3407872 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound13 : SoundAt 3407872 chunk13 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk14 : ℕ := eval% (paintChunk 3670016 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound14 : SoundAt 3670016 chunk14 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk15 : ℕ := eval% (paintChunk 3932160 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound15 : SoundAt 3932160 chunk15 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk16 : ℕ := eval% (paintChunk 4194304 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound16 : SoundAt 4194304 chunk16 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk17 : ℕ := eval% (paintChunk 4456448 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound17 : SoundAt 4456448 chunk17 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk18 : ℕ := eval% (paintChunk 4718592 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound18 : SoundAt 4718592 chunk18 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk19 : ℕ := eval% (paintChunk 4980736 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound19 : SoundAt 4980736 chunk19 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk20 : ℕ := eval% (paintChunk 5242880 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound20 : SoundAt 5242880 chunk20 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk21 : ℕ := eval% (paintChunk 5505024 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound21 : SoundAt 5505024 chunk21 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk22 : ℕ := eval% (paintChunk 5767168 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound22 : SoundAt 5767168 chunk22 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk23 : ℕ := eval% (paintChunk 6029312 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound23 : SoundAt 6029312 chunk23 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk24 : ℕ := eval% (paintChunk 6291456 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound24 : SoundAt 6291456 chunk24 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk25 : ℕ := eval% (paintChunk 6553600 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound25 : SoundAt 6553600 chunk25 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk26 : ℕ := eval% (paintChunk 6815744 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound26 : SoundAt 6815744 chunk26 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk27 : ℕ := eval% (paintChunk 7077888 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound27 : SoundAt 7077888 chunk27 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk28 : ℕ := eval% (paintChunk 7340032 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound28 : SoundAt 7340032 chunk28 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk29 : ℕ := eval% (paintChunk 7602176 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound29 : SoundAt 7602176 chunk29 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk30 : ℕ := eval% (paintChunk 7864320 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound30 : SoundAt 7864320 chunk30 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk31 : ℕ := eval% (paintChunk 8126464 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound31 : SoundAt 8126464 chunk31 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk32 : ℕ := eval% (paintChunk 8388608 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound32 : SoundAt 8388608 chunk32 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk33 : ℕ := eval% (paintChunk 8650752 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound33 : SoundAt 8650752 chunk33 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk34 : ℕ := eval% (paintChunk 8912896 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound34 : SoundAt 8912896 chunk34 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk35 : ℕ := eval% (paintChunk 9175040 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound35 : SoundAt 9175040 chunk35 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk36 : ℕ := eval% (paintChunk 9437184 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound36 : SoundAt 9437184 chunk36 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk37 : ℕ := eval% (paintChunk 9699328 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound37 : SoundAt 9699328 chunk37 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk38 : ℕ := eval% (paintChunk 9961472 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound38 : SoundAt 9961472 chunk38 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk39 : ℕ := eval% (paintChunk 10223616 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound39 : SoundAt 10223616 chunk39 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk40 : ℕ := eval% (paintChunk 10485760 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound40 : SoundAt 10485760 chunk40 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk41 : ℕ := eval% (paintChunk 10747904 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound41 : SoundAt 10747904 chunk41 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk42 : ℕ := eval% (paintChunk 11010048 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound42 : SoundAt 11010048 chunk42 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk43 : ℕ := eval% (paintChunk 11272192 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound43 : SoundAt 11272192 chunk43 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk44 : ℕ := eval% (paintChunk 11534336 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound44 : SoundAt 11534336 chunk44 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk45 : ℕ := eval% (paintChunk 11796480 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound45 : SoundAt 11796480 chunk45 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk46 : ℕ := eval% (paintChunk 12058624 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound46 : SoundAt 12058624 chunk46 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk47 : ℕ := eval% (paintChunk 12320768 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound47 : SoundAt 12320768 chunk47 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk48 : ℕ := eval% (paintChunk 12582912 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound48 : SoundAt 12582912 chunk48 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk49 : ℕ := eval% (paintChunk 12845056 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound49 : SoundAt 12845056 chunk49 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk50 : ℕ := eval% (paintChunk 13107200 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound50 : SoundAt 13107200 chunk50 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk51 : ℕ := eval% (paintChunk 13369344 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound51 : SoundAt 13369344 chunk51 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk52 : ℕ := eval% (paintChunk 13631488 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound52 : SoundAt 13631488 chunk52 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk53 : ℕ := eval% (paintChunk 13893632 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound53 : SoundAt 13893632 chunk53 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk54 : ℕ := eval% (paintChunk 14155776 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound54 : SoundAt 14155776 chunk54 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk55 : ℕ := eval% (paintChunk 14417920 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound55 : SoundAt 14417920 chunk55 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk56 : ℕ := eval% (paintChunk 14680064 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound56 : SoundAt 14680064 chunk56 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk57 : ℕ := eval% (paintChunk 14942208 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound57 : SoundAt 14942208 chunk57 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk58 : ℕ := eval% (paintChunk 15204352 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound58 : SoundAt 15204352 chunk58 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk59 : ℕ := eval% (paintChunk 15466496 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound59 : SoundAt 15466496 chunk59 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk60 : ℕ := eval% (paintChunk 15728640 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound60 : SoundAt 15728640 chunk60 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk61 : ℕ := eval% (paintChunk 15990784 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound61 : SoundAt 15990784 chunk61 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk62 : ℕ := eval% (paintChunk 16252928 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound62 : SoundAt 16252928 chunk62 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk63 : ℕ := eval% (paintChunk 16515072 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound63 : SoundAt 16515072 chunk63 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk64 : ℕ := eval% (paintChunk 16777216 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound64 : SoundAt 16777216 chunk64 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk65 : ℕ := eval% (paintChunk 17039360 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound65 : SoundAt 17039360 chunk65 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk66 : ℕ := eval% (paintChunk 17301504 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound66 : SoundAt 17301504 chunk66 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk67 : ℕ := eval% (paintChunk 17563648 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound67 : SoundAt 17563648 chunk67 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk68 : ℕ := eval% (paintChunk 17825792 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound68 : SoundAt 17825792 chunk68 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk69 : ℕ := eval% (paintChunk 18087936 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound69 : SoundAt 18087936 chunk69 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk70 : ℕ := eval% (paintChunk 18350080 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound70 : SoundAt 18350080 chunk70 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk71 : ℕ := eval% (paintChunk 18612224 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound71 : SoundAt 18612224 chunk71 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk72 : ℕ := eval% (paintChunk 18874368 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound72 : SoundAt 18874368 chunk72 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk73 : ℕ := eval% (paintChunk 19136512 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound73 : SoundAt 19136512 chunk73 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk74 : ℕ := eval% (paintChunk 19398656 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound74 : SoundAt 19398656 chunk74 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk75 : ℕ := eval% (paintChunk 19660800 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound75 : SoundAt 19660800 chunk75 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk76 : ℕ := eval% (paintChunk 19922944 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound76 : SoundAt 19922944 chunk76 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk77 : ℕ := eval% (paintChunk 20185088 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound77 : SoundAt 20185088 chunk77 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk78 : ℕ := eval% (paintChunk 20447232 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound78 : SoundAt 20447232 chunk78 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk79 : ℕ := eval% (paintChunk 20709376 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound79 : SoundAt 20709376 chunk79 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk80 : ℕ := eval% (paintChunk 20971520 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound80 : SoundAt 20971520 chunk80 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk81 : ℕ := eval% (paintChunk 21233664 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound81 : SoundAt 21233664 chunk81 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk82 : ℕ := eval% (paintChunk 21495808 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound82 : SoundAt 21495808 chunk82 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk83 : ℕ := eval% (paintChunk 21757952 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound83 : SoundAt 21757952 chunk83 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk84 : ℕ := eval% (paintChunk 22020096 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound84 : SoundAt 22020096 chunk84 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk85 : ℕ := eval% (paintChunk 22282240 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound85 : SoundAt 22282240 chunk85 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk86 : ℕ := eval% (paintChunk 22544384 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound86 : SoundAt 22544384 chunk86 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk87 : ℕ := eval% (paintChunk 22806528 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound87 : SoundAt 22806528 chunk87 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk88 : ℕ := eval% (paintChunk 23068672 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound88 : SoundAt 23068672 chunk88 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk89 : ℕ := eval% (paintChunk 23330816 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound89 : SoundAt 23330816 chunk89 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk90 : ℕ := eval% (paintChunk 23592960 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound90 : SoundAt 23592960 chunk90 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def chunk91 : ℕ := eval% (paintChunk 23855104 262144 0 allBases)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sound91 : SoundAt 23855104 chunk91 :=
  checkedChunk (w := 262144) validBases (by decide +kernel)

private def atlas : (j : ℕ) → {a : ℕ // SoundAt (j*262144) a}
  | 0 => ⟨chunk0,sound0⟩
  | 1 => ⟨chunk1,sound1⟩
  | 2 => ⟨chunk2,sound2⟩
  | 3 => ⟨chunk3,sound3⟩
  | 4 => ⟨chunk4,sound4⟩
  | 5 => ⟨chunk5,sound5⟩
  | 6 => ⟨chunk6,sound6⟩
  | 7 => ⟨chunk7,sound7⟩
  | 8 => ⟨chunk8,sound8⟩
  | 9 => ⟨chunk9,sound9⟩
  | 10 => ⟨chunk10,sound10⟩
  | 11 => ⟨chunk11,sound11⟩
  | 12 => ⟨chunk12,sound12⟩
  | 13 => ⟨chunk13,sound13⟩
  | 14 => ⟨chunk14,sound14⟩
  | 15 => ⟨chunk15,sound15⟩
  | 16 => ⟨chunk16,sound16⟩
  | 17 => ⟨chunk17,sound17⟩
  | 18 => ⟨chunk18,sound18⟩
  | 19 => ⟨chunk19,sound19⟩
  | 20 => ⟨chunk20,sound20⟩
  | 21 => ⟨chunk21,sound21⟩
  | 22 => ⟨chunk22,sound22⟩
  | 23 => ⟨chunk23,sound23⟩
  | 24 => ⟨chunk24,sound24⟩
  | 25 => ⟨chunk25,sound25⟩
  | 26 => ⟨chunk26,sound26⟩
  | 27 => ⟨chunk27,sound27⟩
  | 28 => ⟨chunk28,sound28⟩
  | 29 => ⟨chunk29,sound29⟩
  | 30 => ⟨chunk30,sound30⟩
  | 31 => ⟨chunk31,sound31⟩
  | 32 => ⟨chunk32,sound32⟩
  | 33 => ⟨chunk33,sound33⟩
  | 34 => ⟨chunk34,sound34⟩
  | 35 => ⟨chunk35,sound35⟩
  | 36 => ⟨chunk36,sound36⟩
  | 37 => ⟨chunk37,sound37⟩
  | 38 => ⟨chunk38,sound38⟩
  | 39 => ⟨chunk39,sound39⟩
  | 40 => ⟨chunk40,sound40⟩
  | 41 => ⟨chunk41,sound41⟩
  | 42 => ⟨chunk42,sound42⟩
  | 43 => ⟨chunk43,sound43⟩
  | 44 => ⟨chunk44,sound44⟩
  | 45 => ⟨chunk45,sound45⟩
  | 46 => ⟨chunk46,sound46⟩
  | 47 => ⟨chunk47,sound47⟩
  | 48 => ⟨chunk48,sound48⟩
  | 49 => ⟨chunk49,sound49⟩
  | 50 => ⟨chunk50,sound50⟩
  | 51 => ⟨chunk51,sound51⟩
  | 52 => ⟨chunk52,sound52⟩
  | 53 => ⟨chunk53,sound53⟩
  | 54 => ⟨chunk54,sound54⟩
  | 55 => ⟨chunk55,sound55⟩
  | 56 => ⟨chunk56,sound56⟩
  | 57 => ⟨chunk57,sound57⟩
  | 58 => ⟨chunk58,sound58⟩
  | 59 => ⟨chunk59,sound59⟩
  | 60 => ⟨chunk60,sound60⟩
  | 61 => ⟨chunk61,sound61⟩
  | 62 => ⟨chunk62,sound62⟩
  | 63 => ⟨chunk63,sound63⟩
  | 64 => ⟨chunk64,sound64⟩
  | 65 => ⟨chunk65,sound65⟩
  | 66 => ⟨chunk66,sound66⟩
  | 67 => ⟨chunk67,sound67⟩
  | 68 => ⟨chunk68,sound68⟩
  | 69 => ⟨chunk69,sound69⟩
  | 70 => ⟨chunk70,sound70⟩
  | 71 => ⟨chunk71,sound71⟩
  | 72 => ⟨chunk72,sound72⟩
  | 73 => ⟨chunk73,sound73⟩
  | 74 => ⟨chunk74,sound74⟩
  | 75 => ⟨chunk75,sound75⟩
  | 76 => ⟨chunk76,sound76⟩
  | 77 => ⟨chunk77,sound77⟩
  | 78 => ⟨chunk78,sound78⟩
  | 79 => ⟨chunk79,sound79⟩
  | 80 => ⟨chunk80,sound80⟩
  | 81 => ⟨chunk81,sound81⟩
  | 82 => ⟨chunk82,sound82⟩
  | 83 => ⟨chunk83,sound83⟩
  | 84 => ⟨chunk84,sound84⟩
  | 85 => ⟨chunk85,sound85⟩
  | 86 => ⟨chunk86,sound86⟩
  | 87 => ⟨chunk87,sound87⟩
  | 88 => ⟨chunk88,sound88⟩
  | 89 => ⟨chunk89,sound89⟩
  | 90 => ⟨chunk90,sound90⟩
  | 91 => ⟨chunk91,sound91⟩
  | _ => ⟨0,by intro i hi; simp at hi⟩

private def practicalChunk (j : ℕ) := (atlas j).val

private theorem chunkSound (j : ℕ) : SoundAt (j*262144) (practicalChunk j) := (atlas j).property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win0 : Window 106879 262144 :=
  window_checked (k := 3) (count := 246) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win1 : Window 369023 262144 :=
  window_checked (k := 99) (count := 226) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win2 : Window 631167 262144 :=
  window_checked (k := 153) (count := 234) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win3 : Window 893311 262144 :=
  window_checked (k := 204) (count := 236) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win4 : Window 1155455 262144 :=
  window_checked (k := 233) (count := 254) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win5 : Window 1417599 262144 :=
  window_checked (k := 181) (count := 349) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win6 : Window 1679743 262144 :=
  window_checked (k := 275) (count := 295) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win7 : Window 1941887 262144 :=
  window_checked (k := 411) (count := 196) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win8 : Window 2204031 262144 :=
  window_checked (k := 399) (count := 243) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win9 : Window 2466175 262144 :=
  window_checked (k := 454) (count := 221) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win10 : Window 2728319 262144 :=
  window_checked (k := 508) (count := 199) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win11 : Window 2990463 262144 :=
  window_checked (k := 509) (count := 228) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win12 : Window 3252607 262144 :=
  window_checked (k := 455) (count := 311) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win13 : Window 3514751 262144 :=
  window_checked (k := 540) (count := 254) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win14 : Window 3776895 262144 :=
  window_checked (k := 592) (count := 229) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win15 : Window 4039039 262144 :=
  window_checked (k := 606) (count := 242) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win16 : Window 4301183 262144 :=
  window_checked (k := 616) (count := 257) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win17 : Window 4563327 262144 :=
  window_checked (k := 617) (count := 281) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win18 : Window 4825471 262144 :=
  window_checked (k := 693) (count := 229) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win19 : Window 5087615 262144 :=
  window_checked (k := 710) (count := 235) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win20 : Window 5349759 262144 :=
  window_checked (k := 704) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win21 : Window 5611903 262144 :=
  window_checked (k := 694) (count := 296) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win22 : Window 5874047 262144 :=
  window_checked (k := 752) (count := 260) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win23 : Window 6136191 262144 :=
  window_checked (k := 702) (count := 332) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win24 : Window 6398335 262144 :=
  window_checked (k := 824) (count := 231) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win25 : Window 6660479 262144 :=
  window_checked (k := 803) (count := 272) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win26 : Window 6922623 262144 :=
  window_checked (k := 720) (count := 375) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win27 : Window 7184767 262144 :=
  window_checked (k := 808) (count := 307) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win28 : Window 7446911 262144 :=
  window_checked (k := 773) (count := 361) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win29 : Window 7709055 262144 :=
  window_checked (k := 909) (count := 245) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win30 : Window 7971199 262144 :=
  window_checked (k := 797) (count := 375) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win31 : Window 8233343 262144 :=
  window_checked (k := 956) (count := 235) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win32 : Window 8495487 262144 :=
  window_checked (k := 973) (count := 236) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win33 : Window 8757631 262144 :=
  window_checked (k := 862) (count := 365) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win34 : Window 9019775 262144 :=
  window_checked (k := 908) (count := 337) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win35 : Window 9281919 262144 :=
  window_checked (k := 969) (count := 293) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win36 : Window 9544063 262144 :=
  window_checked (k := 866) (count := 413) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win37 : Window 9806207 262144 :=
  window_checked (k := 981) (count := 315) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win38 : Window 10068351 262144 :=
  window_checked (k := 978) (count := 335) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win39 : Window 10330495 262144 :=
  window_checked (k := 1059) (count := 271) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win40 : Window 10592639 262144 :=
  window_checked (k := 1071) (count := 275) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win41 : Window 10854783 262144 :=
  window_checked (k := 1099) (count := 263) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win42 : Window 11116927 262144 :=
  window_checked (k := 1154) (count := 224) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win43 : Window 11379071 262144 :=
  window_checked (k := 1089) (count := 305) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win44 : Window 11641215 262144 :=
  window_checked (k := 1115) (count := 294) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win45 : Window 11903359 262144 :=
  window_checked (k := 1060) (count := 365) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win46 : Window 12165503 262144 :=
  window_checked (k := 1134) (count := 306) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win47 : Window 12427647 262144 :=
  window_checked (k := 1196) (count := 259) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win48 : Window 12689791 262144 :=
  window_checked (k := 1240) (count := 230) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win49 : Window 12951935 262144 :=
  window_checked (k := 1244) (count := 241) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win50 : Window 13214079 262144 :=
  window_checked (k := 1201) (count := 299) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win51 : Window 13476223 262144 :=
  window_checked (k := 1137) (count := 377) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win52 : Window 13738367 262144 :=
  window_checked (k := 1220) (count := 308) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win53 : Window 14000511 262144 :=
  window_checked (k := 1212) (count := 331) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win54 : Window 14262655 262144 :=
  window_checked (k := 1326) (count := 231) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win55 : Window 14524799 262144 :=
  window_checked (k := 1255) (count := 316) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win56 : Window 14786943 262144 :=
  window_checked (k := 1350) (count := 235) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win57 : Window 15049087 262144 :=
  window_checked (k := 1375) (count := 223) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win58 : Window 15311231 262144 :=
  window_checked (k := 1378) (count := 234) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win59 : Window 15573375 262144 :=
  window_checked (k := 1420) (count := 205) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win60 : Window 15835519 262144 :=
  window_checked (k := 1372) (count := 267) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win61 : Window 16097663 262144 :=
  window_checked (k := 1429) (count := 223) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win62 : Window 16359807 262144 :=
  window_checked (k := 1356) (count := 309) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win63 : Window 16621951 262144 :=
  window_checked (k := 1211) (count := 467) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win64 : Window 16884095 262144 :=
  window_checked (k := 1472) (count := 219) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win65 : Window 17146239 262144 :=
  window_checked (k := 1453) (count := 251) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win66 : Window 17408383 262144 :=
  window_checked (k := 1455) (count := 262) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win67 : Window 17670527 262144 :=
  window_checked (k := 1457) (count := 273) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win68 : Window 17932671 262144 :=
  window_checked (k := 1334) (count := 408) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win69 : Window 18194815 262144 :=
  window_checked (k := 1498) (count := 257) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win70 : Window 18456959 262144 :=
  window_checked (k := 1552) (count := 215) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win71 : Window 18719103 262144 :=
  window_checked (k := 1548) (count := 232) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win72 : Window 18981247 262144 :=
  window_checked (k := 1504) (count := 288) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win73 : Window 19243391 262144 :=
  window_checked (k := 1607) (count := 197) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win74 : Window 19505535 262144 :=
  window_checked (k := 1598) (count := 218) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win75 : Window 19767679 262144 :=
  window_checked (k := 1307) (count := 521) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win76 : Window 20029823 262144 :=
  window_checked (k := 1520) (count := 320) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win77 : Window 20291967 262144 :=
  window_checked (k := 1516) (count := 336) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win78 : Window 20554111 262144 :=
  window_checked (k := 1606) (count := 258) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win79 : Window 20816255 262144 :=
  window_checked (k := 1615) (count := 260) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win80 : Window 21078399 262144 :=
  window_checked (k := 1619) (count := 268) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win81 : Window 21340543 262144 :=
  window_checked (k := 1681) (count := 217) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win82 : Window 21602687 262144 :=
  window_checked (k := 1646) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win83 : Window 21864831 262144 :=
  window_checked (k := 1648) (count := 273) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win84 : Window 22126975 262144 :=
  window_checked (k := 1688) (count := 245) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win85 : Window 22389119 262144 :=
  window_checked (k := 1699) (count := 245) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win86 : Window 22651263 262144 :=
  window_checked (k := 1670) (count := 285) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win87 : Window 22913407 262144 :=
  window_checked (k := 1657) (count := 309) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win88 : Window 23175551 262144 :=
  window_checked (k := 1660) (count := 317) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win89 : Window 23437695 262144 :=
  window_checked (k := 1676) (count := 312) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win90 : Window 23699839 262144 :=
  window_checked (k := 1715) (count := 284) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win91 : Window 23961983 262144 :=
  window_checked (k := 1779) (count := 231) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win92 : Window 24224127 262144 :=
  window_checked (k := 1760) (count := 261) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win93 : Window 24486271 262144 :=
  window_checked (k := 1745) (count := 287) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win94 : Window 24748415 262144 :=
  window_checked (k := 1774) (count := 269) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win95 : Window 25010559 262144 :=
  window_checked (k := 1830) (count := 223) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win96 : Window 25272703 262144 :=
  window_checked (k := 1699) (count := 365) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win97 : Window 25534847 262144 :=
  window_checked (k := 1831) (count := 243) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win98 : Window 25796991 262144 :=
  window_checked (k := 1838) (count := 247) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win99 : Window 26059135 262144 :=
  window_checked (k := 1709) (count := 386) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win100 : Window 26321279 262144 :=
  window_checked (k := 1871) (count := 235) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win101 : Window 26583423 262144 :=
  window_checked (k := 1792) (count := 324) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win102 : Window 26845567 262144 :=
  window_checked (k := 1744) (count := 382) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win103 : Window 27107711 262144 :=
  window_checked (k := 1905) (count := 232) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win104 : Window 27369855 262144 :=
  window_checked (k := 1909) (count := 238) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win105 : Window 27631999 262144 :=
  window_checked (k := 1833) (count := 324) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win106 : Window 27894143 262144 :=
  window_checked (k := 1922) (count := 245) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win107 : Window 28156287 262144 :=
  window_checked (k := 1868) (count := 309) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win108 : Window 28418431 262144 :=
  window_checked (k := 1942) (count := 245) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win109 : Window 28680575 262144 :=
  window_checked (k := 1957) (count := 240) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win110 : Window 28942719 262144 :=
  window_checked (k := 1852) (count := 355) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win111 : Window 29204863 262144 :=
  window_checked (k := 1971) (count := 246) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win112 : Window 29467007 262144 :=
  window_checked (k := 1816) (count := 411) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win113 : Window 29729151 262144 :=
  window_checked (k := 1932) (count := 305) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win114 : Window 29991295 262144 :=
  window_checked (k := 2021) (count := 225) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win115 : Window 30253439 262144 :=
  window_checked (k := 1993) (count := 263) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win116 : Window 30515583 262144 :=
  window_checked (k := 2043) (count := 223) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win117 : Window 30777727 262144 :=
  window_checked (k := 1931) (count := 344) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win118 : Window 31039871 262144 :=
  window_checked (k := 2025) (count := 260) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win119 : Window 31302015 262144 :=
  window_checked (k := 2036) (count := 259) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win120 : Window 31564159 262144 :=
  window_checked (k := 2062) (count := 242) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win121 : Window 31826303 262144 :=
  window_checked (k := 2050) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win122 : Window 32088447 262144 :=
  window_checked (k := 2030) (count := 293) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win123 : Window 32350591 262144 :=
  window_checked (k := 2084) (count := 248) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win124 : Window 32612735 262144 :=
  window_checked (k := 2078) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win125 : Window 32874879 262144 :=
  window_checked (k := 2014) (count := 337) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win126 : Window 33137023 262144 :=
  window_checked (k := 2070) (count := 290) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win127 : Window 33399167 262144 :=
  window_checked (k := 1952) (count := 418) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win128 : Window 33661311 262144 :=
  window_checked (k := 2060) (count := 319) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win129 : Window 33923455 262144 :=
  window_checked (k := 2192) (count := 196) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win130 : Window 34185599 262144 :=
  window_checked (k := 2124) (count := 273) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win131 : Window 34447743 262144 :=
  window_checked (k := 1963) (count := 443) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win132 : Window 34709887 262144 :=
  window_checked (k := 2158) (count := 257) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win133 : Window 34972031 262144 :=
  window_checked (k := 2174) (count := 250) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win134 : Window 35234175 262144 :=
  window_checked (k := 2007) (count := 426) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win135 : Window 35496319 262144 :=
  window_checked (k := 2050) (count := 392) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win136 : Window 35758463 262144 :=
  window_checked (k := 2162) (count := 289) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win137 : Window 36020607 262144 :=
  window_checked (k := 2018) (count := 442) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win138 : Window 36282751 262144 :=
  window_checked (k := 2108) (count := 361) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win139 : Window 36544895 262144 :=
  window_checked (k := 2232) (count := 246) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win140 : Window 36807039 262144 :=
  window_checked (k := 2132) (count := 355) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win141 : Window 37069183 262144 :=
  window_checked (k := 2234) (count := 261) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win142 : Window 37331327 262144 :=
  window_checked (k := 2202) (count := 302) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win143 : Window 37593471 262144 :=
  window_checked (k := 2222) (count := 291) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win144 : Window 37855615 262144 :=
  window_checked (k := 2246) (count := 275) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win145 : Window 38117759 262144 :=
  window_checked (k := 2277) (count := 253) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win146 : Window 38379903 262144 :=
  window_checked (k := 2297) (count := 242) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win147 : Window 38642047 262144 :=
  window_checked (k := 2180) (count := 367) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win148 : Window 38904191 262144 :=
  window_checked (k := 2181) (count := 375) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win149 : Window 39166335 262144 :=
  window_checked (k := 2300) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win150 : Window 39428479 262144 :=
  window_checked (k := 2247) (count := 326) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win151 : Window 39690623 262144 :=
  window_checked (k := 2226) (count := 355) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win152 : Window 39952767 262144 :=
  window_checked (k := 2284) (count := 306) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win153 : Window 40214911 262144 :=
  window_checked (k := 2335) (count := 263) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win154 : Window 40477055 262144 :=
  window_checked (k := 2298) (count := 309) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win155 : Window 40739199 262144 :=
  window_checked (k := 2184) (count := 431) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win156 : Window 41001343 262144 :=
  window_checked (k := 2344) (count := 279) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win157 : Window 41263487 262144 :=
  window_checked (k := 2364) (count := 268) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win158 : Window 41525631 262144 :=
  window_checked (k := 2244) (count := 396) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win159 : Window 41787775 262144 :=
  window_checked (k := 2320) (count := 328) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win160 : Window 42049919 262144 :=
  window_checked (k := 2392) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win161 : Window 42312063 262144 :=
  window_checked (k := 2249) (count := 416) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win162 : Window 42574207 262144 :=
  window_checked (k := 2383) (count := 290) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win163 : Window 42836351 262144 :=
  window_checked (k := 2241) (count := 440) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win164 : Window 43098495 262144 :=
  window_checked (k := 2378) (count := 311) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win165 : Window 43360639 262144 :=
  window_checked (k := 2445) (count := 252) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win166 : Window 43622783 262144 :=
  window_checked (k := 2428) (count := 277) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win167 : Window 43884927 262144 :=
  window_checked (k := 2443) (count := 270) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win168 : Window 44147071 262144 :=
  window_checked (k := 2424) (count := 297) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win169 : Window 44409215 262144 :=
  window_checked (k := 2462) (count := 268) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win170 : Window 44671359 262144 :=
  window_checked (k := 2469) (count := 269) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win171 : Window 44933503 262144 :=
  window_checked (k := 2472) (count := 273) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win172 : Window 45195647 262144 :=
  window_checked (k := 2519) (count := 234) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win173 : Window 45457791 262144 :=
  window_checked (k := 2444) (count := 317) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win174 : Window 45719935 262144 :=
  window_checked (k := 2479) (count := 290) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win175 : Window 45982079 262144 :=
  window_checked (k := 2509) (count := 268) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win176 : Window 46244223 262144 :=
  window_checked (k := 2518) (count := 267) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win177 : Window 46506367 262144 :=
  window_checked (k := 2533) (count := 260) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win178 : Window 46768511 262144 :=
  window_checked (k := 2428) (count := 373) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win179 : Window 47030655 262144 :=
  window_checked (k := 2523) (count := 285) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win180 : Window 47292799 262144 :=
  window_checked (k := 2508) (count := 308) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win181 : Window 47554943 262144 :=
  window_checked (k := 2382) (count := 442) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win182 : Window 47817087 262144 :=
  window_checked (k := 2553) (count := 279) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win183 : Window 48079231 262144 :=
  window_checked (k := 2572) (count := 267) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win184 : Window 48341375 262144 :=
  window_checked (k := 2583) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win185 : Window 48603519 262144 :=
  window_checked (k := 2604) (count := 251) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win186 : Window 48865663 262144 :=
  window_checked (k := 2506) (count := 356) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win187 : Window 49127807 262144 :=
  window_checked (k := 2623) (count := 247) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win188 : Window 49389951 262144 :=
  window_checked (k := 2605) (count := 273) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win189 : Window 49652095 262144 :=
  window_checked (k := 2644) (count := 241) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win190 : Window 49914239 262144 :=
  window_checked (k := 2600) (count := 293) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win191 : Window 50176383 262144 :=
  window_checked (k := 2506) (count := 394) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win192 : Window 50438527 262144 :=
  window_checked (k := 2621) (count := 287) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win193 : Window 50700671 262144 :=
  window_checked (k := 2628) (count := 287) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win194 : Window 50962815 262144 :=
  window_checked (k := 2600) (count := 323) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win195 : Window 51224959 262144 :=
  window_checked (k := 2615) (count := 315) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win196 : Window 51487103 262144 :=
  window_checked (k := 2641) (count := 297) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win197 : Window 51749247 262144 :=
  window_checked (k := 2616) (count := 329) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win198 : Window 52011391 262144 :=
  window_checked (k := 2694) (count := 259) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win199 : Window 52273535 262144 :=
  window_checked (k := 2697) (count := 263) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win200 : Window 52535679 262144 :=
  window_checked (k := 2710) (count := 257) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win201 : Window 52797823 262144 :=
  window_checked (k := 2687) (count := 288) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win202 : Window 53059967 262144 :=
  window_checked (k := 2717) (count := 265) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win203 : Window 53322111 262144 :=
  window_checked (k := 2611) (count := 378) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win204 : Window 53584255 262144 :=
  window_checked (k := 2636) (count := 361) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win205 : Window 53846399 262144 :=
  window_checked (k := 2693) (count := 311) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win206 : Window 54108543 262144 :=
  window_checked (k := 2714) (count := 297) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win207 : Window 54370687 262144 :=
  window_checked (k := 2693) (count := 325) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win208 : Window 54632831 262144 :=
  window_checked (k := 2745) (count := 281) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win209 : Window 54894975 262144 :=
  window_checked (k := 2619) (count := 414) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win210 : Window 55157119 262144 :=
  window_checked (k := 2731) (count := 309) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win211 : Window 55419263 262144 :=
  window_checked (k := 2709) (count := 338) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win212 : Window 55681407 262144 :=
  window_checked (k := 2754) (count := 300) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win213 : Window 55943551 262144 :=
  window_checked (k := 2622) (count := 440) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win214 : Window 56205695 262144 :=
  window_checked (k := 2696) (count := 373) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win215 : Window 56467839 262144 :=
  window_checked (k := 2771) (count := 305) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win216 : Window 56729983 262144 :=
  window_checked (k := 2793) (count := 290) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win217 : Window 56992127 262144 :=
  window_checked (k := 2722) (count := 368) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win218 : Window 57254271 262144 :=
  window_checked (k := 2812) (count := 285) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win219 : Window 57516415 262144 :=
  window_checked (k := 2838) (count := 266) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win220 : Window 57778559 262144 :=
  window_checked (k := 2710) (count := 401) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win221 : Window 58040703 262144 :=
  window_checked (k := 2768) (count := 350) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win222 : Window 58302847 262144 :=
  window_checked (k := 2846) (count := 279) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win223 : Window 58564991 262144 :=
  window_checked (k := 2871) (count := 261) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win224 : Window 58827135 262144 :=
  window_checked (k := 2878) (count := 261) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win225 : Window 59089279 262144 :=
  window_checked (k := 2735) (count := 411) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win226 : Window 59351423 262144 :=
  window_checked (k := 2843) (count := 310) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win227 : Window 59613567 262144 :=
  window_checked (k := 2886) (count := 274) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win228 : Window 59875711 262144 :=
  window_checked (k := 2913) (count := 254) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win229 : Window 60137855 262144 :=
  window_checked (k := 2814) (count := 360) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win230 : Window 60399999 262144 :=
  window_checked (k := 2897) (count := 284) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win231 : Window 60662143 262144 :=
  window_checked (k := 2886) (count := 301) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win232 : Window 60924287 262144 :=
  window_checked (k := 2874) (count := 320) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win233 : Window 61186431 262144 :=
  window_checked (k := 2825) (count := 376) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win234 : Window 61448575 262144 :=
  window_checked (k := 2890) (count := 318) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win235 : Window 61710719 262144 :=
  window_checked (k := 2919) (count := 296) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win236 : Window 61972863 262144 :=
  window_checked (k := 2897) (count := 325) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win237 : Window 62235007 262144 :=
  window_checked (k := 2922) (count := 306) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win238 : Window 62497151 262144 :=
  window_checked (k := 2987) (count := 248) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win239 : Window 62759295 262144 :=
  window_checked (k := 2879) (count := 363) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win240 : Window 63021439 262144 :=
  window_checked (k := 2764) (count := 485) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win241 : Window 63283583 262144 :=
  window_checked (k := 2914) (count := 341) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win242 : Window 63545727 262144 :=
  window_checked (k := 2922) (count := 340) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win243 : Window 63807871 262144 :=
  window_checked (k := 2961) (count := 308) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win244 : Window 64070015 262144 :=
  window_checked (k := 2911) (count := 364) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win245 : Window 64332159 262144 :=
  window_checked (k := 3036) (count := 246) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win246 : Window 64594303 262144 :=
  window_checked (k := 2831) (count := 458) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win247 : Window 64856447 262144 :=
  window_checked (k := 3020) (count := 275) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win248 : Window 65118591 262144 :=
  window_checked (k := 2950) (count := 352) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win249 : Window 65380735 262144 :=
  window_checked (k := 3035) (count := 274) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win250 : Window 65642879 262144 :=
  window_checked (k := 2981) (count := 334) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win251 : Window 65905023 262144 :=
  window_checked (k := 3026) (count := 296) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win252 : Window 66167167 262144 :=
  window_checked (k := 3046) (count := 282) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win253 : Window 66429311 262144 :=
  window_checked (k := 3002) (count := 333) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win254 : Window 66691455 262144 :=
  window_checked (k := 3071) (count := 270) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win255 : Window 66953599 262144 :=
  window_checked (k := 3036) (count := 312) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win256 : Window 67215743 262144 :=
  window_checked (k := 3009) (count := 345) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win257 : Window 67477887 262144 :=
  window_checked (k := 3084) (count := 277) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win258 : Window 67740031 262144 :=
  window_checked (k := 2840) (count := 527) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win259 : Window 68002175 262144 :=
  window_checked (k := 3009) (count := 365) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win260 : Window 68264319 262144 :=
  window_checked (k := 2969) (count := 411) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win261 : Window 68526463 262144 :=
  window_checked (k := 3075) (count := 312) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win262 : Window 68788607 262144 :=
  window_checked (k := 3103) (count := 290) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win263 : Window 69050751 262144 :=
  window_checked (k := 3182) (count := 218) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win264 : Window 69312895 262144 :=
  window_checked (k := 3108) (count := 298) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win265 : Window 69575039 262144 :=
  window_checked (k := 3133) (count := 280) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win266 : Window 69837183 262144 :=
  window_checked (k := 3166) (count := 253) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win267 : Window 70099327 262144 :=
  window_checked (k := 3076) (count := 349) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win268 : Window 70361471 262144 :=
  window_checked (k := 3198) (count := 234) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win269 : Window 70623615 262144 :=
  window_checked (k := 3129) (count := 309) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win270 : Window 70885759 262144 :=
  window_checked (k := 3084) (count := 360) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win271 : Window 71147903 262144 :=
  window_checked (k := 3197) (count := 254) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win272 : Window 71410047 262144 :=
  window_checked (k := 3153) (count := 304) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win273 : Window 71672191 262144 :=
  window_checked (k := 3116) (count := 347) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win274 : Window 71934335 262144 :=
  window_checked (k := 3162) (count := 308) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win275 : Window 72196479 262144 :=
  window_checked (k := 3224) (count := 252) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win276 : Window 72458623 262144 :=
  window_checked (k := 3165) (count := 317) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win277 : Window 72720767 262144 :=
  window_checked (k := 3240) (count := 249) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win278 : Window 72982911 262144 :=
  window_checked (k := 3229) (count := 266) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win279 : Window 73245055 262144 :=
  window_checked (k := 3244) (count := 257) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win280 : Window 73507199 262144 :=
  window_checked (k := 3045) (count := 462) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win281 : Window 73769343 262144 :=
  window_checked (k := 3208) (count := 306) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win282 : Window 74031487 262144 :=
  window_checked (k := 3168) (count := 352) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win283 : Window 74293631 262144 :=
  window_checked (k := 3129) (count := 397) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win284 : Window 74555775 262144 :=
  window_checked (k := 3250) (count := 282) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win285 : Window 74817919 262144 :=
  window_checked (k := 3270) (count := 268) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win286 : Window 75080063 262144 :=
  window_checked (k := 3281) (count := 264) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win287 : Window 75342207 262144 :=
  window_checked (k := 3156) (count := 395) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win288 : Window 75604351 262144 :=
  window_checked (k := 3195) (count := 362) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win289 : Window 75866495 262144 :=
  window_checked (k := 3262) (count := 301) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win290 : Window 76128639 262144 :=
  window_checked (k := 3207) (count := 362) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win291 : Window 76390783 262144 :=
  window_checked (k := 3228) (count := 347) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win292 : Window 76652927 262144 :=
  window_checked (k := 3275) (count := 306) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win293 : Window 76915071 262144 :=
  window_checked (k := 3228) (count := 359) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win294 : Window 77177215 262144 :=
  window_checked (k := 3328) (count := 265) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win295 : Window 77439359 262144 :=
  window_checked (k := 3334) (count := 266) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win296 : Window 77701503 262144 :=
  window_checked (k := 3340) (count := 266) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win297 : Window 77963647 262144 :=
  window_checked (k := 3313) (count := 299) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win298 : Window 78225791 262144 :=
  window_checked (k := 3304) (count := 314) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win299 : Window 78487935 262144 :=
  window_checked (k := 3338) (count := 286) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win300 : Window 78750079 262144 :=
  window_checked (k := 3273) (count := 357) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win301 : Window 79012223 262144 :=
  window_checked (k := 3356) (count := 280) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win302 : Window 79274367 262144 :=
  window_checked (k := 3268) (count := 374) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win303 : Window 79536511 262144 :=
  window_checked (k := 3292) (count := 356) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win304 : Window 79798655 262144 :=
  window_checked (k := 3373) (count := 281) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win305 : Window 80060799 262144 :=
  window_checked (k := 3364) (count := 296) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win306 : Window 80322943 262144 :=
  window_checked (k := 3236) (count := 430) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win307 : Window 80585087 262144 :=
  window_checked (k := 3422) (count := 250) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win308 : Window 80847231 262144 :=
  window_checked (k := 3426) (count := 252) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win309 : Window 81109375 262144 :=
  window_checked (k := 3339) (count := 345) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win310 : Window 81371519 262144 :=
  window_checked (k := 3370) (count := 319) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win311 : Window 81633663 262144 :=
  window_checked (k := 3375) (count := 320) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win312 : Window 81895807 262144 :=
  window_checked (k := 3357) (count := 344) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win313 : Window 82157951 262144 :=
  window_checked (k := 3354) (count := 353) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win314 : Window 82420095 262144 :=
  window_checked (k := 3370) (count := 343) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win315 : Window 82682239 262144 :=
  window_checked (k := 3308) (count := 411) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win316 : Window 82944383 262144 :=
  window_checked (k := 3455) (count := 270) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win317 : Window 83206527 262144 :=
  window_checked (k := 3394) (count := 337) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win318 : Window 83468671 262144 :=
  window_checked (k := 3476) (count := 261) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win319 : Window 83730815 262144 :=
  window_checked (k := 3503) (count := 239) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win320 : Window 83992959 262144 :=
  window_checked (k := 3437) (count := 311) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win321 : Window 84255103 262144 :=
  window_checked (k := 3435) (count := 319) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win322 : Window 84517247 262144 :=
  window_checked (k := 3490) (count := 270) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win323 : Window 84779391 262144 :=
  window_checked (k := 3405) (count := 361) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win324 : Window 85041535 262144 :=
  window_checked (k := 3379) (count := 392) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win325 : Window 85303679 262144 :=
  window_checked (k := 3492) (count := 285) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win326 : Window 85565823 262144 :=
  window_checked (k := 3538) (count := 245) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win327 : Window 85827967 262144 :=
  window_checked (k := 3406) (count := 383) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win328 : Window 86090111 262144 :=
  window_checked (k := 3425) (count := 370) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win329 : Window 86352255 262144 :=
  window_checked (k := 3517) (count := 283) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win330 : Window 86614399 262144 :=
  window_checked (k := 3394) (count := 412) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win331 : Window 86876543 262144 :=
  window_checked (k := 3532) (count := 280) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win332 : Window 87138687 262144 :=
  window_checked (k := 3441) (count := 377) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win333 : Window 87400831 262144 :=
  window_checked (k := 3512) (count := 311) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win334 : Window 87662975 262144 :=
  window_checked (k := 3566) (count := 263) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win335 : Window 87925119 262144 :=
  window_checked (k := 3342) (count := 493) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win336 : Window 88187263 262144 :=
  window_checked (k := 3532) (count := 308) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win337 : Window 88449407 262144 :=
  window_checked (k := 3474) (count := 372) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win338 : Window 88711551 262144 :=
  window_checked (k := 3531) (count := 321) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win339 : Window 88973695 262144 :=
  window_checked (k := 3566) (count := 291) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win340 : Window 89235839 262144 :=
  window_checked (k := 3598) (count := 265) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win341 : Window 89497983 262144 :=
  window_checked (k := 3559) (count := 310) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win342 : Window 89760127 262144 :=
  window_checked (k := 3606) (count := 268) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win343 : Window 90022271 262144 :=
  window_checked (k := 3468) (count := 412) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win344 : Window 90284415 262144 :=
  window_checked (k := 3587) (count := 299) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win345 : Window 90546559 262144 :=
  window_checked (k := 3567) (count := 324) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win346 : Window 90808703 262144 :=
  window_checked (k := 3445) (count := 452) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win347 : Window 91070847 262144 :=
  window_checked (k := 3652) (count := 250) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win348 : Window 91332991 262144 :=
  window_checked (k := 3596) (count := 312) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win349 : Window 91595135 262144 :=
  window_checked (k := 3564) (count := 350) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win350 : Window 91857279 262144 :=
  window_checked (k := 3570) (count := 349) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win351 : Window 92119423 262144 :=
  window_checked (k := 3543) (count := 382) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win352 : Window 92381567 262144 :=
  window_checked (k := 3668) (count := 262) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win353 : Window 92643711 262144 :=
  window_checked (k := 3618) (count := 318) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win354 : Window 92905855 262144 :=
  window_checked (k := 3629) (count := 312) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win355 : Window 93167999 262144 :=
  window_checked (k := 3593) (count := 354) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win356 : Window 93430143 262144 :=
  window_checked (k := 3668) (count := 285) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win357 : Window 93692287 262144 :=
  window_checked (k := 3605) (count := 353) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win358 : Window 93954431 262144 :=
  window_checked (k := 3599) (count := 365) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win359 : Window 94216575 262144 :=
  window_checked (k := 3628) (count := 341) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win360 : Window 94478719 262144 :=
  window_checked (k := 3630) (count := 345) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win361 : Window 94740863 262144 :=
  window_checked (k := 3574) (count := 406) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win362 : Window 95003007 262144 :=
  window_checked (k := 3619) (count := 367) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win363 : Window 95265151 262144 :=
  window_checked (k := 3648) (count := 343) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win364 : Window 95527295 262144 :=
  window_checked (k := 3667) (count := 330) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win365 : Window 95789439 262144 :=
  window_checked (k := 3741) (count := 261) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win366 : Window 96051583 262144 :=
  window_checked (k := 3501) (count := 506) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win367 : Window 96313727 262144 :=
  window_checked (k := 3754) (count := 259) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win368 : Window 96575871 262144 :=
  window_checked (k := 3769) (count := 249) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win369 : Window 96838015 262144 :=
  window_checked (k := 3699) (count := 325) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win370 : Window 97100159 262144 :=
  window_checked (k := 3758) (count := 271) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win371 : Window 97362303 262144 :=
  window_checked (k := 3567) (count := 468) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win372 : Window 97624447 262144 :=
  window_checked (k := 3722) (count := 318) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win373 : Window 97886591 262144 :=
  window_checked (k := 3716) (count := 329) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win374 : Window 98148735 262144 :=
  window_checked (k := 3708) (count := 343) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win375 : Window 98410879 262144 :=
  window_checked (k := 3815) (count := 241) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win376 : Window 98673023 262144 :=
  window_checked (k := 3757) (count := 305) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win377 : Window 98935167 262144 :=
  window_checked (k := 3767) (count := 300) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win378 : Window 99197311 262144 :=
  window_checked (k := 3785) (count := 287) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win379 : Window 99459455 262144 :=
  window_checked (k := 3704) (count := 374) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win380 : Window 99721599 262144 :=
  window_checked (k := 3758) (count := 325) (by decide) chunkSound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem win381 : Window 99983743 16258 :=
  window_checked (k := 3912) (count := 171) (by decide) chunkSound (by decide +kernel)

private theorem range0to2 : Window 106879 524288 := mergeWindow win0 win1

private theorem range3to5 : Window 893311 524288 := mergeWindow win3 win4

private theorem range2to5 : Window 631167 786432 := mergeWindow win2 range3to5

private theorem range0to5 : Window 106879 1310720 := mergeWindow range0to2 range2to5

private theorem range6to8 : Window 1679743 524288 := mergeWindow win6 win7

private theorem range5to8 : Window 1417599 786432 := mergeWindow win5 range6to8

private theorem range9to11 : Window 2466175 524288 := mergeWindow win9 win10

private theorem range8to11 : Window 2204031 786432 := mergeWindow win8 range9to11

private theorem range5to11 : Window 1417599 1572864 := mergeWindow range5to8 range8to11

private theorem range0to11 : Window 106879 2883584 := mergeWindow range0to5 range5to11

private theorem range12to14 : Window 3252607 524288 := mergeWindow win12 win13

private theorem range11to14 : Window 2990463 786432 := mergeWindow win11 range12to14

private theorem range15to17 : Window 4039039 524288 := mergeWindow win15 win16

private theorem range14to17 : Window 3776895 786432 := mergeWindow win14 range15to17

private theorem range11to17 : Window 2990463 1572864 := mergeWindow range11to14 range14to17

private theorem range18to20 : Window 4825471 524288 := mergeWindow win18 win19

private theorem range17to20 : Window 4563327 786432 := mergeWindow win17 range18to20

private theorem range21to23 : Window 5611903 524288 := mergeWindow win21 win22

private theorem range20to23 : Window 5349759 786432 := mergeWindow win20 range21to23

private theorem range17to23 : Window 4563327 1572864 := mergeWindow range17to20 range20to23

private theorem range11to23 : Window 2990463 3145728 := mergeWindow range11to17 range17to23

private theorem range0to23 : Window 106879 6029312 := mergeWindow range0to11 range11to23

private theorem range24to26 : Window 6398335 524288 := mergeWindow win24 win25

private theorem range23to26 : Window 6136191 786432 := mergeWindow win23 range24to26

private theorem range27to29 : Window 7184767 524288 := mergeWindow win27 win28

private theorem range26to29 : Window 6922623 786432 := mergeWindow win26 range27to29

private theorem range23to29 : Window 6136191 1572864 := mergeWindow range23to26 range26to29

private theorem range30to32 : Window 7971199 524288 := mergeWindow win30 win31

private theorem range29to32 : Window 7709055 786432 := mergeWindow win29 range30to32

private theorem range33to35 : Window 8757631 524288 := mergeWindow win33 win34

private theorem range32to35 : Window 8495487 786432 := mergeWindow win32 range33to35

private theorem range29to35 : Window 7709055 1572864 := mergeWindow range29to32 range32to35

private theorem range23to35 : Window 6136191 3145728 := mergeWindow range23to29 range29to35

private theorem range36to38 : Window 9544063 524288 := mergeWindow win36 win37

private theorem range35to38 : Window 9281919 786432 := mergeWindow win35 range36to38

private theorem range39to41 : Window 10330495 524288 := mergeWindow win39 win40

private theorem range38to41 : Window 10068351 786432 := mergeWindow win38 range39to41

private theorem range35to41 : Window 9281919 1572864 := mergeWindow range35to38 range38to41

private theorem range42to44 : Window 11116927 524288 := mergeWindow win42 win43

private theorem range41to44 : Window 10854783 786432 := mergeWindow win41 range42to44

private theorem range45to47 : Window 11903359 524288 := mergeWindow win45 win46

private theorem range44to47 : Window 11641215 786432 := mergeWindow win44 range45to47

private theorem range41to47 : Window 10854783 1572864 := mergeWindow range41to44 range44to47

private theorem range35to47 : Window 9281919 3145728 := mergeWindow range35to41 range41to47

private theorem range23to47 : Window 6136191 6291456 := mergeWindow range23to35 range35to47

private theorem range0to47 : Window 106879 12320768 := mergeWindow range0to23 range23to47

private theorem range48to50 : Window 12689791 524288 := mergeWindow win48 win49

private theorem range47to50 : Window 12427647 786432 := mergeWindow win47 range48to50

private theorem range51to53 : Window 13476223 524288 := mergeWindow win51 win52

private theorem range50to53 : Window 13214079 786432 := mergeWindow win50 range51to53

private theorem range47to53 : Window 12427647 1572864 := mergeWindow range47to50 range50to53

private theorem range54to56 : Window 14262655 524288 := mergeWindow win54 win55

private theorem range53to56 : Window 14000511 786432 := mergeWindow win53 range54to56

private theorem range57to59 : Window 15049087 524288 := mergeWindow win57 win58

private theorem range56to59 : Window 14786943 786432 := mergeWindow win56 range57to59

private theorem range53to59 : Window 14000511 1572864 := mergeWindow range53to56 range56to59

private theorem range47to59 : Window 12427647 3145728 := mergeWindow range47to53 range53to59

private theorem range60to62 : Window 15835519 524288 := mergeWindow win60 win61

private theorem range59to62 : Window 15573375 786432 := mergeWindow win59 range60to62

private theorem range63to65 : Window 16621951 524288 := mergeWindow win63 win64

private theorem range62to65 : Window 16359807 786432 := mergeWindow win62 range63to65

private theorem range59to65 : Window 15573375 1572864 := mergeWindow range59to62 range62to65

private theorem range66to68 : Window 17408383 524288 := mergeWindow win66 win67

private theorem range65to68 : Window 17146239 786432 := mergeWindow win65 range66to68

private theorem range69to71 : Window 18194815 524288 := mergeWindow win69 win70

private theorem range68to71 : Window 17932671 786432 := mergeWindow win68 range69to71

private theorem range65to71 : Window 17146239 1572864 := mergeWindow range65to68 range68to71

private theorem range59to71 : Window 15573375 3145728 := mergeWindow range59to65 range65to71

private theorem range47to71 : Window 12427647 6291456 := mergeWindow range47to59 range59to71

private theorem range72to74 : Window 18981247 524288 := mergeWindow win72 win73

private theorem range71to74 : Window 18719103 786432 := mergeWindow win71 range72to74

private theorem range75to77 : Window 19767679 524288 := mergeWindow win75 win76

private theorem range74to77 : Window 19505535 786432 := mergeWindow win74 range75to77

private theorem range71to77 : Window 18719103 1572864 := mergeWindow range71to74 range74to77

private theorem range78to80 : Window 20554111 524288 := mergeWindow win78 win79

private theorem range77to80 : Window 20291967 786432 := mergeWindow win77 range78to80

private theorem range81to83 : Window 21340543 524288 := mergeWindow win81 win82

private theorem range80to83 : Window 21078399 786432 := mergeWindow win80 range81to83

private theorem range77to83 : Window 20291967 1572864 := mergeWindow range77to80 range80to83

private theorem range71to83 : Window 18719103 3145728 := mergeWindow range71to77 range77to83

private theorem range84to86 : Window 22126975 524288 := mergeWindow win84 win85

private theorem range83to86 : Window 21864831 786432 := mergeWindow win83 range84to86

private theorem range87to89 : Window 22913407 524288 := mergeWindow win87 win88

private theorem range86to89 : Window 22651263 786432 := mergeWindow win86 range87to89

private theorem range83to89 : Window 21864831 1572864 := mergeWindow range83to86 range86to89

private theorem range90to92 : Window 23699839 524288 := mergeWindow win90 win91

private theorem range89to92 : Window 23437695 786432 := mergeWindow win89 range90to92

private theorem range93to95 : Window 24486271 524288 := mergeWindow win93 win94

private theorem range92to95 : Window 24224127 786432 := mergeWindow win92 range93to95

private theorem range89to95 : Window 23437695 1572864 := mergeWindow range89to92 range92to95

private theorem range83to95 : Window 21864831 3145728 := mergeWindow range83to89 range89to95

private theorem range71to95 : Window 18719103 6291456 := mergeWindow range71to83 range83to95

private theorem range47to95 : Window 12427647 12582912 := mergeWindow range47to71 range71to95

private theorem range0to95 : Window 106879 24903680 := mergeWindow range0to47 range47to95

private theorem range96to98 : Window 25272703 524288 := mergeWindow win96 win97

private theorem range95to98 : Window 25010559 786432 := mergeWindow win95 range96to98

private theorem range99to101 : Window 26059135 524288 := mergeWindow win99 win100

private theorem range98to101 : Window 25796991 786432 := mergeWindow win98 range99to101

private theorem range95to101 : Window 25010559 1572864 := mergeWindow range95to98 range98to101

private theorem range102to104 : Window 26845567 524288 := mergeWindow win102 win103

private theorem range101to104 : Window 26583423 786432 := mergeWindow win101 range102to104

private theorem range105to107 : Window 27631999 524288 := mergeWindow win105 win106

private theorem range104to107 : Window 27369855 786432 := mergeWindow win104 range105to107

private theorem range101to107 : Window 26583423 1572864 := mergeWindow range101to104 range104to107

private theorem range95to107 : Window 25010559 3145728 := mergeWindow range95to101 range101to107

private theorem range108to110 : Window 28418431 524288 := mergeWindow win108 win109

private theorem range107to110 : Window 28156287 786432 := mergeWindow win107 range108to110

private theorem range111to113 : Window 29204863 524288 := mergeWindow win111 win112

private theorem range110to113 : Window 28942719 786432 := mergeWindow win110 range111to113

private theorem range107to113 : Window 28156287 1572864 := mergeWindow range107to110 range110to113

private theorem range114to116 : Window 29991295 524288 := mergeWindow win114 win115

private theorem range113to116 : Window 29729151 786432 := mergeWindow win113 range114to116

private theorem range117to119 : Window 30777727 524288 := mergeWindow win117 win118

private theorem range116to119 : Window 30515583 786432 := mergeWindow win116 range117to119

private theorem range113to119 : Window 29729151 1572864 := mergeWindow range113to116 range116to119

private theorem range107to119 : Window 28156287 3145728 := mergeWindow range107to113 range113to119

private theorem range95to119 : Window 25010559 6291456 := mergeWindow range95to107 range107to119

private theorem range120to122 : Window 31564159 524288 := mergeWindow win120 win121

private theorem range119to122 : Window 31302015 786432 := mergeWindow win119 range120to122

private theorem range123to125 : Window 32350591 524288 := mergeWindow win123 win124

private theorem range122to125 : Window 32088447 786432 := mergeWindow win122 range123to125

private theorem range119to125 : Window 31302015 1572864 := mergeWindow range119to122 range122to125

private theorem range126to128 : Window 33137023 524288 := mergeWindow win126 win127

private theorem range125to128 : Window 32874879 786432 := mergeWindow win125 range126to128

private theorem range129to131 : Window 33923455 524288 := mergeWindow win129 win130

private theorem range128to131 : Window 33661311 786432 := mergeWindow win128 range129to131

private theorem range125to131 : Window 32874879 1572864 := mergeWindow range125to128 range128to131

private theorem range119to131 : Window 31302015 3145728 := mergeWindow range119to125 range125to131

private theorem range132to134 : Window 34709887 524288 := mergeWindow win132 win133

private theorem range131to134 : Window 34447743 786432 := mergeWindow win131 range132to134

private theorem range135to137 : Window 35496319 524288 := mergeWindow win135 win136

private theorem range134to137 : Window 35234175 786432 := mergeWindow win134 range135to137

private theorem range131to137 : Window 34447743 1572864 := mergeWindow range131to134 range134to137

private theorem range138to140 : Window 36282751 524288 := mergeWindow win138 win139

private theorem range137to140 : Window 36020607 786432 := mergeWindow win137 range138to140

private theorem range141to143 : Window 37069183 524288 := mergeWindow win141 win142

private theorem range140to143 : Window 36807039 786432 := mergeWindow win140 range141to143

private theorem range137to143 : Window 36020607 1572864 := mergeWindow range137to140 range140to143

private theorem range131to143 : Window 34447743 3145728 := mergeWindow range131to137 range137to143

private theorem range119to143 : Window 31302015 6291456 := mergeWindow range119to131 range131to143

private theorem range95to143 : Window 25010559 12582912 := mergeWindow range95to119 range119to143

private theorem range144to146 : Window 37855615 524288 := mergeWindow win144 win145

private theorem range143to146 : Window 37593471 786432 := mergeWindow win143 range144to146

private theorem range147to149 : Window 38642047 524288 := mergeWindow win147 win148

private theorem range146to149 : Window 38379903 786432 := mergeWindow win146 range147to149

private theorem range143to149 : Window 37593471 1572864 := mergeWindow range143to146 range146to149

private theorem range150to152 : Window 39428479 524288 := mergeWindow win150 win151

private theorem range149to152 : Window 39166335 786432 := mergeWindow win149 range150to152

private theorem range153to155 : Window 40214911 524288 := mergeWindow win153 win154

private theorem range152to155 : Window 39952767 786432 := mergeWindow win152 range153to155

private theorem range149to155 : Window 39166335 1572864 := mergeWindow range149to152 range152to155

private theorem range143to155 : Window 37593471 3145728 := mergeWindow range143to149 range149to155

private theorem range156to158 : Window 41001343 524288 := mergeWindow win156 win157

private theorem range155to158 : Window 40739199 786432 := mergeWindow win155 range156to158

private theorem range159to161 : Window 41787775 524288 := mergeWindow win159 win160

private theorem range158to161 : Window 41525631 786432 := mergeWindow win158 range159to161

private theorem range155to161 : Window 40739199 1572864 := mergeWindow range155to158 range158to161

private theorem range162to164 : Window 42574207 524288 := mergeWindow win162 win163

private theorem range161to164 : Window 42312063 786432 := mergeWindow win161 range162to164

private theorem range165to167 : Window 43360639 524288 := mergeWindow win165 win166

private theorem range164to167 : Window 43098495 786432 := mergeWindow win164 range165to167

private theorem range161to167 : Window 42312063 1572864 := mergeWindow range161to164 range164to167

private theorem range155to167 : Window 40739199 3145728 := mergeWindow range155to161 range161to167

private theorem range143to167 : Window 37593471 6291456 := mergeWindow range143to155 range155to167

private theorem range168to170 : Window 44147071 524288 := mergeWindow win168 win169

private theorem range167to170 : Window 43884927 786432 := mergeWindow win167 range168to170

private theorem range171to173 : Window 44933503 524288 := mergeWindow win171 win172

private theorem range170to173 : Window 44671359 786432 := mergeWindow win170 range171to173

private theorem range167to173 : Window 43884927 1572864 := mergeWindow range167to170 range170to173

private theorem range174to176 : Window 45719935 524288 := mergeWindow win174 win175

private theorem range173to176 : Window 45457791 786432 := mergeWindow win173 range174to176

private theorem range177to179 : Window 46506367 524288 := mergeWindow win177 win178

private theorem range176to179 : Window 46244223 786432 := mergeWindow win176 range177to179

private theorem range173to179 : Window 45457791 1572864 := mergeWindow range173to176 range176to179

private theorem range167to179 : Window 43884927 3145728 := mergeWindow range167to173 range173to179

private theorem range180to182 : Window 47292799 524288 := mergeWindow win180 win181

private theorem range179to182 : Window 47030655 786432 := mergeWindow win179 range180to182

private theorem range183to185 : Window 48079231 524288 := mergeWindow win183 win184

private theorem range182to185 : Window 47817087 786432 := mergeWindow win182 range183to185

private theorem range179to185 : Window 47030655 1572864 := mergeWindow range179to182 range182to185

private theorem range186to188 : Window 48865663 524288 := mergeWindow win186 win187

private theorem range185to188 : Window 48603519 786432 := mergeWindow win185 range186to188

private theorem range189to191 : Window 49652095 524288 := mergeWindow win189 win190

private theorem range188to191 : Window 49389951 786432 := mergeWindow win188 range189to191

private theorem range185to191 : Window 48603519 1572864 := mergeWindow range185to188 range188to191

private theorem range179to191 : Window 47030655 3145728 := mergeWindow range179to185 range185to191

private theorem range167to191 : Window 43884927 6291456 := mergeWindow range167to179 range179to191

private theorem range143to191 : Window 37593471 12582912 := mergeWindow range143to167 range167to191

private theorem range95to191 : Window 25010559 25165824 := mergeWindow range95to143 range143to191

private theorem range0to191 : Window 106879 50069504 := mergeWindow range0to95 range95to191

private theorem range191to193 : Window 50176383 524288 := mergeWindow win191 win192

private theorem range194to196 : Window 50962815 524288 := mergeWindow win194 win195

private theorem range193to196 : Window 50700671 786432 := mergeWindow win193 range194to196

private theorem range191to196 : Window 50176383 1310720 := mergeWindow range191to193 range193to196

private theorem range197to199 : Window 51749247 524288 := mergeWindow win197 win198

private theorem range196to199 : Window 51487103 786432 := mergeWindow win196 range197to199

private theorem range200to202 : Window 52535679 524288 := mergeWindow win200 win201

private theorem range199to202 : Window 52273535 786432 := mergeWindow win199 range200to202

private theorem range196to202 : Window 51487103 1572864 := mergeWindow range196to199 range199to202

private theorem range191to202 : Window 50176383 2883584 := mergeWindow range191to196 range196to202

private theorem range203to205 : Window 53322111 524288 := mergeWindow win203 win204

private theorem range202to205 : Window 53059967 786432 := mergeWindow win202 range203to205

private theorem range206to208 : Window 54108543 524288 := mergeWindow win206 win207

private theorem range205to208 : Window 53846399 786432 := mergeWindow win205 range206to208

private theorem range202to208 : Window 53059967 1572864 := mergeWindow range202to205 range205to208

private theorem range209to211 : Window 54894975 524288 := mergeWindow win209 win210

private theorem range208to211 : Window 54632831 786432 := mergeWindow win208 range209to211

private theorem range212to214 : Window 55681407 524288 := mergeWindow win212 win213

private theorem range211to214 : Window 55419263 786432 := mergeWindow win211 range212to214

private theorem range208to214 : Window 54632831 1572864 := mergeWindow range208to211 range211to214

private theorem range202to214 : Window 53059967 3145728 := mergeWindow range202to208 range208to214

private theorem range191to214 : Window 50176383 6029312 := mergeWindow range191to202 range202to214

private theorem range215to217 : Window 56467839 524288 := mergeWindow win215 win216

private theorem range214to217 : Window 56205695 786432 := mergeWindow win214 range215to217

private theorem range218to220 : Window 57254271 524288 := mergeWindow win218 win219

private theorem range217to220 : Window 56992127 786432 := mergeWindow win217 range218to220

private theorem range214to220 : Window 56205695 1572864 := mergeWindow range214to217 range217to220

private theorem range221to223 : Window 58040703 524288 := mergeWindow win221 win222

private theorem range220to223 : Window 57778559 786432 := mergeWindow win220 range221to223

private theorem range224to226 : Window 58827135 524288 := mergeWindow win224 win225

private theorem range223to226 : Window 58564991 786432 := mergeWindow win223 range224to226

private theorem range220to226 : Window 57778559 1572864 := mergeWindow range220to223 range223to226

private theorem range214to226 : Window 56205695 3145728 := mergeWindow range214to220 range220to226

private theorem range227to229 : Window 59613567 524288 := mergeWindow win227 win228

private theorem range226to229 : Window 59351423 786432 := mergeWindow win226 range227to229

private theorem range230to232 : Window 60399999 524288 := mergeWindow win230 win231

private theorem range229to232 : Window 60137855 786432 := mergeWindow win229 range230to232

private theorem range226to232 : Window 59351423 1572864 := mergeWindow range226to229 range229to232

private theorem range233to235 : Window 61186431 524288 := mergeWindow win233 win234

private theorem range232to235 : Window 60924287 786432 := mergeWindow win232 range233to235

private theorem range236to238 : Window 61972863 524288 := mergeWindow win236 win237

private theorem range235to238 : Window 61710719 786432 := mergeWindow win235 range236to238

private theorem range232to238 : Window 60924287 1572864 := mergeWindow range232to235 range235to238

private theorem range226to238 : Window 59351423 3145728 := mergeWindow range226to232 range232to238

private theorem range214to238 : Window 56205695 6291456 := mergeWindow range214to226 range226to238

private theorem range191to238 : Window 50176383 12320768 := mergeWindow range191to214 range214to238

private theorem range239to241 : Window 62759295 524288 := mergeWindow win239 win240

private theorem range238to241 : Window 62497151 786432 := mergeWindow win238 range239to241

private theorem range242to244 : Window 63545727 524288 := mergeWindow win242 win243

private theorem range241to244 : Window 63283583 786432 := mergeWindow win241 range242to244

private theorem range238to244 : Window 62497151 1572864 := mergeWindow range238to241 range241to244

private theorem range245to247 : Window 64332159 524288 := mergeWindow win245 win246

private theorem range244to247 : Window 64070015 786432 := mergeWindow win244 range245to247

private theorem range248to250 : Window 65118591 524288 := mergeWindow win248 win249

private theorem range247to250 : Window 64856447 786432 := mergeWindow win247 range248to250

private theorem range244to250 : Window 64070015 1572864 := mergeWindow range244to247 range247to250

private theorem range238to250 : Window 62497151 3145728 := mergeWindow range238to244 range244to250

private theorem range251to253 : Window 65905023 524288 := mergeWindow win251 win252

private theorem range250to253 : Window 65642879 786432 := mergeWindow win250 range251to253

private theorem range254to256 : Window 66691455 524288 := mergeWindow win254 win255

private theorem range253to256 : Window 66429311 786432 := mergeWindow win253 range254to256

private theorem range250to256 : Window 65642879 1572864 := mergeWindow range250to253 range253to256

private theorem range257to259 : Window 67477887 524288 := mergeWindow win257 win258

private theorem range256to259 : Window 67215743 786432 := mergeWindow win256 range257to259

private theorem range260to262 : Window 68264319 524288 := mergeWindow win260 win261

private theorem range259to262 : Window 68002175 786432 := mergeWindow win259 range260to262

private theorem range256to262 : Window 67215743 1572864 := mergeWindow range256to259 range259to262

private theorem range250to262 : Window 65642879 3145728 := mergeWindow range250to256 range256to262

private theorem range238to262 : Window 62497151 6291456 := mergeWindow range238to250 range250to262

private theorem range263to265 : Window 69050751 524288 := mergeWindow win263 win264

private theorem range262to265 : Window 68788607 786432 := mergeWindow win262 range263to265

private theorem range266to268 : Window 69837183 524288 := mergeWindow win266 win267

private theorem range265to268 : Window 69575039 786432 := mergeWindow win265 range266to268

private theorem range262to268 : Window 68788607 1572864 := mergeWindow range262to265 range265to268

private theorem range269to271 : Window 70623615 524288 := mergeWindow win269 win270

private theorem range268to271 : Window 70361471 786432 := mergeWindow win268 range269to271

private theorem range272to274 : Window 71410047 524288 := mergeWindow win272 win273

private theorem range271to274 : Window 71147903 786432 := mergeWindow win271 range272to274

private theorem range268to274 : Window 70361471 1572864 := mergeWindow range268to271 range271to274

private theorem range262to274 : Window 68788607 3145728 := mergeWindow range262to268 range268to274

private theorem range275to277 : Window 72196479 524288 := mergeWindow win275 win276

private theorem range274to277 : Window 71934335 786432 := mergeWindow win274 range275to277

private theorem range278to280 : Window 72982911 524288 := mergeWindow win278 win279

private theorem range277to280 : Window 72720767 786432 := mergeWindow win277 range278to280

private theorem range274to280 : Window 71934335 1572864 := mergeWindow range274to277 range277to280

private theorem range281to283 : Window 73769343 524288 := mergeWindow win281 win282

private theorem range280to283 : Window 73507199 786432 := mergeWindow win280 range281to283

private theorem range284to286 : Window 74555775 524288 := mergeWindow win284 win285

private theorem range283to286 : Window 74293631 786432 := mergeWindow win283 range284to286

private theorem range280to286 : Window 73507199 1572864 := mergeWindow range280to283 range283to286

private theorem range274to286 : Window 71934335 3145728 := mergeWindow range274to280 range280to286

private theorem range262to286 : Window 68788607 6291456 := mergeWindow range262to274 range274to286

private theorem range238to286 : Window 62497151 12582912 := mergeWindow range238to262 range262to286

private theorem range191to286 : Window 50176383 24903680 := mergeWindow range191to238 range238to286

private theorem range287to289 : Window 75342207 524288 := mergeWindow win287 win288

private theorem range286to289 : Window 75080063 786432 := mergeWindow win286 range287to289

private theorem range290to292 : Window 76128639 524288 := mergeWindow win290 win291

private theorem range289to292 : Window 75866495 786432 := mergeWindow win289 range290to292

private theorem range286to292 : Window 75080063 1572864 := mergeWindow range286to289 range289to292

private theorem range293to295 : Window 76915071 524288 := mergeWindow win293 win294

private theorem range292to295 : Window 76652927 786432 := mergeWindow win292 range293to295

private theorem range296to298 : Window 77701503 524288 := mergeWindow win296 win297

private theorem range295to298 : Window 77439359 786432 := mergeWindow win295 range296to298

private theorem range292to298 : Window 76652927 1572864 := mergeWindow range292to295 range295to298

private theorem range286to298 : Window 75080063 3145728 := mergeWindow range286to292 range292to298

private theorem range299to301 : Window 78487935 524288 := mergeWindow win299 win300

private theorem range298to301 : Window 78225791 786432 := mergeWindow win298 range299to301

private theorem range302to304 : Window 79274367 524288 := mergeWindow win302 win303

private theorem range301to304 : Window 79012223 786432 := mergeWindow win301 range302to304

private theorem range298to304 : Window 78225791 1572864 := mergeWindow range298to301 range301to304

private theorem range305to307 : Window 80060799 524288 := mergeWindow win305 win306

private theorem range304to307 : Window 79798655 786432 := mergeWindow win304 range305to307

private theorem range308to310 : Window 80847231 524288 := mergeWindow win308 win309

private theorem range307to310 : Window 80585087 786432 := mergeWindow win307 range308to310

private theorem range304to310 : Window 79798655 1572864 := mergeWindow range304to307 range307to310

private theorem range298to310 : Window 78225791 3145728 := mergeWindow range298to304 range304to310

private theorem range286to310 : Window 75080063 6291456 := mergeWindow range286to298 range298to310

private theorem range311to313 : Window 81633663 524288 := mergeWindow win311 win312

private theorem range310to313 : Window 81371519 786432 := mergeWindow win310 range311to313

private theorem range314to316 : Window 82420095 524288 := mergeWindow win314 win315

private theorem range313to316 : Window 82157951 786432 := mergeWindow win313 range314to316

private theorem range310to316 : Window 81371519 1572864 := mergeWindow range310to313 range313to316

private theorem range317to319 : Window 83206527 524288 := mergeWindow win317 win318

private theorem range316to319 : Window 82944383 786432 := mergeWindow win316 range317to319

private theorem range320to322 : Window 83992959 524288 := mergeWindow win320 win321

private theorem range319to322 : Window 83730815 786432 := mergeWindow win319 range320to322

private theorem range316to322 : Window 82944383 1572864 := mergeWindow range316to319 range319to322

private theorem range310to322 : Window 81371519 3145728 := mergeWindow range310to316 range316to322

private theorem range323to325 : Window 84779391 524288 := mergeWindow win323 win324

private theorem range322to325 : Window 84517247 786432 := mergeWindow win322 range323to325

private theorem range326to328 : Window 85565823 524288 := mergeWindow win326 win327

private theorem range325to328 : Window 85303679 786432 := mergeWindow win325 range326to328

private theorem range322to328 : Window 84517247 1572864 := mergeWindow range322to325 range325to328

private theorem range329to331 : Window 86352255 524288 := mergeWindow win329 win330

private theorem range328to331 : Window 86090111 786432 := mergeWindow win328 range329to331

private theorem range332to334 : Window 87138687 524288 := mergeWindow win332 win333

private theorem range331to334 : Window 86876543 786432 := mergeWindow win331 range332to334

private theorem range328to334 : Window 86090111 1572864 := mergeWindow range328to331 range331to334

private theorem range322to334 : Window 84517247 3145728 := mergeWindow range322to328 range328to334

private theorem range310to334 : Window 81371519 6291456 := mergeWindow range310to322 range322to334

private theorem range286to334 : Window 75080063 12582912 := mergeWindow range286to310 range310to334

private theorem range335to337 : Window 87925119 524288 := mergeWindow win335 win336

private theorem range334to337 : Window 87662975 786432 := mergeWindow win334 range335to337

private theorem range338to340 : Window 88711551 524288 := mergeWindow win338 win339

private theorem range337to340 : Window 88449407 786432 := mergeWindow win337 range338to340

private theorem range334to340 : Window 87662975 1572864 := mergeWindow range334to337 range337to340

private theorem range341to343 : Window 89497983 524288 := mergeWindow win341 win342

private theorem range340to343 : Window 89235839 786432 := mergeWindow win340 range341to343

private theorem range344to346 : Window 90284415 524288 := mergeWindow win344 win345

private theorem range343to346 : Window 90022271 786432 := mergeWindow win343 range344to346

private theorem range340to346 : Window 89235839 1572864 := mergeWindow range340to343 range343to346

private theorem range334to346 : Window 87662975 3145728 := mergeWindow range334to340 range340to346

private theorem range347to349 : Window 91070847 524288 := mergeWindow win347 win348

private theorem range346to349 : Window 90808703 786432 := mergeWindow win346 range347to349

private theorem range350to352 : Window 91857279 524288 := mergeWindow win350 win351

private theorem range349to352 : Window 91595135 786432 := mergeWindow win349 range350to352

private theorem range346to352 : Window 90808703 1572864 := mergeWindow range346to349 range349to352

private theorem range353to355 : Window 92643711 524288 := mergeWindow win353 win354

private theorem range352to355 : Window 92381567 786432 := mergeWindow win352 range353to355

private theorem range356to358 : Window 93430143 524288 := mergeWindow win356 win357

private theorem range355to358 : Window 93167999 786432 := mergeWindow win355 range356to358

private theorem range352to358 : Window 92381567 1572864 := mergeWindow range352to355 range355to358

private theorem range346to358 : Window 90808703 3145728 := mergeWindow range346to352 range352to358

private theorem range334to358 : Window 87662975 6291456 := mergeWindow range334to346 range346to358

private theorem range359to361 : Window 94216575 524288 := mergeWindow win359 win360

private theorem range358to361 : Window 93954431 786432 := mergeWindow win358 range359to361

private theorem range362to364 : Window 95003007 524288 := mergeWindow win362 win363

private theorem range361to364 : Window 94740863 786432 := mergeWindow win361 range362to364

private theorem range358to364 : Window 93954431 1572864 := mergeWindow range358to361 range361to364

private theorem range365to367 : Window 95789439 524288 := mergeWindow win365 win366

private theorem range364to367 : Window 95527295 786432 := mergeWindow win364 range365to367

private theorem range368to370 : Window 96575871 524288 := mergeWindow win368 win369

private theorem range367to370 : Window 96313727 786432 := mergeWindow win367 range368to370

private theorem range364to370 : Window 95527295 1572864 := mergeWindow range364to367 range367to370

private theorem range358to370 : Window 93954431 3145728 := mergeWindow range358to364 range364to370

private theorem range371to373 : Window 97362303 524288 := mergeWindow win371 win372

private theorem range370to373 : Window 97100159 786432 := mergeWindow win370 range371to373

private theorem range374to376 : Window 98148735 524288 := mergeWindow win374 win375

private theorem range373to376 : Window 97886591 786432 := mergeWindow win373 range374to376

private theorem range370to376 : Window 97100159 1572864 := mergeWindow range370to373 range373to376

private theorem range377to379 : Window 98935167 524288 := mergeWindow win377 win378

private theorem range376to379 : Window 98673023 786432 := mergeWindow win376 range377to379

private theorem range380to382 : Window 99721599 278402 := mergeWindow win380 win381

private theorem range379to382 : Window 99459455 540546 := mergeWindow win379 range380to382

private theorem range376to382 : Window 98673023 1326978 := mergeWindow range376to379 range379to382

private theorem range370to382 : Window 97100159 2899842 := mergeWindow range370to376 range376to382

private theorem range358to382 : Window 93954431 6045570 := mergeWindow range358to370 range370to382

private theorem range334to382 : Window 87662975 12337026 := mergeWindow range334to358 range358to382

private theorem range286to382 : Window 75080063 24919938 := mergeWindow range286to334 range334to382

private theorem range191to382 : Window 50176383 49823618 := mergeWindow range191to286 range286to382

private theorem range0to382 : Window 106879 99893122 := mergeWindow range0to191 range191to382

end OMA.S_oeis_a373617

open OMA.S_oeis_a373617

theorem OMA.solution : OMA.R_oeis_a373617_R1.H1 := by
  intro n hn hu
  apply range0to382 n <;> omega
