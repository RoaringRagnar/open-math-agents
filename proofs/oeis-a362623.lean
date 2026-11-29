import OMAStatements.S_oeis_a362623

/-! A finite certificate for a violation of the proposed bound.
A path of fresh choices saturates the final union of divisibility frontiers.
Periodic blocks use packed inequalities and a nine-position demand queue. -/

namespace GreedyDecimal
open OMA.S_oeis_a362623
private lemma lead_small (x : ℕ) : lead x < 10 := by
  unfold lead
  generalize h : Nat.digits 10 x = l
  cases l with
  | nil => decide
  | cons a t =>
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
    apply Nat.digits_lt_base (m := x) (by decide)
    rw [h]; exact List.getLast_mem _

private lemma lead_pos (x : ℕ) (hx : 0 < x) : 0 < lead x := by
  have hd : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  unfold lead
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hd]
  exact Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hx.ne')

def Allowed (f : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ ∀ i, 1 ≤ i → i < n →
    f i ≠ x ∧ (i + lead (f i) = n → lead (f i) ∣ x)

set_option maxHeartbeats 800000 in
private lemma available (f : ℕ → ℕ) (n : ℕ) : ∃ x, Allowed f n x := by
  let b := 1 + ∑ i ∈ Finset.range n, f i
  refine ⟨2520*b, by dsimp [b]; positivity, ?_⟩
  intro i hi hin
  have hle : f i ≤ ∑ j ∈ Finset.range n, f j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_range.mpr hin)
  constructor
  · dsimp [b]; omega
  · intro he
    have hd := lead_small (f i)
    have hp : 0 < lead (f i) := by omega
    have d : lead (f i) ∣ 2520 := by
      generalize lead (f i) = v at hd hp ⊢
      interval_cases v <;> decide
    exact dvd_mul_of_dvd_left d b

private lemma allowed_congr {f g : ℕ → ℕ} {n x : ℕ}
    (h : ∀ i, 1 ≤ i → i < n → f i = g i) :
    Allowed f n x ↔ Allowed g n x := by
  unfold Allowed
  constructor <;> rintro ⟨hp,ht⟩ <;> refine ⟨hp,fun i hi hn => ?_⟩
  · simpa only [← h i hi hn] using ht i hi hn
  · simpa only [h i hi hn] using ht i hi hn

noncomputable def seq (n : ℕ) : ℕ := by
  classical
  exact Nat.strongRecOn n (fun k rec => Nat.find (available (fun i => if h : i < k then rec i h else 0) k))

lemma seq_least (n : ℕ) : Allowed seq n (seq n) ∧ ∀ x, Allowed seq n x → seq n ≤ x := by
  classical
  let f := fun i => if i < n then seq i else 0
  have hrec : seq n = Nat.find (available f n) := by
    unfold seq
    rw [Nat.strongRecOn_eq]
    rfl
  have eqv (x : ℕ) : Allowed seq n x ↔ Allowed f n x :=
    allowed_congr fun i _ hin => by simp [f,hin]
  refine ⟨(eqv _).mpr ?_,fun x hx => ?_⟩
  · rw [hrec]; exact Nat.find_spec (available f n)
  · rw [hrec]; exact Nat.find_min' (available f n) ((eqv x).mp hx)

lemma valid_seq : Valid seq := by
  refine ⟨fun n _ => (seq_least n).1.1,?_,?_⟩
  · intro m n hm hn hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact ((seq_least n).1.2 m hm h).1
    · exact ((seq_least m).1.2 n hn h).1.symm
  · intro n hn
    have hd := lead_pos (seq n) ((seq_least n).1.1)
    exact ((seq_least _).1.2 n hn (by omega : n < n + lead (seq n))).2 rfl

theorem lex_seq : LexEarliest seq := by
  classical
  refine ⟨valid_seq,fun b hb => ?_⟩
  by_cases h : ∃ i, 1 ≤ i ∧ seq i ≠ b i
  · let k := Nat.find h
    obtain ⟨hk, hne⟩ := Nat.find_spec h
    have before (i : ℕ) (hi : 1 ≤ i) (hik : i < k) : seq i = b i := by
      by_contra hh
      exact Nat.find_min h hik ⟨hi,hh⟩
    refine Or.inr ⟨k,hk,before,lt_of_le_of_ne ((seq_least k).2 _ ?_) hne⟩
    refine ⟨hb.1 k hk,fun i hi hik => ?_⟩
    rw [before i hi hik]
    refine ⟨hb.2.1 i k hi hk (by omega),fun he => ?_⟩
    simpa only [← he] using hb.2.2 i hi
  · left; intro i hi; by_contra hn; exact h ⟨i,hi,hn⟩

theorem disproof_of_evaluation (h : seq 91066148 = 273198744) :
    ¬ (type_of% @OMA.S_oeis_a362623.main) := by
  intro ht
  have hu := ht seq lex_seq 91066148 (by decide)
  omega
end GreedyDecimal

namespace GreedyFrontier
/-- A consumed number lies below the last choice of some demand dividing it. -/
def Used (F : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ d, d ∣ x ∧ x ≤ F d

def Next (F : ℕ → ℕ) (d z : ℕ) : Prop :=
  0 < z ∧ d ∣ z ∧ ¬ Used F z ∧ ∀ x, 0 < x → d ∣ x → x < z → Used F x

theorem used_zero (x : ℕ) : ¬ Used (fun _ => 0) x := by
  rintro ⟨h, d, _, hle⟩
  exact (Nat.not_lt_of_ge hle) h

theorem next_gt_frontier {F d z} (h : Next F d z) : F d < z :=
  lt_of_not_ge fun hle => h.2.2.1 ⟨h.1, d, h.2.1, hle⟩

theorem used_after {F d z} (h : Next F d z) (x : ℕ) :
    Used (Function.update F d z) x ↔ x = z ∨ Used F x := by
  constructor
  · rintro ⟨hx,e,he,hle⟩
    by_cases hed : e = d
    · subst e
      rw [Function.update_self] at hle
      exact hle.eq_or_lt.imp_right (h.2.2.2 x hx he)
    · exact Or.inr ⟨hx,e,he,(Function.update_of_ne hed z F) ▸ hle⟩
  · rintro (rfl | ⟨hx,e,he,hle⟩)
    · exact ⟨h.1,d,h.2.1,by rw [Function.update_self]⟩
    · refine ⟨hx,e,he,?_⟩
      by_cases hed : e = d
      · subst e; rw [Function.update_self]; exact hle.trans (next_gt_frontier h).le
      · simpa only [Function.update_of_ne hed] using hle

end GreedyFrontier

namespace GreedyFrontier

/-- Every prefix lies inside its family of divisibility frontiers. If all picks
are fresh with respect to those frontiers, a point skipped at some time stays
unavailable forever. Hence checking coverage once, at the end, certifies all
the individual least choices. -/
theorem next_of_final_cover {N : ℕ} {F : ℕ → ℕ → ℕ} {d a : ℕ → ℕ}
    (step : ∀ i < N, F (i+1) = Function.update (F i) (d i) (a i))
    (pos : ∀ i < N, 0 < a i)
    (multiple : ∀ i < N, d i ∣ a i)
    (fresh : ∀ i < N, ¬ Used (F i) (a i))
    (cover : ∀ x, Used (F N) x → ∃ j < N, a j = x)
    (i : ℕ) (hi : i < N) : Next (F i) (d i) (a i) := by
  have monoStep (j : ℕ) (hj : j < N) (e : ℕ) : F j e ≤ F (j+1) e := by
    rw [step j hj]
    by_cases he : e = d j
    · subst e
      rw [Function.update_self]
      by_contra! h
      exact fresh j hj ⟨pos j hj, d j, multiple j hj, h.le⟩
    · simp [Function.update_of_ne he]
  have mono {j k : ℕ} (h : j ≤ k) (hk : k ≤ N) (e : ℕ) : F j e ≤ F k e := by
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hj ih => exact (ih (by omega)).trans (monoStep k (by omega) e)
  have persist {j k x : ℕ} (h : j ≤ k) (hk : k ≤ N) (hx : Used (F j) x) :
      Used (F k) x := by
    obtain ⟨hp,e,hd,hle⟩ := hx
    exact ⟨hp,e,hd,hle.trans (mono h hk e)⟩
  have after (j : ℕ) (hj : j < N) {x : ℕ} (hp : 0 < x) (hd : d j ∣ x) (hx : x ≤ a j) :
      Used (F (j+1)) x := by
    exact ⟨hp,d j,hd,by simpa only [step j hj, Function.update_self] using hx⟩
  refine ⟨pos i hi, multiple i hi, fresh i hi, ?_⟩
  intro x hp hd hx
  have hseen := after i hi hp hd hx.le
  obtain ⟨j,hj,hxj⟩ := cover x (persist (by omega) le_rfl hseen)
  rcases lt_trichotomy j i with h | rfl | h
  · subst x
    exact persist (by omega) hi.le (after j hj (pos j hj) (multiple j hj) le_rfl)
  · omega
  · exact False.elim (fresh j hj (hxj ▸ persist (by omega) hj.le hseen))

end GreedyFrontier

namespace GreedyFrontier

/-- To establish final coverage it suffices to count the set represented by the
final frontiers. The distinct recorded values already belong to that set. -/
theorem cover_of_card {N : ℕ} {a : ℕ → ℕ} {F : ℕ → ℕ} (u : Finset ℕ)
    (hu : ∀ x, Used F x → x ∈ u)
    (size : u.card ≤ N) (mem : ∀ i < N, Used F (a i))
    (distinct : Set.InjOn a (Finset.range N : Set ℕ)) :
    ∀ x, Used F x → ∃ j < N, a j = x := by
  classical
  have sub : (Finset.range N).image a ⊆ u := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hu _ (mem i (Finset.mem_range.mp hi))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injOn distinct, Finset.card_range]
    exact size)
  intro x hx
  have hxu := hu x hx
  rw [← eq] at hxu
  simpa only [Finset.mem_image, Finset.mem_range] using hxu

end GreedyFrontier

namespace GreedyFrontier

open OMA.S_oeis_a362623 GreedyDecimal

/-- Index i in a finite certificate represents the (i+1)-th sequence term. -/
def Due (a : ℕ → ℕ) (i x : ℕ) : Prop :=
  ∀ j < i, j + lead (a j) = i → lead (a j) ∣ x

theorem prefix_eq {N : ℕ} {F : ℕ → ℕ → ℕ} {d a : ℕ → ℕ}
    (initial : F 0 = fun _ => 0)
    (step : ∀ i < N, F (i+1) = Function.update (F i) (d i) (a i))
    (next : ∀ i < N, Next (F i) (d i) (a i))
    (due : ∀ i < N, ∀ x, d i ∣ x ↔ Due a i x) :
    ∀ i < N, seq (i+1) = a i := by
  have seen (i : ℕ) (hi : i ≤ N) (x : ℕ) : Used (F i) x ↔ ∃ j < i, a j = x := by
    induction i with
    | zero => simp [initial, used_zero]
    | succ i ih =>
      rw [step i (by omega), used_after (next i (by omega)), ih (by omega)]
      constructor
      · rintro (rfl | ⟨j,h,rfl⟩)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j,hj,rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact Or.inr ⟨j,h,rfl⟩
        · exact Or.inl rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have equiv (x : ℕ) : Allowed seq (i+1) x ↔ 0 < x ∧ ¬ Used (F i) x ∧ d i ∣ x := by
      rw [seen i hi.le, due i hi]
      constructor
      · rintro ⟨hx,ok⟩
        refine ⟨hx,?_,?_⟩
        · rintro ⟨j,hj,he⟩
          exact (ok (j+1) (by omega) (by omega)).1 ((ih j hj (by omega)).trans he)
        · intro j hj htime
          have eq := ih j hj (by omega)
          have h := (ok (j+1) (by omega) (by omega)).2
          rw [eq] at h
          exact h (by omega)
      · rintro ⟨hx,free,valid⟩
        refine ⟨hx,?_⟩
        intro k hk hki
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hj : j < i := by omega
        rw [ih j hj (by omega)]
        exact ⟨fun he => free ⟨j,hj,he⟩,fun ht => valid j hj (by omega)⟩
    have pick := next i hi
    have minimal := seq_least (i+1)
    obtain ⟨hp,hfree,hd⟩ := (equiv _).mp minimal.1
    exact le_antisymm (minimal.2 _ ((equiv _).mpr ⟨pick.1,pick.2.2.1,pick.2.1⟩))
      (le_of_not_gt fun hlt => hfree (pick.2.2.2 _ hp hd hlt))

end GreedyFrontier

namespace GreedyFrontier

open OMA.S_oeis_a362623

/-- Relative future obligations are advanced by one slot. The current
leading digit adds a divisibility requirement at precisely its own offset. -/
theorem scheduled_due {N : ℕ} {a : ℕ → ℕ} {O : ℕ → ℕ → ℕ}
    (initial : ∀ k, O 0 k = 1)
    (step : ∀ i < N, ∀ k, O (i+1) k =
      if k+1 = lead (a i) then Nat.lcm (O i (k+1)) (lead (a i)) else O i (k+1)) :
    ∀ i ≤ N, ∀ k x, O i k ∣ x ↔ ∀ j < i, j + lead (a j) = i+k → lead (a j) ∣ x := by
  intro i
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    intro hi k x
    rw [step i (by omega)]
    by_cases hd : k+1 = lead (a i)
    · rw [if_pos hd, Nat.lcm_dvd_iff, ih (by omega)]
      constructor
      · rintro ⟨past,cur⟩ j hj ht
        obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
        · exact past j h (by omega)
        · exact cur
      · intro all
        exact ⟨fun j hj ht => all j (by omega) (by omega), all i (by omega) (by omega)⟩
    · rw [if_neg hd, ih (by omega)]
      constructor
      · intro past j hj ht
        obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
        · exact past j h (by omega)
        · omega
      · exact fun all j hj ht => all j (by omega) (by omega)

end GreedyFrontier

namespace GreedyFrontier

def ceilingAt (entries : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  entries.foldr (fun p acc => if p.1 ∣ r+1 then max p.2 acc else acc) 0

theorem le_ceilingAt {entries : List (ℕ × ℕ)} {d z r : ℕ}
    (mem : (d,z) ∈ entries) (hd : d ∣ r+1) : z ≤ ceilingAt entries r := by
  induction entries with
  | nil => simp at mem
  | cons p ps ih =>
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · simp [ceilingAt, hd]
    · have h := ih mem
      change z ≤ if p.1 ∣ r+1 then max p.2 (ceilingAt ps r) else ceilingAt ps r
      split <;> omega

def wheelCount (entries : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  (ceilingAt entries r + 2519 - r) / 2520

def wheelSet (entries : List (ℕ × ℕ)) (R : ℕ) : Finset ℕ :=
  (Finset.range R).biUnion fun r =>
    (Finset.range (wheelCount entries r)).image fun k => 2520*k+r+1

theorem used_in_wheel {R : ℕ} (hR : 2520 ≤ R) {F : ℕ → ℕ} {entries : List (ℕ × ℕ)}
    (listed : ∀ d, 0 < F d → (d,F d) ∈ entries)
    (divisors : ∀ p ∈ entries, p.1 ∣ 2520) :
    ∀ x, Used F x → x ∈ wheelSet entries R := by
  intro x hu
  obtain ⟨hx,d,hd,hfx⟩ := hu
  let r := (x-1)%2520
  let k := (x-1)/2520
  have hr : r < 2520 := Nat.mod_lt _ (by decide)
  have expand : 2520*k+r+1 = x := by dsimp [k,r]; omega
  have mem := listed d (by omega)
  have dm := divisors _ mem
  change d ∣ 2520 at dm
  have hrem : d ∣ r+1 := by
    have add : d ∣ 2520*k+(r+1) := by simpa [← Nat.add_assoc,expand] using hd
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dm k)).mpr add
  have limit := hfx.trans (le_ceilingAt mem hrem)
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_range.mpr (hr.trans_le hR),Finset.mem_image.mpr ⟨k,?_,expand⟩⟩
  apply Finset.mem_range.mpr
  unfold wheelCount
  omega

def sumCounts (entries : List (ℕ × ℕ)) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumCounts entries n + wheelCount entries n

theorem card_wheel_le (entries : List (ℕ × ℕ)) (R : ℕ) :
    (wheelSet entries R).card ≤ sumCounts entries R := by
  have eq (n : ℕ) : ∑ r ∈ Finset.range n, wheelCount entries r = sumCounts entries n := by
    induction n with
    | zero => simp [sumCounts]
    | succ n ih => rw [Finset.sum_range_succ,ih,sumCounts]
  rw [← eq]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ =>
    Finset.card_image_le.trans_eq (Finset.card_range (wheelCount entries r)))

end GreedyFrontier

namespace GreedyFrontier

def finalEntries : List (ℕ × ℕ) := [
  (1, 76599367),
  (2, 76599338),
  (3, 50188539),
  (4, 75359204),
  (5, 86046020),
  (6, 115999524),
  (7, 99687623),
  (8, 93378352),
  (9, 86345793),
  (10, 38750090),
  (12, 76750284),
  (14, 99687574),
  (15, 69035160),
  (18, 100173114),
  (20, 75359180),
  (21, 525),
  (24, 119804184),
  (28, 95724832),
  (30, 104713380),
  (35, 85625855),
  (36, 80587548),
  (40, 123144480),
  (42, 131640054),
  (45, 82722195),
  (56, 149923032),
  (60, 62800800),
  (63, 143464671),
  (72, 120148992),
  (84, 101863188),
  (90, 104471550),
  (120, 105560040),
  (126, 146192760),
  (140, 95724580),
  (168, 9985752),
  (180, 81771300),
  (210, 139239030),
  (252, 103625928),
  (280, 103082840),
  (315, 85866795),
  (360, 111003840),
  (420, 90000120),
  (504, 273198744),
  (630, 897750),
  (840, 1111320),
  (1260, 108914400),
  (2520, 139240080)]

theorem final_divisors : ∀ p ∈ finalEntries, p.1 ∣ 2520 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem final_count : sumCounts finalEntries 2520 = 91066148 := by decide

end GreedyFrontier

namespace GreedyFrontier

/-- An indexed path. Large rectangles of transitions can be assembled as
mathematical paths without unfolding the individual events in the kernel. -/
def PathN {α : Type*} (R : α → α → Prop) (n : ℕ) (s t : α) : Prop :=
  ∃ f : ℕ → α, f 0 = s ∧ f n = t ∧ ∀ i < n, R (f i) (f (i+1))

theorem path_append {α : Type*} {R : α → α → Prop} {n m : ℕ} {s t u : α}
    (first : PathN R n s t) (second : PathN R m t u) : PathN R (n+m) s u := by
  obtain ⟨f,h0,hn,hf⟩ := first
  obtain ⟨g,g0,gm,hg⟩ := second
  let z i := if i ≤ n then f i else g (i-n)
  refine ⟨z,by simp [z,h0],?_,?_⟩
  · by_cases h : m = 0
    · subst m; simpa [z,hn] using g0.symm.trans gm
    · simp [z,show ¬ n+m ≤ n by omega,gm]
  · intro i hi
    rcases lt_trichotomy i n with h | rfl | h
    · simpa [z,h.le,show i+1 ≤ n by omega] using hf i h
    · simpa [z,hn,g0] using hg 0 (by omega)
    · simpa [z,show ¬ i ≤ n by omega,show ¬ i+1 ≤ n by omega,
        show i+1-n = i-n+1 by omega] using hg (i-n) (by omega)

structure TraceState where
  frontier : ℕ → ℕ
  due : ℕ → ℕ
  last : ℕ

def beginState : TraceState := ⟨fun _ => 0, fun _ => 1, 0⟩

def TraceStep (s t : TraceState) : Prop :=
  0 < t.last ∧ s.due 0 ∣ t.last ∧ ¬ Used s.frontier t.last ∧
  t.frontier = Function.update s.frontier (s.due 0) t.last ∧
  ∀ k, t.due k = if k+1 = OMA.S_oeis_a362623.lead t.last then
    Nat.lcm (s.due (k+1)) (OMA.S_oeis_a362623.lead t.last) else s.due (k+1)

theorem endpoint_of_path_generic {N R : ℕ} {entries : List (ℕ × ℕ)} {s : TraceState}
    (path : PathN TraceStep N beginState s) (hn : 0 < N)
    (listed : ∀ d, 0 < s.frontier d → (d,s.frontier d) ∈ entries)
    (hR : 2520 ≤ R) (div : ∀ p ∈ entries, p.1 ∣ 2520) (enough : sumCounts entries R ≤ N) : GreedyDecimal.seq N = s.last := by
  obtain ⟨f,f0,fn,steps⟩ := path
  let d i := (f i).due 0
  let a i := (f (i+1)).last
  let F i := (f i).frontier
  have upd (i) (hi : i<N) : F (i+1) = Function.update (F i) (d i) (a i) :=
    (steps i hi).2.2.2.1
  have pos (i) (hi : i<N) : 0 < a i := (steps i hi).1
  have dvd (i) (hi : i<N) : d i ∣ a i := (steps i hi).2.1
  have fresh (i) (hi : i<N) : ¬Used (F i) (a i) := (steps i hi).2.2.1
  have monoStep (i) (hi : i<N) (e) : F i e ≤ F (i+1) e := by
    rw [upd i hi]
    by_cases he : e = d i
    · subst e
      rw [Function.update_self]
      by_contra! h
      exact fresh i hi ⟨pos i hi,d i,dvd i hi,h.le⟩
    · simp [Function.update_of_ne he]
  have mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) (e) : F i e ≤ F j e := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (monoStep j (by omega) e)
  have prior {i j} (hi : i < j) (hj : j ≤ N) : Used (F j) (a i) := by
    refine ⟨pos i (by omega),d i,dvd i (by omega),?_⟩
    have eq : F (i+1) (d i) = a i := by rw [upd i (by omega), Function.update_self]
    exact eq ▸ mono (show i+1 ≤ j by omega) hj (d i)
  have inj : Set.InjOn a (Finset.range N : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (fresh j hj' (he ▸ prior h hj'.le))
    · exact h
    · exact False.elim (fresh i hi' (he.symm ▸ prior h hi'.le))
  have subset : ∀ x, Used (F N) x → x ∈ wheelSet entries R := by
    change ∀ x, Used (f N).frontier x → _
    rw [fn]
    exact used_in_wheel hR listed div
  have card := (card_wheel_le entries R).trans enough
  have cover := cover_of_card (wheelSet entries R) subset card (fun i hi => prior hi le_rfl) inj
  have due := scheduled_due (N := N) (a := a) (O := fun i => (f i).due)
    (by intro k; rw [f0]; rfl) (fun i hi => (steps i hi).2.2.2.2)
  have all := prefix_eq (N := N) (F := F) (d := d) (a := a)
    (by dsimp [F]; rw [f0]; rfl) upd (next_of_final_cover upd pos dvd fresh cover)
    (by intro i hi x; simpa [Due,d] using due i hi.le 0 x)
  have endval := all (N-1) (by omega)
  simpa only [a,show N-1+1=N by omega,fn] using endval

theorem endpoint_of_path {N : ℕ} {s : TraceState}
    (path : PathN TraceStep N beginState s) (hn : 0 < N)
    (listed : ∀ d, 0 < s.frontier d → (d,s.frontier d) ∈ finalEntries)
    (enough : 91066148 ≤ N) : GreedyDecimal.seq N = s.last :=
  endpoint_of_path_generic (R := 2520) (entries := finalEntries) path hn listed
    le_rfl final_divisors (final_count.le.trans enough)

end GreedyFrontier

namespace GreedyFrontier

/-- Latest slot before column j with the specified incoming divisor. -/
def lastSlot (demand : ℕ → ℕ) (e : ℕ) : ℕ → Option ℕ
  | 0 => none
  | j+1 => if e = demand j then some j else lastSlot demand e j

def rowStart (base : ℕ → ℕ) (demand : ℕ → ℕ) (p : ℕ)
    (value : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, e => base e
  | k+1, e => ((lastSlot demand e p).map (value k)).getD (base e)

def before (base : ℕ → ℕ) (demand : ℕ → ℕ) (p : ℕ)
    (value : ℕ → ℕ → ℕ) (k j e : ℕ) : ℕ :=
  ((lastSlot demand e j).map (value k)).getD (rowStart base demand p value k e)

theorem before_next (base demand : ℕ → ℕ) (p : ℕ)
    (value : ℕ → ℕ → ℕ) (k j : ℕ) :
    before base demand p value k (j+1) =
      Function.update (before base demand p value k j) (demand j) (value k j) := by
  funext e
  by_cases h : e = demand j
  · subst e
    simp [before,lastSlot]
  · simp [before,lastSlot,h,Function.update_of_ne]

theorem before_seam (base demand : ℕ → ℕ) (p : ℕ)
    (value : ℕ → ℕ → ℕ) (k : ℕ) :
    before base demand p value k p = before base demand p value (k+1) 0 := by
  funext e
  simp only [before,lastSlot, Option.map_none, Option.getD_none,rowStart]
  cases h : lastSlot demand e p with
  | some j => simp
  | none => cases k <;> simp [rowStart,h]

def precedingValue (initial p : ℕ) (value : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  match j,k with
  | 0,0 => initial
  | 0,k+1 => value k (p-1)
  | j+1,k => value k j

def atSlot (initial : TraceState) (p : ℕ) (demand : ℕ → ℕ)
    (value schedule : ℕ → ℕ → ℕ) (k j : ℕ) : TraceState :=
  ⟨before initial.frontier demand p value k j,schedule j,precedingValue initial.last p value k j⟩

theorem slot_seam (initial : TraceState) {p : ℕ} (hp : 0 < p) (demand : ℕ → ℕ)
    (value schedule : ℕ → ℕ → ℕ) (cycle : schedule p = schedule 0) (k : ℕ) :
    atSlot initial p demand value schedule k p = atSlot initial p demand value schedule (k+1) 0 := by
  unfold atSlot
  rw [before_seam,cycle]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rfl

def advanceDue (due : ℕ → ℕ) (digit k : ℕ) : ℕ :=
  if k+1 = digit then Nat.lcm (due (k+1)) digit else due (k+1)

theorem slot_step (initial : TraceState) (p : ℕ) (demand : ℕ → ℕ)
    (value schedule : ℕ → ℕ → ℕ) (k j digit : ℕ)
    (hd : schedule j 0 = demand j)
    (hs : schedule (j+1) = advanceDue (schedule j) digit)
    (hl : OMA.S_oeis_a362623.lead (value k j) = digit)
    (pos : 0 < value k j) (multiple : demand j ∣ value k j)
    (fresh : ∀ e, e ∣ value k j → before initial.frontier demand p value k j e < value k j) :
    TraceStep (atSlot initial p demand value schedule k j)
      (atSlot initial p demand value schedule k (j+1)) := by
  change 0 < value k j ∧ schedule j 0 ∣ value k j ∧
    ¬Used (before initial.frontier demand p value k j) (value k j) ∧ _
  refine ⟨pos,hd ▸ multiple,?_,?_,?_⟩
  · rintro ⟨_,e,hdiv,hle⟩
    exact (fresh e hdiv).not_ge hle
  · change before initial.frontier demand p value k (j+1) =
      Function.update (before initial.frontier demand p value k j) (schedule j 0) (value k j)
    rw [hd,before_next]
  · intro t
    have h := congrFun hs t
    simpa only [atSlot,precedingValue,hl,advanceDue] using h

/-- All complete rows followed by a possible partial row. -/
theorem rectangular_path {α : Type*} {R : α → α → Prop} (state : ℕ → ℕ → α)
    (p rows tail : ℕ)
    (step : ∀ k < rows, ∀ j < p, R (state k j) (state k (j+1)))
    (seam : ∀ k < rows, state k p = state (k+1) 0)
    (last : ∀ j < tail, R (state rows j) (state rows (j+1))) :
    PathN R (rows*p+tail) (state 0 0) (state rows tail) := by
  have whole (k : ℕ) (hk : k ≤ rows) : PathN R (k*p) (state 0 0) (state k 0) := by
    induction k with
    | zero => exact ⟨fun _ => state 0 0,rfl,rfl,by simp⟩
    | succ t ih =>
      have line : PathN R p (state t 0) (state t p) :=
        ⟨state t,rfl,rfl,step t (by omega)⟩
      rw [seam t (by omega)] at line
      simpa only [Nat.succ_mul] using path_append (ih (by omega)) line
  exact path_append (whole rows le_rfl) ⟨state rows,rfl,rfl,last⟩

end GreedyFrontier

namespace GreedyFrontier

abbrev Queue := Fin 9 → ℕ

def dueAt (q : Queue) (k : ℕ) : ℕ := if h : k < 9 then q ⟨k,h⟩ else 1

def advanceQ (q : Queue) (digit : ℕ) : Queue :=
  fun i => advanceDue (dueAt q) digit i

theorem advanceQ_sound (q : Queue) {digit : ℕ} (hd : digit ≤ 9) :
    dueAt (advanceQ q digit) = advanceDue (dueAt q) digit := by
  funext k
  by_cases h : k < 9
  · simp [dueAt,h,advanceQ]
  · simp [dueAt,advanceDue,h,show k+1 ≠ digit by omega,show ¬k+1<9 by omega]

def queues (initial : Queue) (digit : ℕ → ℕ) : ℕ → Queue
  | 0 => initial
  | j+1 => advanceQ (queues initial digit j) (digit j)

theorem queues_step (q : Queue) (digit : ℕ → ℕ) (j : ℕ) (hd : digit j ≤ 9) :
    dueAt (queues q digit (j+1)) = advanceDue (dueAt (queues q digit j)) (digit j) :=
  advanceQ_sound _ hd

theorem queues_cycle (q : Queue) (digit : ℕ → ℕ) (p : ℕ) (check : queues q digit p = q) :
    dueAt (queues q digit p) = dueAt (queues q digit 0) := congrArg dueAt check

end GreedyFrontier

namespace GreedyPacked

/-- Consecutive little-endian lanes in a natural number. -/
def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2^w * pack w n (fun i => f (i+1)) + f 0

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n (fun i => f i + g i) = pack w n f + pack w n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem pack_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack w n f = pack w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [h 0 (by omega), ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => h (i+1) (by omega))]

theorem lane_bit {w n i b : ℕ} {f : ℕ → ℕ}
    (small : ∀ j < n, f j < 2^w) (hi : i < n) (hb : b < w) :
    (pack w n f).testBit (w*i+b) = (f i).testBit b := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    simp only [pack, Nat.testBit_two_pow_mul_add _ (small 0 (by omega))]
    cases i with
    | zero => simp [hb]
    | succ i =>
      rw [Nat.mul_succ]
      have h : ¬ w*i+w+b < w := by omega
      simp only [h, if_false, show w*i+w+b-w = w*i+b by omega]
      exact ih (fun j hj => small (j+1) (by omega)) (by omega)

end GreedyPacked

namespace GreedyPacked

/-- Recover every absolute value in a phase from its packed nonnegative
increments and its last value using a single division by a one-lane constant. -/
theorem prefix_sum_identity (w n : ℕ) (s : ℕ → ℕ) (h : ∀ i < n, s i ≤ s (i+1)) :
    (2^w-1)*pack w n (fun i => s (i+1)) +
        pack w n (fun i => s (i+1)-s i) + s 0 = (2^w)^n*s n := by
  induction n generalizing s with
  | zero => simp [pack]
  | succ n ih =>
    have tail := ih (fun i => s (i+1)) (fun i hi => h (i+1) (by omega))
    let p := pack w n (fun i => s (i+1+1))
    let q := pack w n (fun i => s (i+1+1)-s (i+1))
    change (2^w-1)*p + q + s 1 = (2^w)^n*s (n+1) at tail
    change (2^w-1)*(2^w*p+s 1) + (2^w*q + (s 1-s 0)) + s 0 = _
    have hd := Nat.sub_add_cancel (h 0 (by omega))
    have hb : 2^w - 1 + 1 = 2^w := Nat.sub_add_cancel (Nat.one_le_two_pow)
    calc
      _ = 2^w*((2^w-1)*p+q) + ((2^w-1)*s 1 + ((s 1-s 0)+s 0)) := by ring
      _ = 2^w*((2^w-1)*p+q) + (2^w-1+1)*s 1 := by rw [hd]; ring
      _ = 2^w*((2^w-1)*p+q+s 1) := by rw [hb]; ring
      _ = _ := by rw [tail,pow_succ]; ring

end GreedyPacked

namespace GreedyPacked

def lane (w p i : ℕ) : ℕ := (p/(2^w)^i) % 2^w

theorem reassemble (w n p : ℕ) (hp : p < (2^w)^n) : pack w n (lane w p) = p := by
  induction n generalizing p with
  | zero => simp only [pow_zero] at hp; simp [pack,show p=0 by omega]
  | succ n ih =>
    have shift (i : ℕ) : lane w p (i+1) = lane w (p/2^w) i := by
      simp only [lane, Nat.div_div_eq_div_mul, pow_succ']
    have tail : p/2^w < (2^w)^n := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ] using hp)
    change 2^w * pack w n (fun i => lane w p (i+1)) + lane w p 0 = p
    rw [show (fun i => lane w p (i+1)) = lane w (p/2^w) from funext shift, ih _ tail]
    simpa only [lane,pow_zero,Nat.div_one] using Nat.div_add_mod p (2^w)

theorem pack_lt (w n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < 2^w) :
    pack w n f < (2^w)^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h0 := h 0 (by omega)
    have ht := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    calc
      pack w (n+1) f = 2^w*pack w n (fun i => f (i+1)) + f 0 := rfl
      _ < 2^w * (pack w n (fun i => f (i+1)) + 1) := by rw [Nat.mul_add_one]; omega
      _ ≤ 2^w*(2^w)^n := Nat.mul_le_mul_left _ ht
      _ = _ := (pow_succ' _ _).symm

theorem pack_scale (w n c : ℕ) (f : ℕ → ℕ) :
    pack w n (fun i => c*f i) = c*pack w n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1))]
    ring

theorem slice {w n k s : ℕ} {f : ℕ → ℕ}
    (hw : 0 < w) (hs : k+s ≤ w) (hf : ∀ i < n, f i < 2^w) :
    (pack w n f >>> k) &&& pack w n (fun _ => 2^s-1) =
      pack w n (fun i => (f i >>> k) % 2^s) := by
  have powle : 2^s ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hmask : ∀ i < n, (2:ℕ)^s-1 < 2^w := fun _ _ => by have := Nat.two_pow_pos s; omega
  have hv : ∀ i < n, (f i >>> k) % 2^s < 2^w :=
    fun _ _ => (Nat.mod_lt _ (Nat.two_pow_pos s)).trans_le powle
  apply Nat.eq_of_testBit_eq
  intro t
  let i := t/w
  let b := t%w
  have hb : b < w := Nat.mod_lt _ hw
  have ht : t = w*i+b := (Nat.div_add_mod _ _).symm
  rw [Nat.testBit_and]
  by_cases hi : i < n
  · rw [ht, lane_bit hmask hi hb, lane_bit hv hi hb, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow]
    by_cases small : b < s
    · have hk : k+b < w := by omega
      rw [Nat.testBit_shiftRight, show k+(w*i+b)=w*i+(k+b) by omega, lane_bit hf hi hk,
        Nat.testBit_shiftRight]
      simp [small]
    · simp [small]
  · have atEnd : w*n ≤ t := by
      have := Nat.mul_le_mul_left w (Nat.le_of_not_gt hi); omega
    have hcap : (2:ℕ)^(w*n) ≤ 2^t := Nat.pow_le_pow_right (by decide) atEnd
    have bound₁ := pack_lt w n _ hmask
    have bound₂ := pack_lt w n _ hv
    rw [← pow_mul] at bound₁ bound₂
    simp [Nat.testBit_lt_two_pow (bound₁.trans_le hcap),
      Nat.testBit_lt_two_pow (bound₂.trans_le hcap)]

end GreedyPacked

namespace GreedyPacked

/-- With a sufficiently wide lane, a constant reciprocal gives the exact
quotient for every candidate value, including nonmultiples. -/
theorem div_by_reciprocal {x d C t : ℕ} (hd : 0 < d) (hc : 0 < C)
    (low : C ≤ d*t) (high : d*t < C+d) (wide : x*d < C) :
    x*t/C = x/d := by
  apply Nat.div_eq_of_lt_le
  · calc
      (x/d)*C ≤ (x/d)*(d*t) := Nat.mul_le_mul_left _ low
      _ = ((x/d)*d)*t := by ring
      _ ≤ x*t := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x d)
  · have hxt : x*(d*t) ≤ x*(C+d) := Nat.mul_le_mul_left _ high.le
    have hx : x < (x/d+1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ x hd
    have hxc : (x+1)*C ≤ ((x/d+1)*d)*C := Nat.mul_le_mul_right _ hx
    have lt : (x*t)*d < ((x/d+1)*C)*d := by
      calc
        (x*t)*d = x*(d*t) := by ring
        _ ≤ x*(C+d) := hxt
        _ < (x+1)*C := by nlinarith
        _ ≤ ((x/d+1)*d)*C := hxc
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right' lt

end GreedyPacked

namespace GreedyPacked

def replicateLane (v n : ℕ) := pack 96 n (fun _ => v)

set_option maxHeartbeats 10000 in
theorem packed_quotient {n d : ℕ} {f : ℕ → ℕ}
    (hd : 0 < d) (hmax : d ≤ 2520) (hf : ∀ i < n, f i < 2^31) :
    ((pack 96 n f * ((2^48+d-1)/d)) >>> 48) &&& replicateLane (2^32-1) n =
      pack 96 n (fun i => f i/d) := by
  let t := (2^48+d-1)/d
  have low : 2^48 ≤ d*t := by
    have h := Nat.lt_mul_div_succ (2^48+d-1) hd
    rw [Nat.mul_add_one] at h
    change 2^48+d-1 < d*t+d at h
    omega
  have high : d*t < 2^48+d := by
    have h := Nat.mul_div_le (2^48+d-1) d
    change d*t ≤ 2^48+d-1 at h
    omega
  have ht : t ≤ 2^49 := by
    have h : t ≤ 2^48+d-1 := Nat.div_le_self _ _
    omega
  have hw (i : ℕ) (hi : i < n) : t*f i < 2^96 := by
    exact (Nat.mul_le_mul ht (hf i hi).le).trans_lt (by decide)
  change ((pack 96 n f * t) >>> 48) &&& pack 96 n (fun _ => 2^32-1) = _
  rw [Nat.mul_comm _ t, ←pack_scale, slice (by decide : 0 < 96) (by decide : 48+32 ≤ 96) hw]
  apply pack_congr
  intro i hi
  have wide : f i*d < 2^48 := (Nat.mul_le_mul (hf i hi).le hmax).trans_lt (by decide)
  have val := div_by_reciprocal hd (by decide : 0 < 2^48) low high wide
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm t, val, Nat.mod_eq_of_lt]
  exact (Nat.div_le_self _ _).trans_lt ((hf i hi).trans_le (by decide))

set_option maxHeartbeats 10000 in
theorem packed_remainder {n d : ℕ} (f : ℕ → ℕ) :
    pack 96 n f - d*pack 96 n (fun i => f i/d) = pack 96 n (fun i => f i%d) := by
  have eq : d*pack 96 n (fun i => f i/d) + pack 96 n (fun i => f i%d) = pack 96 n f := by
    rw [←pack_scale, ←pack_add]
    exact pack_congr fun i _ => Nat.div_add_mod (f i) d
  omega


def gWord (n : ℕ) := replicateLane (2^31) n
def uWord (n : ℕ) := replicateLane 1 n
def bias (n : ℕ) := replicateLane (2^31-1) n
def zeroFlags (n v : ℕ) :=
  gWord n ^^^ ((bias n + v) &&& gWord n)

set_option maxHeartbeats 150000 in
theorem masked_lt {n : ℕ} {x y r : ℕ → ℕ}
    (hx : ∀ i < n, x i < 2^31) (hy : ∀ i < n, y i < 2^31) (hr : ∀ i < n, r i < 2^31)
    (audit : ((bias n + pack 96 n x - pack 96 n y) &&&
      zeroFlags n (pack 96 n r)) = zeroFlags n (pack 96 n r)) :
    ∀ i < n, r i = 0 → y i < x i := by
  let z := fun i => (2^31-1) + x i - y i
  let t := fun i => (2^31-1) + r i
  have hz : ∀ i < n, z i < 2^96 := by intro i hi; have := hx i hi; dsimp [z]; omega
  have ht : ∀ i < n, t i < 2^96 := by intro i hi; have := hr i hi; dsimp [t]; omega
  have ez : pack 96 n z + pack 96 n y = bias n + pack 96 n x := by
    unfold bias replicateLane
    simp only [←pack_add]
    apply pack_congr
    intro i hi
    exact Nat.sub_add_cancel (by have := hy i hi; omega)
  have eqz : bias n + pack 96 n x - pack 96 n y = pack 96 n z := by omega
  have eqt : bias n + pack 96 n r = pack 96 n t := (pack_add 96 n _ _).symm
  unfold zeroFlags at audit
  rw [eqz,eqt] at audit
  intro i hi hzero
  have gbit : (gWord n).testBit (96*i+31) = true := by
    unfold gWord replicateLane
    rw [lane_bit (f := fun _ => 2^31) (fun _ _ => by decide : ∀ _ < n, 2^31 < 2^96) hi (by decide : 31 < 96)]
    exact Nat.testBit_two_pow_self
  have tbit : (t i).testBit 31 = false := by
    apply Nat.testBit_lt_two_pow
    dsimp [t]; rw [hzero]; decide
  have inspect := congrArg (fun a : ℕ => a.testBit (96*i+31)) audit
  simp only [Nat.testBit_and, Nat.testBit_xor, lane_bit hz hi (by decide : 31 < 96),
    lane_bit ht hi (by decide : 31 < 96), gbit,tbit] at inspect
  have hh : (z i).testBit 31 = true := by simpa using inspect
  have := Nat.ge_two_pow_of_testBit hh
  dsimp [z] at this
  omega

end GreedyPacked

namespace GreedyPacked

def ones96 (n : ℕ) : ℕ := ((1 <<< (96*n))-1)/((1 <<< 96)-1)

theorem pack_zero (w n : ℕ) : pack w n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack,ih]

theorem ones96_correct (n : ℕ) : ones96 n = pack 96 n (fun _ => 1) := by
  have h := prefix_sum_identity 96 n (fun _ => 1) (fun _ _ => le_rfl)
  simp only [Nat.sub_self,pack_zero, Nat.add_zero,Nat.mul_one] at h
  have hn : (2^96)^n-1 = (2^96-1)*pack 96 n (fun _ => 1) := by omega
  unfold ones96
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,pow_mul,hn]
  exact Nat.mul_div_cancel_left _ (by decide)

theorem replicate_correct (v n : ℕ) : replicateLane v n = ones96 n*v := by
  rw [ones96_correct, Nat.mul_comm]
  simpa only [replicateLane,Nat.mul_one] using pack_scale 96 n v (fun _ => 1)

theorem masked_word_small {n p b : ℕ} (hb : b ≤ 96)
    (audit : p &&& replicateLane (2^b-1) n = p) :
    pack 96 n (lane 96 p) = p ∧ ∀ i < n, lane 96 p i < 2^b := by
  have hpow : (2:ℕ)^b ≤ 2^96 := Nat.pow_le_pow_right (by decide) hb
  have small : ∀ i < n, 2^b-1 < (2:ℕ)^96 := fun _ _ => by have := Nat.two_pow_pos b; omega
  have hp : p < ((2:ℕ)^96)^n := by
    have hle : p &&& replicateLane (2^b-1) n ≤ replicateLane (2^b-1) n := Nat.and_le_right
    rw [audit] at hle
    exact hle.trans_lt (pack_lt 96 n _ small)
  have eq := reassemble 96 n p hp
  refine ⟨eq,?_⟩
  intro i hi
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  have hfull : ∀ k < n, lane 96 p k < 2^96 := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases low : j < 96
  · have bit := congrArg (fun a : ℕ => a.testBit (96*i+j)) audit
    change (p &&& pack 96 n (fun _ => 2^b-1)).testBit (96*i+j) = p.testBit (96*i+j) at bit
    rw [Nat.testBit_and,lane_bit small hi low, Nat.testBit_two_pow_sub_one] at bit
    have mapped := lane_bit hfull hi low
    rw [eq] at mapped
    simp [Nat.not_lt.mpr hj,mapped] at bit
    exact bit
  · exact Nat.testBit_lt_two_pow ((hfull i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

end GreedyPacked

namespace GreedyPacked

def lowMask (n b : ℕ) := ones96 n*(2^b-1)
def quotientWord (n p d : ℕ) := ((p*((2^48+d-1)/d)) >>> 48) &&& lowMask n 32
def flags (n p d : ℕ) :=
  let g := ones96 n*2^31
  let bias := lowMask n 31
  let r := p-d*quotientWord n p d
  g ^^^ ((bias+r) &&& g)

def passesFresh (n p previous d : ℕ) : Bool :=
  let v := flags n p d
  ((lowMask n 31+p-previous) &&& v) == v

theorem fresh_of_test {n p previous d : ℕ} (hd : 0 < d) (hmax : d ≤ 2520)
    (capP : p &&& lowMask n 31 = p) (capPrev : previous &&& lowMask n 31 = previous)
    (test : passesFresh n p previous d = true) :
    ∀ i < n, d ∣ lane 96 p i → lane 96 previous i < lane 96 p i := by
  have mask (b : ℕ) : lowMask n b = replicateLane (2^b-1) n := (replicate_correct _ _).symm
  rw [mask] at capP capPrev
  obtain ⟨ep,hp⟩ := masked_word_small (by decide : 31 ≤ 96) capP
  obtain ⟨ey,hy⟩ := masked_word_small (by decide : 31 ≤ 96) capPrev
  have eq : quotientWord n p d = pack 96 n (fun i => lane 96 p i / d) := by
    calc
      quotientWord n p d = ((pack 96 n (lane 96 p)*((2^48+d-1)/d)) >>> 48) &&&
          replicateLane (2^32-1) n := by rw [ep, ←mask]; rfl
      _ = _ := packed_quotient hd hmax hp
  have rem : p - d*quotientWord n p d = pack 96 n (fun i => lane 96 p i % d) := by
    calc
      p - d*quotientWord n p d =
          pack 96 n (lane 96 p) - d*pack 96 n (fun i => lane 96 p i / d) := by rw [ep,eq]
      _ = _ := packed_remainder (d := d) (n := n) (lane 96 p)
  have f : flags n p d = zeroFlags n (pack 96 n (fun i => lane 96 p i % d)) := by
    unfold flags zeroFlags gWord bias
    rw [rem,mask,replicate_correct (2^31)]
  unfold passesFresh at test
  have kernelTest := (beq_iff_eq.mp test)
  change ((lowMask n 31+p-previous) &&& flags n p d) = flags n p d at kernelTest
  rw [f,mask] at kernelTest
  have hr : ∀ i < n, lane 96 p i % d < 2^31 := fun i _ =>
    (Nat.mod_lt _ hd).trans_le (hmax.trans (by decide))
  have h := masked_lt hp hy hr (by simpa only [ep,ey,bias] using kernelTest)
  exact fun i hi dvd => h i hi (Nat.mod_eq_zero_of_dvd dvd)

end GreedyPacked

namespace GreedyFrontier

open OMA.S_oeis_a362623

theorem lead_from_bounds {digit x : ℕ} (hd : 0 < digit) (hs : digit < 10)
    (k : ℕ) (lo : digit*10^k ≤ x) (hi : x < (digit+1)*10^k) : lead x = digit := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at lo hi
    have hx : x=digit := by omega
    simp [lead,hx,Nat.digits_of_lt 10 digit hd.ne' hs]
  | succ k ih =>
    have hlo : digit*10^k ≤ x/10 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ,Nat.mul_assoc] using lo)
    have hhi : x/10 < (digit+1)*10^k :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ,Nat.mul_assoc] using hi)
    have nonzero : x/10 ≠ 0 := by have := Nat.mul_pos hd (Nat.pow_pos (by decide : 0<10) (n:=k)); omega
    rw [← ih hlo hhi]
    unfold lead
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega : x ≠ 0),List.getLastD_cons]
    cases h : Nat.digits 10 (x/10) with
    | nil => exact False.elim (nonzero (Nat.digits_eq_nil_iff_eq_zero.mp h))
    | cons a l => rfl

end GreedyFrontier

namespace GreedyPacked

theorem pack_eq_zero {w n : ℕ} {f : ℕ → ℕ} (eq : pack w n f = 0) :
    ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pack,Nat.add_eq_zero,Nat.mul_eq_zero] at eq
    intro i hi
    cases i with
    | zero => exact eq.2
    | succ i =>
      exact ih (eq.1.resolve_left (Nat.two_pow_pos w).ne') i (by omega)

theorem divisors_of_test {n p d : ℕ} (hd : 0 < d) (hmax : d ≤ 2520)
    (capP : p &&& lowMask n 31 = p) (test : p = d*quotientWord n p d) :
    ∀ i < n, d ∣ lane 96 p i := by
  have mask (b : ℕ) : lowMask n b = replicateLane (2^b-1) n := (replicate_correct _ _).symm
  rw [mask] at capP
  obtain ⟨ep,hp⟩ := masked_word_small (by decide : 31 ≤ 96) capP
  have eq : quotientWord n p d = pack 96 n (fun i => lane 96 p i / d) := by
    calc
      quotientWord n p d = ((pack 96 n (lane 96 p)*((2^48+d-1)/d)) >>> 48) &&&
          replicateLane (2^32-1) n := by rw [ep, ←mask]; rfl
      _ = _ := packed_quotient hd hmax hp
  rw [eq] at test
  have rem := packed_remainder (n := n) (d := d) (lane 96 p)
  rw [ep,←test,Nat.sub_self] at rem
  exact fun i hi => Nat.dvd_of_mod_eq_zero (pack_eq_zero rem.symm i hi)

end GreedyPacked

namespace GreedyPacked

theorem lane_head (w top x : ℕ) (hx : x < 2^w) :
    lane w (x+2^w*top) 0 = x := by
  simp [lane, Nat.mod_eq_of_lt hx]

theorem lane_tail (w top x i : ℕ) (hx : x < 2^w) :
    lane w (x+2^w*top) (i+1) = lane w top i := by
  simp only [lane,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hx,Nat.zero_add]

theorem lane_pack {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ j<n, f j < 2^w) :
    ∀ i<n, lane w (pack w n f) i = f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    intro i hi
    rw [pack,Nat.add_comm]
    cases i with
    | zero => exact lane_head _ _ _ (hf 0 (by omega))
    | succ i =>
      rw [lane_tail _ _ _ _ (hf 0 (by omega))]
      exact ih (fun j hj => hf (j+1) (by omega)) i (by omega)

theorem lane_cut {w n i : ℕ} (x : ℕ) (hi : i<n) :
    lane w (x % (2^w)^n) i = lane w x i := by
  unfold lane
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show i+1≤n by omega)
  rw [show n=i+(1+t) by omega,pow_add,Nat.mod_mul_right_div_self,pow_add,pow_one,Nat.mod_mul_right_mod]

theorem lane_same {n i v : ℕ} (hi : i<n) (hv : v < 2^96) :
    lane 96 (ones96 n * v) i = v := by
  rw [← replicate_correct]
  exact lane_pack (fun _ _ => hv) i hi

open GreedyFrontier

/-- The prior frontier for one demand across all repetitions of a period. -/
def historyWord (base : ℕ → ℕ) (ds words : ℕ → ℕ) (p j e rows : ℕ) : ℕ :=
  let cap := (1:ℕ) <<< (96*rows)
  match lastSlot ds e j with
  | some s => words s % cap
  | none =>
    match lastSlot ds e p with
    | some s => (base e + ((words s) <<< 96)) % cap
    | none => ones96 rows * base e

theorem lane_history (base : ℕ → ℕ) (ds words : ℕ → ℕ) (p j e rows i : ℕ)
    (hv : base e < 2^96) (hi : i<rows) :
    lane 96 (historyWord base ds words p j e rows) i =
    before base ds p (fun k s => lane 96 (words s) k) i j e := by
  unfold historyWord before
  simp only [Nat.shiftLeft_eq,Nat.one_mul,pow_mul,Nat.mul_comm (words _)]
  cases h : lastSlot ds e j with
  | some s => exact lane_cut (words s) hi
  | none =>
    simp only [Option.map_none,Option.getD_none]
    cases hh : lastSlot ds e p with
    | none => cases i <;> simp [rowStart,hh,lane_same hi hv]
    | some s =>
      rw [lane_cut _ hi]
      cases i with
      | zero => simpa [rowStart] using lane_head 96 (words s) (base e) hv
      | succ i => simpa [rowStart,hh] using lane_tail 96 (words s) (base e) i hv

end GreedyPacked

namespace GreedyFrontier

open GreedyPacked OMA.S_oeis_a362623

def slotHeight (rows tail j : ℕ) : ℕ := rows + if j < tail then 1 else 0

def cap (n w : ℕ) := (w &&& lowMask n 31) == w

def columnCheck (n word d digit places : ℕ) : Bool :=
  let lo := digit*10^places-1
  let hi := (digit+1)*10^places
  let lower := ones96 n*lo
  let upper := ones96 n*hi
  decide (0<digit ∧ digit<10 ∧ hi<2^31 ∧ 0<d ∧ d≤2520) &&
  cap n word && cap n lower && cap n upper &&
  (word == d*quotientWord n word d) && passesFresh n word lower 1 && passesFresh n upper word 1

theorem columnCheck_sound {n word d digit places : ℕ} (c : columnCheck n word d digit places = true) :
    ∀ i<n, 0 < lane 96 word i ∧ d ∣ lane 96 word i ∧ lead (lane 96 word i) = digit := by
  simp only [columnCheck,Bool.and_eq_true,decide_eq_true_eq,cap,beq_iff_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨hdigit,hsmall,hhi,hd,hmax⟩,cw⟩,cl⟩,cu⟩,mul⟩,lower⟩,upper⟩ := c
  intro i hi
  have top := fresh_of_test (by decide) (by decide) cu cw upper i hi (one_dvd _)
  have bottom := fresh_of_test (by decide) (by decide) cw cl lower i hi (one_dvd _)
  have range : digit*10^places < (digit+1)*10^places := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  rw [lane_same hi (v := (digit+1)*10^places) (by omega)] at top
  rw [lane_same hi (v := digit*10^places-1) (by omega)] at bottom
  have pos : 0 < digit*10^places := Nat.mul_pos hdigit (by positivity)
  exact ⟨by omega,divisors_of_test hd hmax cw mul i hi,
    lead_from_bounds hdigit hsmall places (by omega) top⟩

theorem before_inactive {demand : ℕ → ℕ} {e p j : ℕ} (hj : j≤p)
    (h : ∀ c<p, e ≠ demand c) : lastSlot demand e j = none := by
  induction j with
  | zero => rfl
  | succ j ih => simp [lastSlot,h j (by omega),ih (by omega)]

theorem before_zero {base : ℕ → ℕ} {demand : ℕ → ℕ} {e p j : ℕ} (hj : j≤p)
    (value : ℕ → ℕ → ℕ) (k : ℕ) (baseZero : base e = 0)
    (h : ∀ c<p, e ≠ demand c) : before base demand p value k j e = 0 := by
  have h₁ := before_inactive hj h
  have h₂ := before_inactive le_rfl h
  cases k <;> simp [before,h₁,h₂,rowStart,baseZero]

theorem epoch_path (initial : TraceState) (q : Queue) (hq : initial.due = dueAt q)
    (p rows tail : ℕ) (hp : 0 < p) (ht : tail ≤ p)
    (ds words digits places : ℕ → ℕ) (active : Finset ℕ)
    (cycle : queues q digits p = q)
    (dem : ∀ j<p, dueAt (queues q digits j) 0 = ds j)
    (small : ∀ j<p, digits j ≤ 9)
    (finit : ∀ e, e ∉ active → initial.frontier e = 0)
    (used : ∀ j<p, ds j ∈ active)
    (bounded : ∀ e ∈ active, initial.frontier e < 2^96)
    (cols : ∀ j<p, columnCheck (slotHeight rows tail j) (words j) (ds j) (digits j) (places j) = true)
    (checks : ∀ j<p, ∀ e ∈ active,
      let n := slotHeight rows tail j
      let prev := historyWord initial.frontier ds words p j e n
      (prev &&& lowMask n 31 = prev) ∧
      (words j &&& lowMask n 31 = words j) ∧
      0<e ∧ e≤2520 ∧ passesFresh n (words j) prev e = true) :
    let val := fun k s => lane 96 (words s) k
    let state := atSlot initial p ds val (fun j => dueAt (queues q digits j))
    PathN TraceStep (rows*p+tail) initial (state rows tail) := by
  dsimp only
  let val := fun k s => lane 96 (words s) k
  let state := atSlot initial p ds val (fun j => dueAt (queues q digits j))
  have first : state 0 0 = initial := by
    cases initial
    simp only [state,atSlot,queues,precedingValue,TraceState.mk.injEq,and_true]
    exact ⟨rfl,hq.symm⟩
  have step (k j : ℕ) (hj : j<p) (hk : k<slotHeight rows tail j) :
      TraceStep (state k j) (state k (j+1)) := by
    obtain ⟨pos,div,dig⟩ := columnCheck_sound (cols j hj) k hk
    apply slot_step initial p ds val _ k j (digits j) (dem j hj)
      (queues_step _ _ _ (small j hj)) dig pos div
    intro e he
    by_cases ha : e ∈ active
    · obtain ⟨cprev,cw,hpos,hmax,test⟩ := checks j hj e ha
      have lt := fresh_of_test hpos hmax cw cprev test k hk he
      rw [lane_history _ _ _ _ _ _ _ _ (bounded _ ha) hk] at lt
      exact lt
    · rw [before_zero hj.le val k (finit _ ha) (fun s hs eq => ha (eq ▸ used s hs))]
      exact pos
  rw [←first]
  exact rectangular_path state p rows tail
    (fun k hk j hj => step k j hj (by unfold slotHeight; split <;> omega))
    (fun k _ => slot_seam initial hp ds val _ (queues_cycle _ _ _ cycle) k)
    (fun j hj => step rows j (hj.trans_le ht) (by simp [slotHeight,hj]))

end GreedyFrontier

namespace GreedyFrontier
open OMA.S_oeis_a362623

structure SmallState where
  fronts : List (ℕ × ℕ)
  pending : Queue
  last : ℕ
  deriving DecidableEq

def lookupFront : List (ℕ × ℕ) → ℕ → ℕ
  | [],_ => 0
  | (d,x)::xs,e => if e=d then x else lookupFront xs e

def SmallState.trace (s : SmallState) : TraceState :=
  ⟨lookupFront s.fronts, dueAt s.pending, s.last⟩

def putFront (d x : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(d,x)]
  | (e,y)::es => if e=d then (d,x)::es else (e,y)::putFront d x es

theorem lookup_put (d x : ℕ) (l : List (ℕ × ℕ)) :
    lookupFront (putFront d x l) = Function.update (lookupFront l) d x := by
  funext i
  induction l with
  | nil => by_cases hi : i=d <;> simp [putFront,lookupFront,Function.update,hi]
  | cons pair l ih =>
    obtain ⟨e,v⟩ := pair
    by_cases he : e=d
    · subst e
      by_cases hi : i=d <;> simp [putFront,lookupFront,Function.update,hi]
    · by_cases hi : i=e
      · subst i; simp [putFront,he,lookupFront,Function.update]
      · by_cases hid : i=d
        · subst i
          simpa [putFront,lookupFront,he,hi,Function.update] using ih
        · simpa [putFront,lookupFront,he,hi,hid,Function.update] using ih

def takeValue (s : SmallState) (x : ℕ) : SmallState :=
  ⟨putFront (s.pending 0) x s.fronts, advanceQ s.pending (lead x),x⟩

def freshCheck (s : SmallState) (x : ℕ) : Bool :=
  decide (0<x ∧ s.pending 0 ∣ x ∧ lead x ≤ 9) &&
  s.fronts.all fun p => decide (p.1 ∣ x → p.2 < x)

theorem lookup_lt {x : ℕ} (hx : 0<x) (l : List (ℕ × ℕ))
    (h : ∀ p ∈ l, p.1 ∣ x → p.2 < x) (e : ℕ) (he : e ∣ x) : lookupFront l e < x := by
  induction l with
  | nil => exact hx
  | cons pair l ih =>
    obtain ⟨d,v⟩ := pair
    by_cases hd : e=d
    · subst e; simpa [lookupFront] using h (d,v) (by simp) he
    · simpa [lookupFront,hd] using ih (fun p hp => h p (by simp [hp]))

theorem lookup_absent (l : List (ℕ × ℕ)) (e : ℕ) (h : e ∉ l.map Prod.fst) :
    lookupFront l e = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨d,v⟩ := a
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simpa [lookupFront,h.1] using ih h.2

theorem scalar_step (s : SmallState) (x : ℕ) (ok : freshCheck s x = true) :
    TraceStep s.trace (takeValue s x).trace := by
  simp only [freshCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨pos,dvd,bound⟩,test⟩ := ok
  refine ⟨pos,dvd,?_,?_,?_⟩
  · rintro ⟨_,e,he,hle⟩
    exact (lookup_lt pos s.fronts test e he).not_ge hle
  · exact lookup_put _ _ _
  · exact fun k => congrFun (advanceQ_sound s.pending bound) k

def replay : SmallState → List ℕ → Option SmallState
  | s,[] => some s
  | s,x::xs => if freshCheck s x then replay (takeValue s x) xs else none

theorem replay_sound (s : SmallState) (xs : List ℕ) (t : SmallState)
    (ok : replay s xs = some t) : PathN TraceStep xs.length s.trace t.trace := by
  induction xs generalizing s with
  | nil => have : s=t := Option.some.inj ok; subst t; exact ⟨fun _ => s.trace,rfl,rfl,by simp⟩
  | cons x xs ih =>
    simp only [replay] at ok
    split at ok
    next yes =>
      have single : PathN TraceStep 1 s.trace (takeValue s x).trace := by
        refine ⟨fun i => if i=0 then s.trace else (takeValue s x).trace,by simp,by simp,?_⟩
        intro i hi
        have : i=0 := by omega
        subst i
        simpa using scalar_step s x yes
      simpa [Nat.add_comm] using path_append single (ih _ ok)
    next => contradiction

end GreedyFrontier

namespace GreedyFrontier
open GreedyPacked

structure Column where
  demand : ℕ
  word : ℕ
  digit : ℕ
  places : ℕ
  deriving Inhabited

structure Batch where
  cols : List Column
  rows : ℕ
  tail : ℕ

def Batch.col (b : Batch) (j : ℕ) : Column := b.cols.getD j default
def Batch.d (b : Batch) (j : ℕ) := (b.col j).demand
def Batch.w (b : Batch) (j : ℕ) := (b.col j).word
def Batch.digit (b : Batch) (j : ℕ) := (b.col j).digit
def Batch.value (b : Batch) (k j : ℕ) := lane 96 (b.w j) k

def Batch.keys (b : Batch) (s : SmallState) : List ℕ :=
  ((s.fronts.map Prod.fst) ++ (List.range b.cols.length).map b.d).eraseDups

def Batch.state (b : Batch) (s : SmallState) :=
  atSlot s.trace b.cols.length b.d b.value (fun j => dueAt (queues s.pending b.digit j))

def Batch.finish (b : Batch) (s : SmallState) : SmallState :=
  let st := b.state s b.rows b.tail
  ⟨(b.keys s).map (fun e => (e,st.frontier e)),queues s.pending b.digit b.tail,st.last⟩

theorem lookup_mapped (l : List ℕ) (f : ℕ → ℕ) (e : ℕ) :
    lookupFront (l.map fun d => (d,f d)) e = if e∈l then f e else 0 := by
  induction l with
  | nil => simp [lookupFront]
  | cons d ds ih =>
    by_cases h : e=d
    · subst e; simp [lookupFront]
    · simp [lookupFront,h,ih]

theorem Batch.base_zero (b : Batch) (s : SmallState) {e : ℕ} (he : e ∉ b.keys s) :
    s.trace.frontier e = 0 := by
  apply lookup_absent
  exact fun h => he (by simp [keys,h])

theorem Batch.d_mem (b : Batch) (s : SmallState) {j : ℕ} (hj : j<b.cols.length) : b.d j ∈ b.keys s := by
  simp only [keys,List.mem_eraseDups,List.mem_append,List.mem_map,List.mem_range]
  exact Or.inr ⟨j,hj,rfl⟩

theorem Batch.finish_eq (b : Batch) (s : SmallState) (ht : b.tail ≤ b.cols.length) :
    (b.finish s).trace = b.state s b.rows b.tail := by
  unfold finish SmallState.trace state atSlot
  congr 1
  funext e
  rw [lookup_mapped]
  by_cases h : e ∈ b.keys s
  · simp [h]
  · simp only [h,↓reduceIte]
    exact (before_zero ht b.value b.rows (b.base_zero s h)
      (fun j hj eq => h (eq ▸ b.d_mem s hj))).symm

def Batch.testColumn (b : Batch) (s : SmallState) (keys : List ℕ) (j : ℕ) : Bool :=
  let n := slotHeight b.rows b.tail j
  let w := b.w j
  (dueAt (queues s.pending b.digit j) 0 == b.d j) &&
    decide (b.digit j ≤ 9) && columnCheck n w (b.d j) (b.digit j) (b.col j).places &&
    cap n w && keys.all fun e =>
      let prev := historyWord s.trace.frontier b.d b.w b.cols.length j e n
      cap n prev && decide (0<e ∧ e≤2520) && passesFresh n w prev e

def Batch.check (b : Batch) (s : SmallState) : Bool :=
  let p := b.cols.length
  let keys := b.keys s
  decide (0<p ∧ b.tail≤p) &&
    (List.finRange 9).all (fun i => queues s.pending b.digit p i == s.pending i) &&
    keys.all (fun e => decide (s.trace.frontier e < 2^96)) &&
    (List.range p).all (b.testColumn s keys)

theorem Batch.sound (b : Batch) (s : SmallState) (h : b.check s = true) :
    PathN TraceStep (b.rows*b.cols.length+b.tail) s.trace (b.finish s).trace := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,
    List.mem_finRange,forall_true_left,List.mem_range] at h
  obtain ⟨⟨⟨⟨hp,ht⟩,cycle⟩,bounded⟩,col⟩ := h
  simp only [testColumn,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,cap] at col
  rw [b.finish_eq s ht]
  apply epoch_path s.trace s.pending rfl _ _ _ hp ht b.d b.w b.digit (fun j => (b.col j).places) (b.keys s).toFinset
  · exact funext cycle
  · exact fun j hj => (col j hj).1.1.1.1
  · exact fun j hj => (col j hj).1.1.1.2
  · exact fun e he => b.base_zero s (by simpa using he)
  · exact fun j hj => List.mem_toFinset.mpr (b.d_mem s hj)
  · exact fun e he => bounded e (List.mem_toFinset.mp he)
  · exact fun j hj => (col j hj).1.1.2
  · intro j hj e he
    have t := (col j hj).2 e (List.mem_toFinset.mp he)
    exact ⟨t.1.1,(col j hj).1.2,t.1.2.1,t.1.2.2,t.2⟩

end GreedyFrontier

namespace GreedyGaps

def tileCopy (packed n dist count : ℕ) : ℕ :=
  let pat := packed >>> (96*(n-dist))
  let mask := ((1:ℕ) <<< (96*count))-1
  if count ≤ dist then pat &&& mask
  else if count ≤ 2*dist then (pat ||| (pat <<< (96*dist))) &&& mask
  else
    let repeats := (count+dist-1)/dist
    (pat*((((1:ℕ) <<< (96*dist*repeats))-1)/(((1:ℕ) <<< (96*dist))-1))) &&& mask

end GreedyGaps

namespace GreedyFrontier

structure EpochData where
  values : List ℕ
  period : Option Batch

def EpochData.steps (e : EpochData) := e.values.length +
  (e.period.map fun b => b.rows*b.cols.length+b.tail).getD 0

def EpochData.run (e : EpochData) (s : SmallState) : Option SmallState := do
  let t ← replay s e.values
  match e.period with
  | none => some t
  | some b => if b.check t then some (b.finish t) else none

theorem EpochData.sound (e : EpochData) (s t : SmallState) (ok : e.run s = some t) :
    PathN TraceStep e.steps s.trace t.trace := by
  cases hr : replay s e.values with
  | none => simp [run,hr] at ok
  | some u =>
    have path := replay_sound s e.values u hr
    cases hb : e.period with
    | none =>
      simp [run,hr,hb] at ok
      subst t
      simpa [steps,hb] using path
    | some b =>
      by_cases chk : b.check u = true
      · simp [run,hr,hb,chk] at ok
        subst t
        simpa [steps,hb] using path_append path (b.sound u chk)
      · simp [run,hr,hb,chk] at ok

def runMany : List EpochData → SmallState → Option (ℕ × SmallState)
  | [],s => some (0,s)
  | e::es,s => do
    let t ← e.run s
    let (n,u) ← runMany es t
    return (e.steps+n,u)

theorem runMany_sound (es : List EpochData) (s t : SmallState) (n : ℕ)
    (ok : runMany es s = some (n,t)) : PathN TraceStep n s.trace t.trace := by
  induction es generalizing s n with
  | nil =>
    simp [runMany] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨fun _ => s.trace,rfl,rfl,by simp⟩
  | cons e es ih =>
    cases h₁ : e.run s with
    | none => simp [runMany,h₁] at ok
    | some u =>
      cases h₂ : runMany es u with
      | none => simp [runMany,h₁,h₂] at ok
      | some pair =>
        obtain ⟨m,v⟩ := pair
        simp [runMany,h₁,h₂] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact path_append (e.sound s u h₁) (ih u m h₂)

def SmallState.matches (s t : SmallState) : Bool :=
  (s.fronts == t.fronts) && (List.finRange 9).all (fun i => s.pending i == t.pending i) &&
  (s.last == t.last)

theorem SmallState.eq_of_matches (s t : SmallState) (h : s.matches t = true) : s=t := by
  simp only [SmallState.matches,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_finRange,
    forall_true_left] at h
  cases s; cases t
  congr 1
  · exact h.1.1
  · exact funext h.1.2
  · exact h.2

def checkGroup (es : List EpochData) (s t : SmallState) (n : ℕ) : Bool :=
  match runMany es s with
  | none => false
  | some (m,u) => (m==n) && u.matches t

theorem path_of_check (es : List EpochData) (s t : SmallState) (n : ℕ)
    (check : checkGroup es s t n = true) : PathN TraceStep n s.trace t.trace := by
  cases hr : runMany es s with
  | none => simp [checkGroup,hr] at check
  | some pair =>
    obtain ⟨m,u⟩ := pair
    simp only [checkGroup,hr,Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨rfl,eq⟩ := check
    rw [←u.eq_of_matches t eq]
    exact runMany_sound es s u m hr

end GreedyFrontier

namespace GreedyFrontier
open OMA.S_oeis_a362623

/-- A run with a fixed demand and leading digit can use the increasing
enumeration of any fresh set with the specified maximum. -/
theorem fixed_path (s : TraceState) (d digit n last : ℕ) (u : Finset ℕ)
    (size : u.card=n) (hn : 0<n) (hlast : last∈u) (upper : ∀ x∈u, x≤last)
    (good : ∀ x∈u, 0<x ∧ d∣x ∧ ¬ Used s.frontier x ∧ lead x=digit)
    (demand : s.due 0 = d) (fixed : advanceDue s.due digit = s.due) :
    PathN TraceStep n s ⟨Function.update s.frontier d last,s.due,last⟩ := by
  classical
  let values := u.orderEmbOfFin size
  let value (i : ℕ) := if h : i<n then values ⟨i,h⟩ else last
  have mem (i) (hi : i<n) : value i∈u := by
    simpa [value,hi,values] using u.orderEmbOfFin_mem size ⟨i,hi⟩
  have inc {i j : ℕ} (hij : i<j) (hj : j<n) : value i < value j := by
    have hi := hij.trans hj
    simpa [value,hi,hj] using values.strictMono (show (⟨i,hi⟩ : Fin n)<⟨j,hj⟩ from hij)
  let state : ℕ → TraceState
    | 0 => s
    | i+1 => ⟨Function.update s.frontier d (value i),s.due,value i⟩
  have atEnd : value (n-1)=last := by
    have h := Finset.orderEmbOfFin_last (s:=u) size hn
    have maxeq : u.max' ⟨last,hlast⟩ = last :=
      le_antisymm (upper _ (u.max'_mem _)) (u.le_max' _ hlast)
    simpa [value,show n-1<n by omega,values,maxeq] using h
  refine ⟨state,rfl,?_,?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa [state] using congrArg (fun x => TraceState.mk (Function.update s.frontier d x) s.due x) atEnd
  · intro i hi
    obtain ⟨hp,hd,hfresh,hdig⟩ := good _ (mem i hi)
    have due : (state i).due=s.due := by cases i <;> rfl
    refine ⟨hp,by simpa [due,demand] using hd,?_,?_,?_⟩
    · cases i with
      | zero => exact hfresh
      | succ j =>
        rintro ⟨hx,e,he,hbound⟩
        change value (j+1) ≤ Function.update s.frontier d (value j) e at hbound
        by_cases eq : e=d
        · subst e
          rw [Function.update_self] at hbound
          exact (inc (Nat.lt_succ_self j) hi).not_ge hbound
        · rw [Function.update_of_ne eq] at hbound
          exact hfresh ⟨hx,e,he,hbound⟩
    · rw [due,demand]
      cases i with
      | zero => rfl
      | succ j => exact (Function.update_idem _ _ _).symm
    · intro k
      change s.due k = _
      rw [due,show (state (i+1)).last=value i from rfl,hdig]
      exact (congrFun fixed k).symm

end GreedyFrontier

namespace GreedyFrontier

def below (r x : ℕ) := (x+2519-r)/2520

def cutoff (l : List (ℕ × ℕ)) (lo r : ℕ) := max lo (ceilingAt l r)

def span (l : List (ℕ × ℕ)) (d lo hi r : ℕ) :=
  if d ∣ r+1 then below r hi - below r (cutoff l lo r) else 0

def rowSet (l : List (ℕ × ℕ)) (d lo hi r : ℕ) : Finset ℕ :=
  (Finset.range (span l d lo hi r)).image fun i =>
    2520*(i+below r (cutoff l lo r))+r+1

def freeSet (l : List (ℕ × ℕ)) (d lo hi : ℕ) (R : ℕ := 2520) :=
  (Finset.range R).biUnion (rowSet l d lo hi)

def countFree (l : List (ℕ × ℕ)) (d lo hi : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countFree l d lo hi n + span l d lo hi n

theorem free_card (l : List (ℕ × ℕ)) (d lo hi : ℕ) :
    (freeSet l d lo hi).card = countFree l d lo hi 2520 := by
  have disj : Set.PairwiseDisjoint (Finset.range 2520 : Finset ℕ) (rowSet l d lo hi) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hva
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hvb
    have ha : a<2520 := Finset.mem_range.mp ha
    have hb : b<2520 := Finset.mem_range.mp hb
    exact ne (by omega)
  unfold freeSet
  rw [Finset.card_biUnion disj]
  have rowCard (r) : (rowSet l d lo hi r).card=span l d lo hi r := by
    unfold rowSet
    rw [Finset.card_image_of_injective _ (by intro i j h; dsimp at h; omega),Finset.card_range]
  simp only [rowCard]
  generalize (2520:ℕ)=n
  induction n with
  | zero => simp [countFree]
  | succ n ih => rw [Finset.sum_range_succ,ih,countFree]

theorem lookup_present (l : List (ℕ × ℕ)) (e : ℕ) (positive : 0<lookupFront l e) :
    (e,lookupFront l e)∈l := by
  induction l with
  | nil => simp [lookupFront] at positive
  | cons p ps ih =>
    obtain ⟨d,v⟩ := p
    by_cases eq : e=d
    · subst e; simp [lookupFront]
    · simp only [lookupFront,eq,↓reduceIte] at positive ⊢
      exact List.mem_cons_of_mem _ (ih positive)

set_option maxRecDepth 8192 in
theorem enumerate_free {l : List (ℕ × ℕ)} {d lo hi x : ℕ}
    {R : ℕ} (hrange : R≤2520) (hd : d∣2520) (divs : ∀ p∈l, p.1∣2520) (h : x∈freeSet l d lo hi R) :
    lo<x ∧ x≤hi ∧ d∣x ∧ ¬ Used (lookupFront l) x := by
  unfold freeSet at h
  obtain ⟨r,hr,mem⟩ := Finset.mem_biUnion.mp h
  have hr : r<2520 := (Finset.mem_range.mp hr).trans_le hrange
  unfold rowSet at mem
  obtain ⟨i,hbound,rfl⟩ := Finset.mem_image.mp mem
  have bound := Finset.mem_range.mp hbound
  by_cases hrd : d ∣ r+1
  · simp only [span,hrd,↓reduceIte] at bound
    have base : lo ≤ cutoff l lo r := le_max_left _ _
    have low : cutoff l lo r < 2520*(i+below r (cutoff l lo r))+r+1 := by unfold below; omega
    have high : 2520*(i+below r (cutoff l lo r))+r+1 ≤ hi := by unfold below at *; omega
    refine ⟨base.trans_lt low,high,?_,?_⟩
    · simpa [Nat.add_assoc] using dvd_add (dvd_mul_of_dvd_left hd (i+below r (cutoff l lo r))) hrd
    · rintro ⟨hx,e,he,hused⟩
      have positive : 0<lookupFront l e := by omega
      have present := lookup_present l e positive
      have ed : e∣2520 := divs _ present
      have rem : e∣r+1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ed _)).mpr
        (by simpa [Nat.add_assoc] using he)
      have cut := (le_ceilingAt present rem).trans (le_max_right lo _)
      change lookupFront l e ≤ cutoff l lo r at cut
      omega
  · simp [span,hrd] at bound

theorem last_free {l : List (ℕ × ℕ)} {d lo hi R : ℕ} (hrange : 2520≤R) (pos : 0<hi)
    (rem : d∣(hi-1)%2520+1) (free : cutoff l lo ((hi-1)%2520)<hi) :
    hi∈freeSet l d lo hi R := by
  let r := (hi-1)%2520
  let k := (hi-1)/2520
  have hr : r<2520 := Nat.mod_lt _ (by decide)
  have eq : 2520*k+r+1=hi := by dsimp [k,r]; omega
  have hcut : cutoff l lo r<hi := free
  have low : below r (cutoff l lo r) ≤ k := by unfold below; omega
  unfold freeSet
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_range.mpr (hr.trans_le hrange),Finset.mem_image.mpr ⟨k-below r (cutoff l lo r),?_,?_⟩⟩
  · apply Finset.mem_range.mpr
    have hrem : d∣r+1 := rem
    simp only [span,hrem,↓reduceIte,below]
    unfold below at low
    omega
  · rw [Nat.sub_add_cancel low,eq]

end GreedyFrontier

namespace GreedyFrontier
open OMA.S_oeis_a362623

structure FixedBlock where
  demand : ℕ
  digit : ℕ
  places : ℕ
  steps : ℕ
  last : ℕ

def FixedBlock.floor (b : FixedBlock) := b.digit*10^b.places-1

def FixedBlock.check (b : FixedBlock) (s : SmallState) : Bool :=
  let rem := (b.last-1)%2520
  decide (0<b.steps ∧ 0<b.digit ∧ b.digit<10 ∧ 0<b.last ∧ b.last<(b.digit+1)*10^b.places ∧
    b.demand∣2520 ∧ b.demand∣rem+1 ∧ cutoff s.fronts b.floor rem<b.last) &&
  (s.pending 0 == b.demand) &&
  (List.finRange 9).all (fun i => advanceQ s.pending b.digit i == s.pending i) &&
  s.fronts.all (fun p => decide (p.1∣2520)) &&
  (countFree s.fronts b.demand b.floor b.last 2520 == b.steps)

def FixedBlock.finish (b : FixedBlock) (s : SmallState) : SmallState :=
  ⟨putFront b.demand b.last s.fronts,s.pending,b.last⟩

set_option maxRecDepth 32768 in
theorem FixedBlock.sound (b : FixedBlock) (s : SmallState) (ok : b.check s = true) :
    PathN TraceStep b.steps s.trace (b.finish s).trace := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_true_left,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨steps,digit,small,positive,upper,div,rem,fresh⟩,demand⟩,cycle⟩,divs⟩,count⟩ := ok
  have hq : advanceQ s.pending b.digit=s.pending := funext cycle
  have endEq : (b.finish s).trace =
      ⟨Function.update s.trace.frontier b.demand b.last,s.trace.due,b.last⟩ := by
    unfold finish SmallState.trace
    rw [lookup_put]
  rw [endEq]
  let u := freeSet s.fronts b.demand b.floor b.last
  have lastMem : b.last∈u := last_free (l:=s.fronts) (d:=b.demand) (lo:=b.floor) (hi:=b.last) (R:=2520) le_rfl positive rem fresh
  apply fixed_path _ _ b.digit _ _ u
    ((free_card s.fronts b.demand b.floor b.last).trans count) steps lastMem
  · intro x hx
    exact (enumerate_free (l:=s.fronts) (d:=b.demand) (lo:=b.floor) (hi:=b.last) (x:=x) (R:=2520) le_rfl div divs hx).2.1
  · intro x hx
    obtain ⟨lo,hi,mult,clear⟩ := enumerate_free (l:=s.fronts) (d:=b.demand) (lo:=b.floor) (hi:=b.last) (x:=x) (R:=2520) le_rfl div divs hx
    have base : 0<b.digit*10^b.places := Nat.mul_pos digit (by positivity)
    unfold floor at lo
    exact ⟨by omega,mult,clear,lead_from_bounds digit small _ (by omega) (hi.trans_lt upper)⟩
  · simpa [SmallState.trace,dueAt] using demand
  · simpa only [SmallState.trace,←advanceQ_sound s.pending (show b.digit≤9 by omega),hq]

end GreedyFrontier

namespace GreedyFrontier

/-- Store the unconsumed input in 64-byte pieces so reading one variable length
integer only shifts a small cached number. -/
structure Reader where
  data : ℕ
  cache : ℕ
  left : ℕ

def Reader.next (r : Reader) : ℕ × Reader :=
  if r.left = 0 then
    let chunk := r.data &&& (((1:ℕ) <<< 512)-1)
    (chunk &&& 255,⟨r.data >>> 512,chunk >>> 8,63⟩)
  else (r.cache &&& 255,⟨r.data,r.cache >>> 8,r.left-1⟩)

def readVar : ℕ → Reader → ℕ × Reader
  | 0,r => (0,r)
  | fuel+1,r =>
    let (b,r) := r.next
    if b < 128 then (b,r)
    else let (v,r) := readVar fuel r
         ((v <<< 7)+(b-128),r)

def readGaps (target : ℕ) : ℕ → Reader → ℕ → ℕ → ℕ × Reader
  | 0,r,_,word => (word,r)
  | fuel+1,r,n,word =>
    if n≥target then (word,r)
    else
      let (v,r) := readVar 5 r
      if v=0 then
        let (dist,r) := readVar 5 r
        let (len,r) := readVar 5 r
        let pat := GreedyGaps.tileCopy word n dist len
        readGaps target fuel r (n+len) (word ||| (pat <<< (96*n)))
      else readGaps target fuel r (n+1) (word ||| (v <<< (96*n)))

end GreedyFrontier

namespace GreedyFrontier

abbrev Quotients := List (ℕ × ℕ)

def readStart (previous : Quotients) (r : Reader) : ℕ × ℕ × Quotients × Reader :=
  let (d,r) := readVar 5 r
  let (delta,r) := readVar 5 r
  let q := lookupFront previous d + delta
  (d,q,putFront d q previous,r)

def readScalarValues : ℕ → Quotients → Reader → List ℕ → List ℕ × Quotients × Reader
  | 0,prev,r,acc => (acc.reverse,prev,r)
  | n+1,prev,r,acc =>
    let (d,q,prev,r) := readStart prev r
    readScalarValues n prev r (d*q::acc)

def readPeriodColumns (rows tail : ℕ) : ℕ → ℕ → Quotients → Reader → List Column →
    List Column × Quotients × Reader
  | 0,_,prev,r,acc => (acc.reverse,prev,r)
  | n+1,j,prev,r,acc =>
    let (d,q,prev,r) := readStart prev r
    let height := slotHeight rows tail j
    let (gaps,r) := readGaps height height r 1 q
    let modulus := ((1:ℕ) <<< 96)-1
    let last := d*(gaps%modulus)
    let word := ((last <<< (96*height))-d*gaps)/modulus
    let x := q*d
    let places := Nat.log 10 x
    let col : Column := ⟨d,word,x / 10^places,places⟩
    readPeriodColumns rows tail n (j+1) prev r (col::acc)

def readRebasedEpoch (prev : Quotients) (r : Reader) : EpochData × Quotients × Reader :=
  let (start,r) := readVar 5 r
  let (p,r) := readVar 5 r
  let (len,r) := readVar 5 r
  let (xs,prev,r) := readScalarValues start prev r []
  if p=0 then (⟨xs,none⟩,prev,r)
  else
    let rows := (len-start)/p
    let tail := (len-start)%p
    let (cs,prev,r) := readPeriodColumns rows tail p 0 prev r []
    (⟨xs,some ⟨cs,rows,tail⟩⟩,prev,r)

def readRebased : ℕ → Quotients → Reader → List EpochData → List EpochData
  | 0,_,_,acc => acc.reverse
  | n+1,prev,r,acc =>
    let (e,prev,r) := readRebasedEpoch prev r
    readRebased n prev r (e::acc)

def parseRebased (count word : ℕ) (s : SmallState) : List EpochData :=
  readRebased count (s.fronts.map fun (d,x) => (d,x/d)) ⟨word,0,0⟩ []

end GreedyFrontier

namespace GreedyField

structure Table where
  bounds : ℕ
  offsets : ℕ
  symbols : ℕ

def field (width word index : ℕ) : ℕ :=
  (word >>> (width*index)) &&& ((1 <<< width)-1)

/-- Each block stores its grammar bits above fifteen padding bits. -/
def readSymbol (t : Table) (word pos : ℕ) : ℕ × ℕ :=
  let look := field 15 (word >>> pos) 0
  let jump (start size : ℕ) :=
    if look < field 16 t.bounds (start+size) then start else start+size
  let base := jump (jump (jump (jump 0 8) 4) 2) 1
  let width := base+1
  let index := field 9 t.offsets width + ((look - field 16 t.bounds base) >>> (15-width))
  (field 9 t.symbols index,pos-width)

def readNumber (v word pos : ℕ) : ℕ × ℕ :=
  if v < 16 then (v,pos)
  else
    let extra := v / 8 - 1
    let part := field extra (word >>> (pos+15-extra)) 0
    (((v%8+8) <<< extra)+part,pos-extra)

def readLiterals (t : Table) (word : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,pos,_,out => (out,pos)
  | fuel+1,pos,off,out =>
    let (b,next) := readSymbol t word pos
    readLiterals t word fuel next (off+8) (out+(b <<< off))

def takeBytes (n x : ℕ) : ℕ := x &&& ((1 <<< (8*n))-1)

def copyBytes (priorWord prefixSize localWord localSize dist len : ℕ) : ℕ :=
  let prior := dist-localSize
  let pattern := if prior=0 then localWord >>> (8*(localSize-dist))
    else (priorWord >>> (8*(prefixSize-prior))) ||| (localWord <<< (8*prior))
  if len ≤ dist then takeBytes len pattern
  else if len ≤ 2*dist then takeBytes len (pattern ||| (pattern <<< (8*dist)))
  else
    let repeats := (len+dist-1)/dist
    takeBytes len (pattern * (((1 <<< (8*dist*repeats))-1)/((1 <<< (8*dist))-1)))

structure Tables where
  tag : Table
  byte : Table
  distance : Table

def block (minimumCopy : ℕ) (ts : Tables) (priorWord prefixSize word : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,n,out => (n,out)
  | fuel+1,pos,n,out =>
    let (tag,p) := readSymbol ts.tag word pos
    let (size,p) := readNumber (tag/2) word p
    if tag%2=0 then
      let len := size+1
      let (bytes,next) := readLiterals ts.byte word len p 0 0
      block minimumCopy ts priorWord prefixSize word fuel next (n+len) (out ||| (bytes <<< (8*n)))
    else
      let len := size+minimumCopy
      let (sym,p) := readSymbol ts.distance word p
      let (dist,next) := readNumber sym word p
      let bytes := copyBytes priorWord prefixSize out n (dist+1) len
      block minimumCopy ts priorWord prefixSize word fuel next (n+len) (out ||| (bytes <<< (8*n)))

def appendGroupBlock (ts : Tables) (p : ℕ × ℕ) (data : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let (n,word) := block 3 ts p.2 p.1 data.2.2 data.1 data.2.1 0 0
  (p.1+n,p.2 ||| (word <<< (8*p.1)))

end GreedyField

namespace GreedyWitness
open GreedyField GreedyFrontier

def groupTables : Tables := ⟨⟨0x80007ff47fdc7fb07f607ee07cc0788070006800640058004000200000000000,0x3798cb04e230d44813058240c03008000000,0x3858ac15fa95228742a0ce868243a57aa74ea6d2e8f469e4a44e2528d4295499dcd650261188842379b4d2672f9007c3c1d0e0ca632e96cb2572a8d8c2532692c92451e8ec72371a0c8602e160a850512791c86411f8d4622612890441f0f0703419198bc5a2b1489c46211007436180b05428130905c2210078381a0c058281009038180a040100c0001⟩,⟨0x8000800080007ff87f90784072c06b0061005800440030001000000000000000,0x80401fcf13e140621d0a0280a01000000000,0x3f9f1eeec69b1982b13e9ecf4793b9d8eaff7f3f5f8fb7d3e5f0f67abd1e6f278bc1deee76badd4e973b99cae471b89c2e06fb79badc6db69b2d86bb59aad468b419ece66b3196ca64b218ec56230d84c05faf97abc5d2e570b75b2d568b3592c15eae56ab156aa54aa14ea652a9146a250a813e9e4e26d34994ba552893492451e8e46a2d14894421d0c854220d0481401f8e87374349769d4c259208c3c1c8e270379b8da6b351a4d06733194c66230980be5e2e970b65a2c960ae562a94ca249208f4763a36190a8522813c9c4d2612c9447231148843211007e3e1e0e46e361a8d0662f158a44a481c0c86230170b458271309044211007c3a1b0d0642e2a1408c3c1c0b05426110c0502410078381a0b050241808038180605020080001⟩,⟨0x80007ffc7ff87ff07fe07fc07f007d8073005600100000000000000000000000,0x369acd2673297cb244138100000000000000,0x6f371acd474361c8ce69331a0c4653218cc25e2e980be5c2d15c005b2c960ac5529948a250279389a0f07034180b0501808022a1309649239188a3f138983e1e0e87034170b05428130904420090401c0a030092890442190882401f0f4783b1d0e46e361a8d06632178b85a2c158a852251208c44211006c32181c0c46028⟩⟩
def keys : List ℕ := [1,2,3,4,5,6,7,8,9,12,15,35,20,24,210,40,18,63,10,60,21,30,28,42,56,84,45,315,90,120,280,72,126,140,168,36,840,360,504,252,2520,420,630,180,1260,14]

def snapshot (n values queue last : ℕ) : SmallState :=
  ⟨((keys.take n).zipIdx).map (fun (e,i) => (e,field 29 values i)),
    fun i => field 12 queue i,last⟩

def groupData (s : SmallState) (epochs : ℕ) (blocks : List (ℕ × ℕ × ℕ)) : List EpochData :=
  parseRebased epochs (blocks.foldl (appendGroupBlock groupTables) (0,0)).2 s
def s0 := snapshot 0 0x0 0x1001001001001001001001001 0
def s12 := snapshot 6 0x18000000a0000004000000180000008000000d 0x1001001001009001008001007 13
def s24 := snapshot 9 0x120000008000000380000054000000a0000014000000c0000004c000001d 0x1001001001001004004004001 48
def s36 := snapshot 13 0x5000000230000012c00000780000012000000800000038000008400000320000024000000c0000004c0000031 0x1001007001001006018001007 72
def s48 := snapshot 15 0x34800000c0000005000000348000012c000007800000510000008000000fc00000a8000005a0000024000000c00000074000003b 0x1008009001008028001001001 84
def s60 := snapshot 18 0x17a000006c000003c000003480000120000005000000348000012c000007800000510000034000001f800000e4000005a0000024000000c000000740000056 0x1001008008001001001008009 189
def s72 := snapshot 18 0x17a000006c000003c000003480000120000005000000348000012c000007800000b40000054000001f80000324000005a00000b20000063c00002c000000fd 0x1001001001001001003003003 399
def s84 := snapshot 19 0x668000017a000006c000003c000003480000120000005000000348000070800004b000000b40000054000001f800003cc00001a9000010a0000076800002cc0000151 0x100100100100100400400103c 425
def s96 := snapshot 22 0x4ec000020d000018600000668000017a000006c000003c000003480000120000026c00000e380000ac800004e000000b40000054000001f8000048c000025300001240000080400002cc000018a 0x100100100100500500600100f 595
def s108 := snapshot 22 0x5dc000020d00001a400000668000017a000006c000003c0000034800001200000280000014c80000b7c00005b800000b40000130000007c40000594000025d000013c0000081c00002cc00001b7 0x100100100600100100c01c007 632
def s120 := snapshot 25 0x3b8000018f00000e700000654000020d00001a400000668000017a000006c000003c000013b0000012000002bc000014c80000b7c000063000000b40000178000008dc00005f4000026200001640000081c00002cc00001f3 0x9009001001001001001004054 924
def s132 := snapshot 30 0x780000038400001d880000d5c00007e000003b800001b900000e7000006cc000020d00001a400000668000017a000006c000003c000013b0000012000002bc000014c80000b7c000063000000b4000019000000984000066000002c600001660000081c00002cc0000219 0x1008001001001078001023009 882
def s144 := snapshot 31 0x11800000960000038400001d880000f7800007e000003b800001b900000e7000006cc000020d00001a400000668000056a000006c00001cc000016f800006c000002bc00001ea00000b7c0000630000022500001a800000a480000678000032f00001660000081c00002cc000024b 0x900100800800100100102802d 980
def s156 := snapshot 32 0x240000011800000960000038400001d88000119400007e000003b800001e300000e7000006cc000020d00001a400000668000056a00003cc0000244000016f800008a000002bc00001ea00000b7c000063000002d900001d000000a480000768000033e00001660000081c00002cc0000289 0x100100101201200600100907e 649
def s168 := snapshot 33 0x46e0000240000011800000960000038400001d88000119400007e000004d0000024c00000e7000006cc000020d00001a400000668000085e00004260000244000016f800008a000002bc00001ea00000b7c0000630000037b000022000000e540000948000033e00001660000081c00002cc00002db 0x1001001007007001001001009 1071
def s180 := snapshot 33 0x46e0000240000011800000960000038400001d88000119400007e000004d0000024c00000e7000006cc000020d00001a4000006680000c4e00004260000244000016f800008a000002bc00001ea00000b7c000063000006ed0000320000013240001f38000033e000016600002eec0001b5800009c5 0x1001001001001001003001006 3003
def s192 := snapshot 33 0x46e0000240000011800000960000038400001d88000119400007e000004d0000024c00000e7000006cc000020d00001a400003db80000c4e00004260000244000016f800008a000002bc00001ea00004e480002a1800006ed00003200000132400022a40000cc10000a30000044940001c4c0000c7f 0x100100100100100500300103c 3199
def s204 := snapshot 33 0x46e0000240000011800000960000038400001d88000119400007e000004d0000024c00000e7000035ac000020d0000a8c00003db80000c4e00004260000244000016f800008a0000191400001ea00006b1c000318000006ed00003200000132400031bc00016990000b9e00004e3c0001c4c0000f9e 0x1001001006001006001006001 6366
def s216 := snapshot 34 0x3c28000046e0000240000011800000960000038400001d880001194000372000004d00000ca2000077000003804000020d0000a8c00003db80000c4e00004260000244000016f800008a0000191400001ea00006b1c0003cf000006ed000032000004ef800037bc00016b20000ca600004e3c0001c4c000114b 0x100100700100100500500103c 7134
def s228 := snapshot 35 0x80a00003c28000046e0000240000011800000960000038400001d8800011940003f0000004d00000f81000080300003b4c000020d0000f5a00003db80000c4e00004260000244000079680003ff00001aa40000c2b00006b1c0003f7800006ed0000d6c000053e400039fc00017cf0000d4e00004e3c0001c4c000124f 0x100100100100101402a00402a 4687
def s240 := snapshot 36 0x1062000085e00004718000046e0000240000011800000960000038400001d8800011940004398000229000010a700008ab00003c3c000020d00010c200003db80000c4e00004260000e9c0000868800041700001cc00000ca580006b1c000415800006ed0000e7800005ae40003b7c00018970000e6600004e3c0001c4c000139d 0x10010010010050050050050d2 5817
def s252 := snapshot 36 0x1062000093000004718000046e0000240000011800004bf0000038400001d880006cfc00043980002338000117900008ab0000459c000020d00010c200003db80000c4e0001fda0000f2800009a3800045300001cc00000dbd80006b1c000415800014130000ec000005f440003e640001b530000e6600004e3c0001c4c0001467 0x1009001006038001001001005 6995
def s264 := snapshot 37 0x2aa80001062000098400004718000046e00002400000af000004bf000003840000e268000729c00043980002450000118e00008ab00004614000020d00010c200003db800030ba0001fda000116c0000b7c000046800001cc0000110580006b1c0004158000157b0000f400000659c00040bc0001d010000e6600004e3c0001c4c0001561 0x100100800100502a001007028 5473
def s276 := snapshot 37 0x2aa8000106200009ae0000471800025e600012000000dac00004bf0000038400016c38000837c00043980002450000129f00008ab00004998000020d00010c200003db800036a20001fda00011f80000cb7000046b00001cc0000139e80006b1c000415800018810000fe000006bd800042840001f3b0000e6600004e3c0001c4c000167f 0x1008008001001001005023005 8128
def s288 := snapshot 38 0x5fa00002aa8000106200009ae0000471800025e600014f40000dac00005820000038400016c38000918c00043980002450000137100008ab00004c2c000020d00010c200003db80003c8a000270600015a40000cb700004cb00001cc000013c180006b1c00041580001c3b000126400006c9c000483c00020d50000e6600004e3c0001c4c000184a 0x100100102a007001012012012 6218
def s300 := snapshot 38 0x5fa00002aa8000106200009ae000047180002a5400018540000dac00005820000038400016c38000918c00043980002b88000144300008ab00004c2c000020d00010c200003db80004d46000297c00015a40000cb700004f800001cc000013c180006b1c0004158000206100013540000866c0005ce800020d50000e6600004e3c0001c4c0001bd9 0x100800103f00100900700103f 8603
def s312 := snapshot 39 0x133200005fa00002aa8000106200009ae000047180002a5400018540000dac00005820000038400016c38000918c000439800032c0000144300008ab00004c2c000020d00010c200003db80007134000297c00015a40000cb700004f800001cc000013c180006b1c000415800043770001eb40000bd700005ce800020d50000e6600004e3c000ea5c0004e21 0x1001001001001001001002002 29998
def s324 := snapshot 39 0x133200005fa00002aa8000106200009ae000047180002a5400018540000dac00005820000038400016c38000918c000439800032c0000144300008ab00004c2c000020d00010c200025d780007134000297c00015a40000cb700004f800001cc000013c180006b1c000415800043770001eb40000bd7000157a4000754900063a20002a3fc00118c40007537 0x100100100100100100300f00f 30025
def s336 := snapshot 39 0x133200005fa00002aa8000106200009ae000047180002a5400018540000dac00005820000038400016c38000918c000439800032c0000144300008ab0001d2a4000020d000677a00025d780007134000297c00015a40000cb700004f80000f8c000013c18003a278001e7e000043770001eb40000bd700019b9c000c431000759800030d1400118c4000935b 0x1001001006001005001005003 63680
def s348 := snapshot 39 0x133200005fa00002aa8000106200009ae000047180002a5400018540000dac00005820000038400016c38000918c002716800032c00008f4f0004210000215ac000020d000677a00025d780007134000297c00015a40000cb700004f80000f8c000013c180042ae000245e800043770001eb40002c4880023034000d9c60007cfc00030d7400118c4000a687 0x1001007001007001004001018 74484
def s360 := snapshot 39 0x133200005fa00002aa80009fd20005f52000047180002a540009fe40000dac00005820000038400016c38000918c003157800032c00008f4f000445c000215ac000020d000677a00025d780007134000297c00015a40000cb700029af0000f8c000013c180042ae0002712000043770001eb40002ec040023634000d9c600088be00030d7400118c4000b921 0x100100100100100401c038008 47393
def s372 := snapshot 40 0xd2a800062ee00005fa00002aa8000a4be0005f52000047180002a540009fe40005cf800005820000038400085818000918c003157800172900008f4f00057a3000215ac000020d000677a00025d780007134000297c0008ea80000cb700029af0000f8c000013c180042ae00027120000c36f0008e9c00030db40023634000da2f0008e9a00030d7400118c4000c35e 0x100100100100500500500501e 50014
def s384 := snapshot 40 0xd2a800062ee00005fa00002aa8000a4be0005f52000047180002a540009fe40005cf800034440000038400085818000918c00315780017290000980100057a300030b4c000020d000677a00025d780007134000297c0009bf00004ef480029af0000f8c000089e180042ae00027120000e3c70008eb40003592c0025b24001116b0008e9a00030d7400118c4000ce8a 0x100100100101e00901e009005 58311
def s396 := snapshot 40 0xd2a80006a5000005fa0001d1f0000a4be0005f52000047180002a540009fe40006572000344400000384000aba68000918c003157800175300009f3900057a300031f74000020d000677a00025d78001ecae000297c0009e20000741300029af0000f8c0000abec80042ae00027120000e4e7000937c0003ee9400271d4001261f0008e9a00030d7400118c4000d59e 0x10010010010d20010070050a8 54686
def s408 := snapshot 40 0xd2a80006a5000005fa0001df10000a4be0006396000047180015516000a7a000081e2000346200000384000f88e0004e00c003157800180c8000aab500057a300032dfc000020d000677a00025d7800225c600140b2000b02c0007ad780029e20000f8c0000c3d980042ae00027120000efcd000974c000417280027dec00138b70008e9a00030d7400118c4000e04f 0x100100800802800100800102d 57423
def s420 := snapshot 41 0x21390000d2a80006a5000044bb0001df10000a4be00063c0000047180015516000c39c000845800034cb000198de000f88e000501cc00315780019830000aadf00057a300034224000020d000677a00025d780022ab20014ec2000d9e40007b4080037020000f8c0000c48880042ae0002712000101bb000ac34000424d4002bf680014af50008e9a00030d7400118c4000f6bb 0x9001001009012006001001012 90036
def s432 := snapshot 41 0x21390000d2a8000817200044bb0001df10000a4be00063c00000471800204cc000c39c000845800034cb000198de000f88e000501cc00315780019bb0000ce2500057a300034224000020d000677a00025d780022ab2001887c000d9e40007b4080037020000f8c0000c48880042ae000271200012bd9000aff40004e538003945c0014af50008e9a00030d7400118c400111b3 0x100100700700100700703f03f 70067
def s443 := snapshot 41 0x21390000d2a8000b42400044bb0001df10000a4be00063c00000471800204cc0011820000845800034cb000198de000f88e000501cc00315780023ff8000ce2500057a300034224000020d000677a00025d78004aa8a001887c000d9e40007b4080037020000f8c0000c48880042ae00027120002a41700131d800074c3c003945c0014af50008e9a00030d7400118c4001869e 0x9009009001001001001001001 99998
def s444 := snapshot 41 0x21390000d2a8000b42400044bb0001df10000a4be00063c00000471800204cc0011820000845800034cb000198de000f88e000501cc00315780023ff8000ce2500057a300034224000020d000677a00025d78004aa8a001887c000d9e40007b4080037020000f8c0000c48880042ae00027120002a43200131d800074c3c003945c0014af50008e9a00030d7400118c40030d3f 0x1001001001001001001001001 199999
def s456 := snapshot 41 0x21390000d2a8000b42400044bb0001df10000a4be00063c00000471800204cc0011820000845800034cb000198de000f88e000501cc00315780023ff8000ce2500057a300034224000020d000677a0017a638004aa8a001887c000d9e40007b4080037020000f8c0000c48880042ae00027120002a43200131d800074c3c00d6d4c00493db003e414001a65a400af78c00493c9 0x1001001001001001003003005 387470
def s468 := snapshot 41 0x21390000d2a8000b42400044bb0001df10000a4be00063c00000471800204cc0011820000845800034cb000198de000f88e000501cc00315780023ff8000ce2500057a300124f44000020d0040a4c0017a818004aa8a001887c000d9e40007b40800370200098828000c4888024a02c012df38002a43200131d800074c3c00f73a4007591d00483f8001e45fc00af78c005b7aa 0x100100100100100100f00f01e 374698
def s480 := snapshot 41 0x21390000d2a8000b42400044bb0001df10000a4be00063c00000471800204cc0011820000845800034cb000198de000f88e000501cc01869780023ff8005982f0029326001511e8000020d0040a4c0017a818004aa8a001887c000d9e40007b40800370200099778000c488802a2358016b828002a43200131d8001ba714015df140085c5a004dfae001ea20c00af78c0068185 0x100100100100100401c004054 453061
def s492 := snapshot 42 0x215d180021390000d2a8000b42400044bb0001df10000a4be00063c00000471800204cc0011820000845800034cb000198de000f88e000501cc01c7f880023ff80067a43002ab98001511e8000020d0040a4c0017a818004aa8a00b7756000d9e40030d2480174a5000a6ea0000c488802a2358017f700007d169005572c001ecba40172eb40086047005572a001ea20c00af78c00700eb 0x900100100102a001001001004 933828
def s504 := snapshot 42 0x215d180021390000d2a8000b42400044bb0001df10000a4be00063c000186be000204cc00118200030e0800034cb000198de000f88e000501cc01c803000b72600067a6d003262d001511e8000020d0040a4c0017a818004aa8a00b7756000d9e40030d2480183b7000b4dac0057348802a23580183b40007d18d0059be400218dfc0178bb400927d90058756001ea20c00af78c0075769 0x1001001007001004023005038 481129
def s516 := snapshot 42 0x215d180021390000d2a8000b42400044bb0001df10000a4be003998a001af24800204cc00118200030e0800034cb000198de000f88e000501cc01ca83800d80e800690e70035ffb0017c334000020d006343e0017a818012787200b775600630ec0034906801898a000c6160005a3d1802a235801855f8007d643005cee80024f18c017c28c0094eb2005c536001ea20c00af78c007a15f 0x1001038001001001005005078 778566
def s528 := snapshot 43 0x36cb580215d180021390000d2a8003a14000044bb0010d790000a4be003c486001af24800204cc0062d9c00374920019a73000198de005b3f3802a678c01ca83800ddec0006cf3f0035ffb00186a8c000020d006343e0017a818012dcda00c351c006ddd000390cd801b76e000c6160005c50a802a235801855f8007da7b005d1300025517801850f400a1a1d005c536001ea20c00af78c007e429 0x1001001009005005005018018 517161
def s540 := snapshot 43 0x36cb580215d180021390000d2a8003a14000044bb0010f518000a4be003c6a8001af24800dbea60062d9c0039bf20021435000c388e005b3f3802a6d2c01ca83800ddf68008b76a0035ffb001b8c58000020d006343e0017a8180139ad600c357600761600058011001b78c000c6160005ce10802a235801855f8009279f005d26c002a453c018591c00c40d6005c536001ea20c00af78c0089ab6 0x1008001008001028001028009 803030
def s552 := snapshot 43 0x36cb580215d180161250000d2a80045e4000225d80010f518000a4be003c6a8001af24800dbea6007b4d4003bd080021516000ddd06006e02f8032b19401ca83800dfa50008b9f50035ffb001bbe08000020d006343e0017a818015345600c3822007a0f800583c2001b984000c6160006df6f002a235801855f80094f470062294002a6b68018750c00c7baf005c536001ea20c00af78c008c5ea 0x1048001001001006008005028 804136
def s564 := snapshot 43 0x36cb580215d180161250000d2a80045e400024bfd0010f518000a4be003c6a8001af24801516500094bcc003bd080021516000ddd06006e02f8032b19401ca83800dfa500095b260035ffb001bbe08000020d006343e0017a818016734600f8ac60092fb800583c2002532f000c6160006df6f002a235801855f800b97db007249c002a9e4402384c400d4102005c536001ea20c00af78c00aae69 0x1001007007007001001007007 700009
def s576 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d006343e0017a81802ff71800f8ac60092fb800583c2002532f000c6160006df6f002a235801855f800e8fdd007d68c003d08c402384c400d4102005c536001ea20c01740ac00bb592 0x9001009007009001001007007 954333
def s580 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d006343e0017a81802ff71800f8ac60092fb800583c2002532f000c6160006df6f002a235801855f801a72be00bed90004697ec02384c400d4102005c536001ea20c01740ac00f423e 0x1009001001009001009009001 1733310
def s581 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d006343e0017a81802ff71800f8ac60092fb800583c2002532f000c6160006df6f002a235801855f801a72e200bed90004697ec02384c400d4102005c536001ea20c01740ac01e847f 0x1001001001001001001001001 1999999
def s582 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d006343e0017a81802ff71800f8ac60092fb800583c2002532f000c6160006df6f002a235801855f801a72e200bed90004697ec02384c400d4102005c536001ea20c01740ac01e8481 0x1001001001001001001002002 2000001
def s583 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d006343e0017a81802ff71800f8ac60092fb800583c2002532f000c6160006df6f002a235801855f801a72e200bed90004697ec02384c400d4102005c536001ea20c05b8d7c01e8481 0x1001001001001001001002002 2999998
def s588 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d006343e0017a81802ff71800f8ac60092fb800583c2002532f000c6160006df6f002a235801855f801a72e200bed90004697ec07a120400d4102005c53600b71b2406acfc402625a3 0x1001001001001001003003004 3500002
def s589 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d006343e0017a81802ff71800f8ac60092fb800583c2002532f000c6160006df6f002a235801855f801a72e200bed90004697ec07a120400d410201ab3f400f423fc06acfc402625a3 0x1001001001001001003003003 3999999
def s600 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb001bbe08000020d02865ea00ec844802ff71800f8ac60092fb800583c2002532f000c6160006df6f01312d280b5941001a72e200bed90004697ec08646cc03d091902865da011f1eac06dac14033b063 0x100100100100100400100c014 4000025
def s612 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b19401ca8380144c680095b260035ffb00d32b4c000020d031987200ec844802ff71800f8ac60092fb800583c2002532f00616034006df6f01a656200be7ec801a72e200bed90004697ec0befab8053597b02dcb08013446cc06dac1403d08fe 0x1001001006001006001006001 6258012
def s624 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be003c6a8001af24801516500098184003bd080021516000ddd06006e02f8032b1940fbeda00144c68037f2e701bf88900deff6c000020d031987200ec844802ff71800f8ac60092fb800583c200e906d00616034006df6f01a656200ee194001a72e200bed9001312d240deff24053598503270e0013446cc06dac1404354b2 0x100100100100700400400708c 4412594
def s636 := snapshot 43 0x36cb580215d180161250000d2a8009180c0024bfd0010f518000a4be021fc3c00dfc8700151650009818401bf99a0021516000ddd06006e02f8032b19410fe28806fe390041934901bf8f200e264f4000020d03b865c00ec844802ff71800f8ac60092fb801e854580f0d080069c18402ac49301a656200f6414001a72e2035680c01370db40e2b4ec05588b3034e0ee013446cc06dac14046c75a 0x1001007001007001004007028 7428726
def s648 := snapshot 43 0x36cb58112c4280161250000d2a8009180c0024bfd0010f518000a4be0222a8000fe58080151650009818401f219c0021516000ddd06006e02f81a66214112a7f007c101804209bd01f043000e3628c000020d03b865c00ec844802ff71800f8ac6035a6ec01e854580f87ab006dc964031023381a656200f8a7e001a72e2036e4e801421b580e43ad40574892036e01a013446cc06dac140492e93 0x100100100100500108c001054 5277398
def s660 := snapshot 43 0x36cb58112c428016125004567f8022b37e0024bfd0010f51803e6cfa0222a800112e2c80151650040bfc001f219c0021516000ddd06035699581ab416c115980008953880446091022d8a700e3628c000020d040b90600ec84480a449ea00f8ac6035a6ec01e854580f9b82006feec40348b0181a656200f9748804d23a7039e260015146980e4b21405c4b0303982ee013446cc06dac1404c4b3f 0x1001007001008001048004001 7538140
def s672 := snapshot 43 0x36cb58112c428016125004567f8023462a0024bfd0010f51803e6cfa02617b60112e2c8091176c04415a001f219c01331ac008834ac035699581bf419411598000909a30046c80c022d8a7011188ec000020d040b90600ec84480a449ea07847e2035a6ec022308781112e2006feec40348b5901a656200f9748804d23a703a14bc015ec1ec0ee137c06acfbb03982f6013446cc06dac140501673 0x1001009007001001001005005 10063200
def s684 := snapshot 43 0x36cb58112c428016125004567f8023462a0024bfd0010f51803e6cfa02617b60112e2c80b426f40444ba001f219c01331ac008834ac035699581bf419411598000909a3005a1350022d8a7011188ec000020d040b90600ec84480c2326207847e2044aaac033001801112e2006feec403d091b81a656200f97488055bde903bfd38019fdc7c0ee14cc07b8c3e03982f6013446cc06dac14055bdd9 0x100100100600101e00100513b 6813471
def s696 := snapshot 43 0x36cb58112c428016125004567f8023462a0182a9f0010f51803e6cfa02617b60112e2c80b426f40459bdc02a6bd801331ac0088c52a03dc699821817741159800096df6005bdfac022d8a701118a18000020d040b90600ec84480c23262078480605ff7a803300180115c8c006feec4042ce7d81a656200f9748805be23d04571c801a3756c0f424bc085940e03982f6013446cc06dac1405be146 0x1001001012006006009012012 6021446
def s708 := snapshot 43 0x36cb58112c428016125004567f8023462a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8054150c02a6bd801331ac0088c52a03dc6998218177411598000989668063de84022d8a701118a18000020d040b90600ec84480fe6ca6098966405ff7a803300180150537006feec4042ce7d81a656200f9748807aa8f7049e29001ebac8815f795c085940e03982f6013446cc06dac1406aedba 0x9009009009009009001001038 9684256
def s719 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936c5078c47c02d6e31415f795c085940e03982f6013446cc06dac14098967e 0x9009001009001001009009001 9999998
def s720 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e31415f795c085940e03982f6013446cc06dac141312cff 0x1001001001001001001001001 19999999
def s721 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e31415f795c085940e03982f6013446cc06dac141312d01 0x1001001001001001001002002 20000001
def s722 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e31415f795c085940e03982f6013446cc39386fc1312d01 0x1001001001001001001002002 29999998
def s724 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e31415f795c085940e03982f604c4b41c39387041312d03 0x1001001001001001001002006 20000007
def s725 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e3144c4b3f8085940e03982f607270df442c1d8017d7841 0x1001001001001001001006003 25000001
def s727 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e3144c4b404085940e03982f607270e2442c1d8417d7843 0x1001001001001001003003004 35000002
def s728 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e3144c4b404085940e10b0764098967fc42c1d8417d7843 0x1001001001001001003003003 39999999
def s729 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e3144c4b404085940e1312cfc0a21fe9042c1d8418a2f79 0x1001001001001001004004004 25833337
def s731 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b90600ec84481e421bc098966405ff7a803300180150537006feec4042ce7d81a656200f9748810936f2078c47c02d6e3144c4b404085940e17d78440a21fe9042c1d841ad274f 0x1001001001001005005002005 28125007
def s737 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d040b906093d1e281e421bc098966405ff7a803300180150537006feec4042ce7d8bebc22864fe81010936f2078c47c02d6e31453ec5cc1eef51f193fa000a909f2c448b9ac1e5a8a1 0x100100100100100500300103c 31828129
def s740 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d193fa16093d1e281e421bc098966405ff7a803300180150537033b0738042ce7d8c845a247270de810936f2078c47c02d6e31453ec5cc2756d25198becc0b43e964448b9ac210d015 0x100100100100500500100100c 53575064
def s743 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a701118a18000020d193fa16093d1e281e421bc098966405ff7a80330018015053703ac891c042ce7d8db6e17875577b010936f2078c47c02d6e3145f5e15c2d5379b1bff9100bb6dc7c448b9ac232391e 0x100100100100100100600301e 36845854
def s749 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a7075560ac000020d1df21d0093d1e281e421bc098966405ff7a80330018015053703bf266c042ce7d8eaac0a477dcae010936f2078c47c02d6e31464be07c2faf0761cc33280bf743d4448b9ac244b0da 0x100100100100100c006003005 49999990
def s751 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177411598000ad24e0063de84022d8a7083ac96c000020d1df21d0093d1e281e421bc098966405ff7a80330018015053703bf266c042ce7d9075926077dcaf810936f2078c47c02d6e314796cc8c343ffc31cc33280bf743ec448b9ac26259fe 0x1001001006001006001006001 63661638
def s761 := snapshot 43 0x36cb58112c428016125004567f80485f6a0182a9f0010f51803e6cfa02617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc6998218177498968080ad24e026259ed10b0767083ac96c000020d1df21d0093d1e281e421bc098966405ff7a80330018015053703bf266c042ce7d9075926088d8d2810936f21de2d6c09f1f07c88d8d1c343ffc31de2d6a0bf743ec448b9ac284f377 0x100100100100100405400402a 42267511
def s767 := snapshot 43 0x36cb58aba95f0016125004567f80485f6a0182a9f0010f518256401602617b60112e2c80eef6f8062ded002a6bd801331ac0088c52a03dc69982181774bebc1e00ad24e02aea56710b0767083ac96c000020d1df21d0093d1e281e421bc460351e05ff7a80330018015053703bf266c042ce7d907592608c06a002fdd1131f7e3700b7f1b448fd72e4343ffc321151d00bf743ec448b9ac2b56446 0x1001001007001004007004054 45442118
def s779 := snapshot 43 0x36cb58aba95f0016125004567f80485f6a0182a9f0010f518256401602617b609ab40100eef6f8062ded002a6bd801331ac0088c52a03dc69982181774c249e2855d4a182aea567157529b083ac96c000020d1df21d0093d1e281e421bc460351e05ff7a8033001809718ad044620181ffe6159075926091a59202fdd11323233cc0c6c77f8910c35c356730b23233d00bf743ec448b9ac2e7b5af 0x1001001007001004023001038 48739759
def s791 := snapshot 45 0x612501025640ee0036cb58aba95f0016125030928860485f6a0182a9f0010f5182625a0e02617b60aff4ee80eef6f82625a2002a6bd801331ac0088c52a03dc6999117b57cc249e2855d4a882aea59116091e40910c38c000020d1df21d0093d1e2864769ca460351e05ff7a8033001809718ad046aff00205a0cd9075926091a59682fdd16d2357f5c0c9de424919ed1435673922357f720bf743ec448b9ac2ee4787 0x100100100700500700100413b 50188653
def s802 := snapshot 45 0x67de6e026fdd920036cb58aba95f001612503169a640485f6a0182a9f0010f518266d58e02617b60b6948480eef6f8266d5c402a6bd80aba9410088c52a24b820a9312d0dcc249e2855d4a882f9448316d29480a2927b4000020d1df21d0093d1e28676532a4a380f2285929017ca31389718bf047de3cc24137e1907592609263b98311cdb7248a6880d7f0a24923f82c3d7042623ef1f20bf743ec448b9ac315c74f 0x1001008001028001005001078 51758927
def s810 := snapshot 45 0x67de6e026fdd920036cb58aba95f001612503169a640485f6a0182a9f0010f518266d58e02617b60b6948480eef6f8266d5c402a6bd80c676fe0088c52a24b820a9312d0dcc249e2855d4a882faf06316d29480c4d919c000020d1df21d0093d1e28676532a4a380f22aea56818af30089718bf047de3cc24137e1907592609263b983837465248a6880e509e14923f82c450904d23ef1f20bf743ec448b9ac3327f7b 0x10090010010050010d200102a 53641083
def s815 := snapshot 45 0x67de6e026fdd920036cb58aba95f001612503169a640485f6a0182a9f0010f518266d58e02617b60b69484870373b226ae95817d78040c676fe0088c52a27ad05093540c14c249e285bccd18383c39116d29480c5c10b4000020d1df21d0093d1e28676532a4a794aa2c1ac3021036fa89718bf047de3cc26fb1d4907592609263b9838da5b125385d80fdd50fc923f9044cfcaf723ef1f20bf743ec448b9ac3608685 0x1001009009005005001007118 56657541
def s820 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a640485f6a0d3b8be0010f518266d58e02617b60b69484870373b227496081893ad60c956fd063a1bfe28f1c9593b8f64cc249e285c969d838899aa16d29480c7b9948000020d1df21d0093d1e2881e68e64b140ee2faf058213279d8989679047de3cc28d45ff907592609263b983a07d4526bb23c102e1e34948a2544e70da723ef1f20bf743ec448b9ac36fc442 0x1048001008008001001001028 82251175
def s825 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a640485f6a0d3b9180010f518266d58e02617b60b694848711345027496081893ad60c956fd063a1bfe28f1c9593b8f64cc249e285c96a103c2e75516d29480c7b9948000020d1df21d0093d1e2881e68e64b141123ab8490213279d8aba965047de3cc28d45ff907592609263b983a07d8d2a6f608102e1e3498968bc520f54423ef1f20bf743ec448b9ac39f2d29 0x1008001001048006001001048 80000094
def s829 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a640485f6a0d3b9180010f518266d58e02617b60b69484871134503473ba41893ad60c956fd063a1bfe28f1c9593b8f64cc249e285c96a103c2e75516d29480c7b9948000020d1df21d0093d1e2881e68e64b141123ab8490213279d8e48223047de3cc28d45ff907592609263b983c6a2f92a6f608102e1e34aba9524520f54423ef1f20bf743ec448b9ac3d821ef 0x9001001009006006001001012 90000018
def s832 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a640485f6a0d3b9180010f518266d58e02617b60b6948488b6b8fa3473ba41893ad60c956fd063a1bfe28f1c9593b8f64cc249e285c96a103ec553c16d29480c7b9948000020d1df21d0093d1e2881e68e65f8853a3ab8490213279d8e48223047de3cc28d45ff907592609263b98473233b2a6f608102e1e34bebc1f8520f54423ef1f20bf743ec448b9ac3f6fbcb 0x9001001009006006001009006 99999996
def s834 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a640485f6a0d3b9180010f518266d58e02617b60b6948488b6b9783473ba41893ad60c956fd063a1bfe28f1c9593b8f64cc249e285c96a103ec557b16d29480c7b9948000020d1df21d0093d1e2881e68e65f8853a3ab8490213279d8e48223047de3cc28d45ff907592609263b98473235f2a6f608102e1e34dd40648520f54423ef1f20bf743ec448b9ac42c1d86 0x1001007001001007001001007 70000006
def s835 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a640485f6a0d3b9180010f518266d58e02617b60b6948488b6b9783473ba41893ad60c956fd063a1bfe28f1c9593b8f64cc249e285c96a103ec557b16d29480c7b9948000020d1df21d0093d1e2881e68e65f8853a3ab8490213279d8e48223047de3cc28d45ff907592609263b98473235f2a6f6081312cff4dd40648520f54423ef1f20bf743ec448b9ac42c1d92 0x1001007007007007007007007 79999997
def s839 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a64233fc400d3b9180010f518266d58e02617b60b6948488b6b978394a94c1893ad60c956fd063a1bfe28f1c9593b8f64cc249e2866473303ec557b16d29480c7b9948000020d1df21d0093d1e28aba94ca5f8853a3ab8490213279d8e48223047de3cc28d45ff907592609263b9848e37c32be1acc139552f4dd40648520f54423ef1f20bf743ec448b9ac4354663 0x100100700703f00900100103f 76429251
def s842 := snapshot 45 0x67de6e026fdd920036cb58aba95f084ca2903169a64233fcbe0d3b9180010f518266d58e02617b60b6948488b6b978394a9701893ad60c956fd063a1bfe28f1c9593b8f64cc249e288efa4683ec557b16d29480c7b9948000020d1df21d0093d1e28c3417c65f8853a3ab8490213279d8e48223047de3cc28d45ff907592609263b984c4b3cb2c86b9815ab6684dd40648520f54423ef1f20bf743ec448b9ac460ec26 0x900100900700100103f007009 90888609
def s846 := snapshot 46 0xbe2392c67de6e026fdd920036cb58aba95f084ca2903169a644122ba60d3b9180010f518266d58e02617b60b6948488b6b978394aa001893ad60c956fd063a1bfe28f1c9593b8f64cc249e288efa4d83ec557b16d29480c7b9948000020d1df21d0093d1e2911a31be5f8853a3ab8490213279d8e48223047de3cc28d45ff907592609263b9852588412c86b9817c4731cdd40648520f54423ef1f20bf743ec921a054490d047 0x10010011f8001009007002001 273198744


def group0 := groupData s0 12 [
(9,175,0x320400e3e7e2330401820cd56d26ab696f6f4991b4c18000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part0 : PathN TraceStep 13 s0.trace s12.trace :=
  path_of_check group0 _ _ _ (by decide +kernel)

def group1 := groupData s12 12 [
(3,365,0xfee4c8dc60cc8de60cc8e23066460008487118306184c30601820c73098d4d1d9ea9a12340461998208f32361b00000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part1 : PathN TraceStep 27 s12.trace s24.trace :=
  path_of_check group1 _ _ _ (by decide +kernel)

def group2 := groupData s24 12 [
(1,317,0xff65323068010434248284400c109d410080834cc8d5e0cc8d0c3010bc6c26548020323698304100000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part2 : PathN TraceStep 21 s24.trace s36.trace :=
  path_of_check group2 _ _ _ (by decide +kernel)

def group3 := groupData s36 12 [
(1,286,0x1fe1010738100608568c2634c183323f00006081c6082b010bc01089c082a191a80608340000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part3 : PathN TraceStep 16 s36.trace s48.trace :=
  path_of_check group3 _ _ _ (by decide +kernel)

def group4 := groupData s48 12 [
(1,371,0x3fdbd84c06005042fb0c8df1030429682159820d630980c1b4d091e60030184c72380304031495c6e0e0006021b860000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part4 : PathN TraceStep 26 s48.trace s60.trace :=
  path_of_check group4 _ _ _ (by decide +kernel)

def group5 := groupData s60 12 [
(5,961,0xffbfa12446f6000d49431e1e6000d26c46f0f004460e21c70c88e200030c88011006019836005129042828052b4a67162b4c1394146841a4f7806463a301c344f54c1830677b3fec60866b0987ad300c1066c989b86e41806c33212b4021299832380434238020cba848d9c6730cedb8509bf61f0d6b19070000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part5 : PathN TraceStep 235 s60.trace s72.trace :=
  path_of_check group5 _ _ _ (by decide +kernel)

def group6 := groupData s72 12 [
(9,854,0x1e835d4b0d8180221a04346065f9beb81a204354ba8c40861a810d8415030820434343bf5feed4952c0a502006646bad360211eb222894d8ac0c011020401a0ae4bf611a2a191cf861a8fc2866848006c343536b586c62a3600c5ec7cd38c10583c9f0608204363835b3298000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part6 : PathN TraceStep 102 s72.trace s84.trace :=
  path_of_check group6 _ _ _ (by decide +kernel)

def group7 := groupData s84 12 [
(5,785,0xf55e4fdb4811021b00369a8713b6c3175ff0330611e4fbd1ed830c350038001092d61ab186141069a92d58700101aa8213ba429186d34301429ce14204606309951839c292ab18618d3536936735600a14d86e4a2eda0c50ac9f043c4c139806c69a0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part7 : PathN TraceStep 75 s84.trace s96.trace :=
  path_of_check group7 _ _ _ (by decide +kernel)

def group8 := groupData s96 12 [
(1,577,0xff80b099380c69b098a739800806191de6b0cc8da686646ebe0cc8eea0461336c10035254308e65402b994bf69000231a60e01a86660446206002106445136313c0da60d18e6b9100000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part8 : PathN TraceStep 51 s96.trace s108.trace :=
  path_of_check group8 _ _ _ (by decide +kernel)

def group9 := groupData s108 12 [
(1,700,0x7fe1a0838d092e61400601114574c320115c1006037bac158f002232003031a6040d0dcc4018e307e00086d36936a606001ad440a4b71970c2800c10c16410463c9f705c30028471dc086d26be279a80600504352c021700000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part9 : PathN TraceStep 60 s108.trace s120.trace :=
  path_of_check group9 _ _ _ (by decide +kernel)

def group10 := groupData s120 12 [
(1,550,0x1ff78323e4410292860018181410cfb11145df9b158a6ac0c08e0d369b49bd146a1580c31c010730c8dacba6e27679ab00698306f0c26772f79a9820ac4247b01b804043018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part10 : PathN TraceStep 42 s120.trace s132.trace :=
  path_of_check group10 _ _ _ (by decide +kernel)

def group11 := groupData s132 12 [
(7,690,0x1fb90422d6991de600849dc80c5003c9f7ecb8d4c050e308d111457eba7e6f800060603ee403793f3d8a6a0053c607f7042f08ca3dc3d52f1a98306d0f0e0a1093bd34080006475dd79991de0a1c4e5781b5803c3cef18000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part11 : PathN TraceStep 58 s132.trace s144.trace :=
  path_of_check group11 _ _ _ (by decide +kernel)

def group12 := groupData s144 12 [
(5,739,0x38810cf1294b7cc556ff823c3cd4679a808000f342479df0a2fb149418308f0101089f11455b1a1a60da1a22300310935687983acde4facdac0c08d601118361329cfac036935a759b50180d3713a26840ca4e8c1e33525c07480c0018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part12 : PathN TraceStep 66 s144.trace s156.trace :=
  path_of_check group12 _ _ _ (by decide +kernel)

def group13 := groupData s156 12 [
(7,979,0x3fddd093c34511846aa1252ca40683713b0300002521ac0762179a1a6d00c1b58044818d56806d30780c001a6f0c834de041a1ed0f07821fdc3031c4e08d703680c001b43dd10473023838dc6702839ae15d9d00e0e401e6f63c3cccaad7eed84cd430031496238922488c088a271b8c07b1ec79ea30302021b868000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part13 : PathN TraceStep 97 s156.trace s168.trace :=
  path_of_check group13 _ _ _ (by decide +kernel)

def group14 := groupData s168 12 [
(66,3431,0x3e7e11614460c00c71b80306e66e0dc60c166770016662375edfa21c228aeb80601126e038c00659fefc2b831cf06d8a2337073838068389c1ec9ad448e8dc6259c2c1c71384400011c1c00065975f828e5068018e4bdf79c0e99a884d2bc4f13def89e735eccb257bb3d0074cb44d0940b51d89e378abe97b24b9428e88fd46599669e005509e69432984f3c1e23b9128b05e500ff010c1fb09e58a9ff31c07e83c3c00180de00892d4258e4883269e79a8072d746d13cd34d6224a6b13d43a610845124f2c90880b134289e239b4764cd350766984248a2642ba244b21d1ca193cf2cf4039a79a7b9aed62788ee8781419ae8cef1eb1a38c00116d62110155fff00300050666608d186618019414144a51a1350c00c60300cb11584c50586865610a240c2e650191a21808014cd400bab400a542914c173ea0bae526bcca952c652442634150d2c67168b8acb4a6796a7fb17fb56064609a864b205e703f189b715a57da64c7e8cd7d4fdb18a016b5a09fe5c10fac0c8c7dd700e1fb587edda6386b7d8821f958c261ffeb0c030419fa98c4f36adf626601b0cc87a50d01f472198323f48021a559c8833e418000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part14 : PathN TraceStep 2279 s168.trace s180.trace :=
  path_of_check group14 _ _ _ (by decide +kernel)

def group15 := groupData s180 12 [
(32,1767,0x3cf4246806c330e1ea027bb561f0d6faa321df06bbfe833df1b03004408681508eb60610c3e1b1e30686475a1a291e15c9bc984a9ff269e150218e3a0be1e523086daf8f11a3eabe756adf3bfee91b08730a4a9fac201f78203361317cab151b9cc2647ee4c18693fb887dc30425343469b50d09ed0909a042307440848d332108cd0c8e408f09498c2fec984c1e90046715e4f9fff430c1a04384e101947e902e59a11cd39a231864c91dbfab3630991b0d0ccc92409083e108e68c9ee40c21321bb13000b100eb0f5c20f27b8255b8841e4fc6a4b3e7b2f8f60134018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part15 : PathN TraceStep 971 s180.trace s192.trace :=
  path_of_check group15 _ _ _ (by decide +kernel)

def group16 := groupData s192 12 [
(131,4435,0x3fc12bfe30db70823114d86a8d21698b03321841af6b6324aa00c85b071b5af24b2c36a1a231184d9d4de5bfddd186d623110c9b430990d11ed4339b88a25f2618c0d804380080c2292ddee83037003098daff7e757df100c01a0d44034c35004806a30d4c1bd05f45f41430da6d346204340133afe0c176eab2ab564e6c94ecdaa8e6ce70e56a9cd0cb3581e7a1d34d9aa9a5053559a69a8370663cdf96a6348203c17f3afe34e6dacbc0a99735b123208a746f80d0fd6ccb950655087463a0de502060e2bf880efe75fcdc5517d591d182186cb5669b51d642fa8a40c16bf8d51dcc2cc0acdc9f0a1c030cf199730a4df49ba0a96cb5ec54632fab34a15b2f0e736814b4a15b1f19a9482c2ed737e14f840d0535231e815380c3017fd895cc1564307fd09e7c662f2a466cd03266e23ea0c84801ce9d5cc193b0d9dbd069a9a310d02180a159385bf67ee18b87e4c35ea8888c10a958c3330cb13cb3d89d8c3630d4e39228e263ee1af21d13cf350d37b5ef687794e840c0300327a269e70277a3951219cd0024f0add8f51ed436c4d8903dcf703a679e0ac88c907f3a2270f4d2e4eb84308a5e802ad2d094c279dbf17cdd732b6e5b4c702a9424f329b9739880da74ac4802a09781aa1e846b38ba390ac2f35a861b0318106d6cf1ae01614dddfa2e4f7c2ee4062b14e7301a8ac06ca249b9aee349932c10c3ad16d34506150f4193ec98c28d4aba5a66686497e43da37b65e8e7d88f0ad302edc0c6a03698ea686035e6f49924c018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part16 : PathN TraceStep 1023 s192.trace s204.trace :=
  path_of_check group16 _ _ _ (by decide +kernel)

def group17 := groupData s204 12 [
(39,2524,0x723df8618d00da11d7ff6b634c31915d06036e8340ad068c6343184cbac10ba109115a8801991bbcbb00737b5c1e1a1140218508d0d44691cf061b1f420fa3c930346b55151ad644c3a395407a2b5159131a7469456b4d1a64bfee48490c039018de4389cd481a31d00ad30010b9ee431fea4723541a008f835cf73e1089cf6c6f8dee922722830a86186c0c61b1818700c321485483dcf6ce93b5e712057c906dc0c3047440e88f587c6d7ba283c8c39a15fd5452448c3061428306c0c26a30acf9117321841b0beec7a03d60a679e14c274c1148d83a27843b36cf4c943b6508a3a2ff03e38a289ee1083b7a6e061058558e40b442c4f3ca87144d4cf9ed33433330ca216259e74106c9144e71c20c875b9228452451e343fd98b10a26a268ca376e536ae172d368531d5dd406191145dd0da3821a07180ac70698000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part17 : PathN TraceStep 481 s204.trace s216.trace :=
  path_of_check group17 _ _ _ (by decide +kernel)

def group18 := groupData s216 12 [
(23,2574,0x1ffd2b89db6d68350a6110dc2c959bde485481a0ee9a8410000555724022b8d58a02032bdaff005c353a6a0a82203183319454e37c02c0285c55652a62b376bcca8f06de562081860628700dbfee86e629aa0018848af10463930cb0ef3118d30b750069c181970c2b82070b8c0978c1dd3460170350310f08b0b0590681cc708008eba8df48c32f30286722469a32003000c71bc9fc80946ffb256000e01ae9dffbd2e08008140c0868c170ee0060059ca7aebffc21a00660446207b5e018660369c0e52960000c0c71dc3b8118f353061819bf2dfd7e88eb10343003018478acde68d0622698103ac034401c10c44f15856223501b4c2352b00ee00c73118e086f6ab1e774c06a3680960c70ad5ff741c754af0a01ab032b10369a06a060018f3b8573d50d243b801865f57f45ec0d780ae62234de6d35301eaf960443c1846e028000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part18 : PathN TraceStep 275 s216.trace s228.trace :=
  path_of_check group18 _ _ _ (by decide +kernel)

def group19 := groupData s228 12 [
(9,2902,0x1ff797cd9f80d1b80ea604060351ec46c118c786a85a680cb3600aa9c06610da903363cda195065216769a389cf80b814235af090d896c753c306060371f211111af3560600d3ad10f903462e706bc2218bfeec03400bea81a1f20d1030006d6bc40de610280e3b8687a801ab0342403c69169225660c00c07a877110dec0c08180de7a82e1a36fddb5c888f1a86300dffea7b88e0875806114c35e770c1bd8d30111c02bc38dc314b16a91c022b2f007523900831a61951b8c2a3c0d415071a206b8c1a8d401984585dd078601030c437983780c0c79b85c444730229b8c2d4cd4004e53eda30c0a86e3447b023c287047b83980ef95ff00200acee800c468309580c447b1c11a1431e778ee1a1b8c300c081951ea00a880037871a35e6e308a6e016228bba01cc036c0181500a87415197f9006bd8038235c11af65e018a8e30771301b89c19b600060629bc5655dff3e145f306d306e3c06aae62b2f3000cba6f635b74d40018e0e3718000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part19 : PathN TraceStep 314 s228.trace s240.trace :=
  path_of_check group19 _ _ _ (by decide +kernel)

def group20 := groupData s240 12 [
(31,2498,0x1f651145e0035350ac550611a6d32b1b1a7f6199a5d433510901c71baffef0e36a3911ae08ef000014e10548a0a71c159140356401666a35ed38df8458575ab58b418e95c6e174ef850a6a000c03d5036dbba6ac53060c1991ea31a7314ddcedd59a09b373298fb91749ffdac0074952e36a5677514c1b5a18e303b90f356385d3080c261961faa01ad50a77cc0001e04a5145e6aa80141faa06d3a00a1401e20e00852911457d27e8056b418158ba7cb172d17f03565e3003155f57bd15003501b9813b90f629d00bfb90181301d26a1597c030c02b159a9de45603060eb3ac5d450a61000c79d67dce859ffbc0e30958ba0b5bcb67f87060f5974341e5865e0ccaee41bd8d539d592df300f281e5819780ce9332f15ed0c9fd06562b65d350a60c1847a56295e47b8fc8c5cf3bc6af145233ac3d9e006298000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part20 : PathN TraceStep 278 s240.trace s252.trace :=
  path_of_check group20 _ _ _ (by decide +kernel)

def group21 := groupData s252 12 [
(13,2796,0x7fe16e272984080f50da6a1a4defcea500060371a92ee381785e0a60e4291ad6a00e178dcc08a1e75b00b0563c00018370bc01df62b006b54dc025e638c0072d8d9fc66ca0c33c0014c053530611438c25e373ef1b5e0e7a81d155cd322cd875ffdfaf075e0f094286aa301d20e9bc6f73003a6e15cbd0bc05c54530618a1e1e7785e30c06e6391c8a2f9bd1af6a34c1b83838c2631635f0f6561a974000066a002f9df65f02e66f21c5897cde77c5e35407447ff073077ce228bbd3baa01a8061911df0e1845859efbc6a600469bd8e0a7de980c0c03d50005e0a6a711ab018588f9e2e7bbd337228bc14c006d308e351de980aa00ac03bc6029b8d4c0be611e305fbbfee0035e6e007aa0158e6067801018303c0022450ac53014c3031c77838d45e00da60da8f65e302f80c7803bd330cbec077cdc140456037b1a97c3eefecdcc06e01b515559bd9e00005d000302f1c48a6a77cc394c1bcdc778c18000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part21 : PathN TraceStep 295 s252.trace s264.trace :=
  path_of_check group21 _ _ _ (by decide +kernel)

def group22 := groupData s264 12 [
(5,3415,0x3ffb52c265f638c22126062806f1be2df5d606446a1c7125e0a60447e00018028ef4c0353500c1de00065e3bc005353798629bd8f0e1783980dc1c3000cba1ec69b514c00911b8e26df1de99a80774c2800d46e1ea8a14446060015c778ee15cbc60d40369c46a1e6a7b83500de1cc70c06a1c60600d30a0fc002230142888a2d5ed55140018e3718178ec959efcde0dadba028628071373df7cc1e79de00c32f0001d45577e66a6133d14c2446a6e402f1de0180780000114d4446595bbcf33539c2628661de0d7060662289fbd3060f141e25d06062c490bc1aa73017144eac98331623829cae0c8923bc1b78da19701e2f8000078812b539544b127465d1c51e7a2d02e8473f0006a3bd3600d350180fbf330c08a3bd30029a9830779c0c0bccbc6114280c88d4c1c47df99b8da6a1c6d018d0003f5402b025f0a6f30d50e388c1de1b8303032eb00097403891429c499e60dac88dc3005306f0d6560050e6448e350f50cc72c7f0dbc69b4c25e0e600028d50f174d5911847006e6447e00389b74036a5d14f22b0300cf3b0561eaf18577ecc18379bc77a614d406060479bd8f27de1782808000f0f60000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part22 : PathN TraceStep 367 s264.trace s276.trace :=
  path_of_check group22 _ _ _ (by decide +kernel)

def group23 := groupData s276 12 [
(61,4542,0x1fef160ac29de356060011e6f17cd45f010180f37b1416bfaef04f18cd442288e3786656583cacb7b31eebc64dd7b322edd6017cdc0f580f2c32f3cf25e326f87a9c33d0e238c2e383ca327f58f3c902f78260efb1e1996065ab237b31de975446a718198f29e71e63cf1de322f9b9e78fdc801594640f58f0cbbe82b228a8e62fc4300301f7de77c2885fedc326a6602a9670ca6699e20f73d6272b18b7cd897c3141d34049ec039acbc4513d5b13bf4b55fe9a26fcb7efa564bf15f02f830c7b033c134562980ebf941c54287b2f9a8786b3049fde8892f853d50a035a2240805f006a9dd4be60d4c00a1144479e6a77c0301ac780b7f1d99aa3c00f17eb8303143c04c72c7cf3be1ec0143cc32235488c1e7a3cda03fdf2e9bc0306194d7aa1428cf388c006f307aa7294bdcc14446a018488c0a45f0a6f3ba7945941800579837869d229306d40c8903354eb89e6d5acda01860112447aa1aebcab4327e20c07cd1735aa018548192f21846800286014a992fb2656c69b4c1837806f30baa2b600d00e9603891a812937a193f380469bd80de606a80c88cc9c9d2664f20d601593f411e00acde6d63c03ac0388cc9f8dbaa61290d3b456a93a2ada018379bd949be695b03051572ea80959b5b48a8aac26f918301abdff7288e90d4a58004698488c1d2293713a26b43594a001810ad73fb83433388dad6a01669aacd2212474b23924a4e384405566d38199e0340c0db16ac83a6aa432c555045949152242c78cdaf46ab951a1ed42efa12461945550166c54059b350000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part23 : PathN TraceStep 538 s276.trace s288.trace :=
  path_of_check group23 _ _ _ (by decide +kernel)

def group24 := groupData s288 12 [
(192,5298,0x1f3710b1293a452031c3000a00369b580afe56a5260c2b562488c0a27faa301ccb456bc320011a1ac6a836a34c2001949c4568680a13028d66e0e273981440a59478cc32629b006a000d9f83a648d56b03a6d60638e8b5b2dc60c4d0f9b98d656c0e9b4da03dc007924c0f7fedcd5940afc31b01e1818a05cdc19b44c1f6e93369cad4981da0955680e240c6a95adf5660c0a2ab56e247a3c0ab0ad36108454ab0d9134bcdad64700755bc0f25f5a766b0cb55016eadc221b44240955ba4318d642269c2307507ef258c2a21fb98db834b034001fb5ee1ed306d0d5ed61432b6806a5f4a144d44c4ab44d2cb6678e69a99a4967b11d89e884d3507767084e1263b02289e577fcb2cd4cf08599a790aa40a3284f0a273219cd0689a513df991491bdcf6b9cd735ae27a1351ad28d4e7e8488d3a2109228e489cf735ec86588e08938c686bde5e41ca1a444a679ec166669e732c5bce49e89678520a2998bbd33b458842310ecc774395cb5c848a4d89ad6b2c4748487bf0880844f10132a36e412b2c9459e320c036235ac872838514cd2512533cf31a6b5ccb9112996143476610a684c80c12599e594ea6992a292a2b84b9cb3d13427156e084f4cd2b44d08da2d0e7f388f9b5af6907abb33011536310569e79a70b53549287a546869113d076f8c70c7b546fa2369b403bbfe4042b487195b5a83010ccc12beb0c066c6010be306880aeaa1633caf3b106676ebb656dde2038eab4073326d0f0f63cde1d7e4d46860115511c4856d671e16bf707b843208557ad4feb623d5b06f373d8d786ea0571cee3981ca0580ca2237c48d2c5b541ea5677082aad349525e26dd3ed6e0240c006c7987abc6a522fb4007c82e4450a036b37aea0700635d26c8088f528c6a20fb1b8308658e4677087c8c0baa806a8d460301e28000),
(22,372,0x1830a2e70be0eb0e6063cf52e89c301a752ec29744b41d332c030960c06dd3a8031c22a34c860033e008f66a183718000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part24 : PathN TraceStep 939 s288.trace s300.trace :=
  path_of_check group24 _ _ _ (by decide +kernel)

def group25 := groupData s300 12 [
(192,5593,0xe5a0a8dc18371c461c5be40f0e6037b35181dbe001ab87d8ff16620094c7ff009a822739ae124b303af1f19c268e671d11c032bc9c571cf2c60579588198b8d8ba8c73da05dc4b8f30c3d4369dbea9e35cc5d40f6b5cc966881dcbb71c2696232beae4618661e462ee10ccc0c6bb860645cb9a86f49465be854553b34744e638c31c0304eb5889033711c45b6a04867f113a303696179d37c4860ad6461b1d9fecf130abb7855556ecdaa2e6e0deac463108d5cc8e49258a1149245240257876abb56aab566d58c516be8c708472453451c91b842384af2e0ecf500c3aedd76add3856a9a5c708a12c71c233ed015e0082b5ab54d42a7d1ab12cdbaad5baa9b2e395f2c91c944d31234ac9e731cfca0625ac3a6dd55daa6cd423b9a308d18568891934b5af0981500715a2490074ee11b750336203c3ada1f2aeab166d0b48b3ab4c011456c2f9211bbbe85bab0ad5ab5669c20b856ebb7554223c54e3349aeff71fac382e376bcb666f46c8b7406e3000e2b4075d934b8c0435730c0575b82df8e58a48e391e4a9141f21d6304fad272c51064213cd0b12d8a2135134d3cf62726a4f66134d40384cecc4d39cde8cd2cf3d33cd44279e6b309e5b0e64228c31c3e1ce7488a21b556244500fdc243b637b8464164e7c7ca2783919f62795e95b66a098b621450d16cac0109404e73cb3d89a6354f2cb4cd0a613d362584d61c71519837d9a505b9b6c91385d68521d7b3105ca23982f5cfb9510a26b0f4ae596cd134b44c04b24d417110b011c42832bae59a9a6134f398513c0cbbcb4513b0230d80d140c8c380b071b1bad27c89144da3e23c798600ef32786a5a4e6b3668a290079d9a2cd89a82c298eb56db241659964940780e172884c699f4a794ab6cd0289282a941cf4d3629b13d896a9ecd344c760d6667b5289a9a17a28b113d144d29cea8a2da9039494c8cdca01a7c8fbb4553d14d53cb31312369a8000),
(192,3140,0x44231bb9d7b5f144f7be2793e7629c3e71acc5348cad590b9e9156646a4f6d1571389ce7c404f55024c087c56a8b5351359b14cd604954c300117531cf14443455235c941a7530a230f0281c52cf1d89e39a698015b9b14d0c3c89ea1980bb4cd62c071884f41db2e054171af1334f02b796498a0a59493c21350f658139565bad3994c35c892027f1147d84ea5ec9c4e22cce030e632f31c926acbc46fe1cba532888bb1a907c8a26a3f4c248cc798a38bae56c3c9aa99c3b9cc221a8aee893b43ade22542084fb000e9daf7a69a2aa2ccd431f113540f8561b9b984d06bda969ddeba2684272b4a5c8b729cea8a10e9b065a9daab34514d303d3666b33d8a270db13419666584c7da4a3434ece39ec473ca160364c7442ed7382695e74d14d34cfa96488e42b447134e20234db5bde4f526b8b314a35b1b0b540c2f52d312446594342d4a2eae632744f01a5d154e68228a5ad0d2c9b13d25651893b44dabe276264a0c61a809708ba90bf3bb229903064113d965a1c605a541daa814199a78042a40a4448cc3320000),
(192,3037,0x330a82e0ea92b6859f3a72a96c0da0fa0e0603fceabc1f6465896446eb3ec8891d9e088cd10d0c9857e83710a9f3f145d3556c8dd66109045d46578920dc444cf053d24c5244918a6a37ce2f5111dcae2481f6d0579a2c0a66b642caa49c9d2caaa5942833f05505336a201995c4711f6e2255273e388edd41429f602445a0a60a2e0e51ec290e3a0a94db811729398eb8923d852a2d193c008cb19388d4e951ea5ab714a41350a7400e8f3629a286c39719ce8a4012805d50652ce4fa54341d12f3956a666a1728829837618228f8cefd0026b13cd62c4d34d3d1358a252df2cf6279e6a26a289a79e7782a83ed13ca751cf62d0498c5e29e82bc9626a250675c4d4bc9a95961e703086b5332b2b9cecb017cea33cc8998cee89680b4cb314c6167469aac33bccf44291852d19227a03269a213582c957903bb32d17d0019e69c3ca4149846628868446279b42bb25989bd5c92c856bdb4954cf237304428ba797d133786e4dd0ac6658ed2d9a355200a4414f5a42968baa0d332c8000),
(170,3316,0x68582954cca26959400725929a94f80ce3622efae9c345cd197fa95635534dd8a8c01db61969cb112ea98b079951807a984aa34680b9661cca75b1340ccf4d5419b714d10fd3b81f2dc182ff64656b08bcbb4b698fa5195d0bccf0ee92b6a101f680b7283edad4ac348d185e4300459c14144af2d0d46416616e50becb11584c30b2c3432b0ccc602e64c033cc99207d899a580e867cae94208e754be5cb1d9a7550a74330aa5ea0af7b395c69605302182e7b83479f48578003cc97f9a9741a618c016d475b86a3e45aaac369a298ce0884b582e954174a6325dcb3692f5c7df34bdd18905ff21604836978d7212b4a80824bf43401e9cb4291e4c603b4ce25693b31716b1e082169296156969e669e5f2ed14ba85bb11ca0d2b6824142aa605736103e9c9aa58a8f41c92b4170d0b11c59adb90eda1a58ce05b4a1e35b8ed2bfc37ff3cb038acb4a6796a689976bda17a91a85a9df02f4814d53ca0bccb1c5e359a25a9d497b8550b403e02b5556231423e8a7a4658ffd9da1beb1ff72321e0997c695e43f4b0bff99ef263231e2b8803878ecd3fefb831c35b2043fbe60000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part25 : PathN TraceStep 16351 s300.trace s312.trace :=
  path_of_check group25 _ _ _ (by decide +kernel)

def group26 := groupData s312 12 [
(29,1844,0x7d5b09860c030419e3f3589e3b62df9384601b0cc87f883407d1c8660c8ffbc021a559f9e419e2711091be2251e2735867ff565c3c4ca9fdb64c3e1adf56643f941aef373b3f861b03004408681508fcb9b0308798f1747901a191f973434523f2d828e8f96354fd1849f56240863e03505f1f8bc78610fd2881531d71fa12e598ffe5b9667c704abdfed94953bfb23f458408022c9f4e35fcb74ce3f4d5a9b3deb5be918643fd8366a08ffd41d1311ffaa0777082f8310a5e0a4ae8ff006868d36a1a13fc24668647feaa86847dcb0cc87fabc9ebfa8d9fc030d863dccc9ffc10206130186aa0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part26 : PathN TraceStep 14718 s312.trace s324.trace :=
  path_of_check group26 _ _ _ (by decide +kernel)

def group27 := groupData s324 12 [
(192,5154,0x1f66d26cffd699cd861102028fe6c21f7f1410f4401c7347083e1027f9c012ba4ba7d9e7a9a191fa1139a108cd8c26798bf5da2630df5d9886677593a3602d72060060143640c2e51bf949fde843610f42105747fb2292cfdfb19f5cc799993ef30355fe2ac6dbf02846317f1318151a43e7062a1339787a40c321e4cc1b637b493c91c0cc8794308d7c7571e360623110c9be40d4eb41f508ac2672cc334462309be3ce729d7edc8cf1ae50810dd7e21fba753513856576f95168f38b57e5b00e7353630bef41e479a12aa69b74d35504fc9a8182ed9b7c6c524d643d0a0219a1a63513644fc80659aee3ae5434c799c26ab121b460d063722056310932c25382d05989cde4214de7b858d7eed80a170b5ff32c435a643407ee5c18333060bf9d7c9f6f371ae62e2e361ddc4bb878d8b8b731b0c1d6104462accabad7897716e62ddc4c3325e45fdc2ab564999d3fa30ad52d7d066fa27464339be991e8d23ce4f3c29a6cd449ae0817e9041895f347c6829ab70d01b9a0a6ab348512c3785ecf3d4ecdaa837406d6702c19f5966538c1192b2cd568258a8d96e2029574784dde556484dc68784311367f80dc226b382659461f19cad386ab556026355664590617199a1a775aaca2ab2c0da93b8b565a77080549a0e10cd2ead26170aa76902e1592d403c25949686de3045945aa9b258566196d8d55afbb01ec230332b3479d4caf73940cbbd328a8311f8dcd181bf4d53e1c83637c2aa6163e371865779e869064f438cfef70349b579d34fd8d874e3d64a102e7dcf3cdbbe5e0cfa4c6fea0003a84031000a1201a6c306021c016f36035f60e2f925c8ee4094c0641101441c8c6234da6810d192f9592cf62724b6a248a38a48c01ca9c75d474ed9ffb0630c9984630000),
(179,3704,0x55e18da51909a12cc56cc9f4a1cb8ec3af20c8533b3272d46c21846604f4c1dc65399b18cbd0c8a8be17b91868d23ac32c4f2b22cda8d7bdef4085f41cb00085660e89e798bf9413610748299e899a0acc36a05eb34dedad096a1ed2d2b428b483926d9124d99e5432fd7685f560c2c7656143218ed30be82e1fdc7b7e185f1469f38d00f20cab866435c193c293529bf3efa83b5add8aa5b319e2c3075b00138bc847745cb515079fce17003067c2e0bbd5a530af96b525e176511a1730a55170b6173890dcf23d6a089a744839c0924933400567e49bacd0e18e9c333670abb2ea10eb3908ca2f68777a734b99fa213e1b0a683bf18f2cbb0d868afb56534d2a673f459f68421337e61ddbb761a8aaa95938640c9c3348c959945543b71a6d6455cf10013f9e06c34f6219a7b0d828a699ffc9cd618600be203a1007b0d2aba16303361a53873829d7b06a5dba0f634607a9e6c39a0a03ae94d3d85418ca7bc461c725d1d8005793d1d8bc9d5733ef4980ad1210f26d706fc9a134745bf39935a2cff46f94841e8d9fd9bda5cd28353a53849d4341bfd07d8e5975d3cecbaddf0f08a753986ac6bd5a2914013f2651b1a866a72ce07092a2778768eef28c27e29a761b514e7940d69e6f4d4006220000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part27 : PathN TraceStep 8931 s324.trace s336.trace :=
  path_of_check group27 _ _ _ (by decide +kernel)

def group28 := groupData s336 12 [
(192,5846,0x1fdf417ad62280c560174d4d86ac06a14e70641e0131aa1e847384506150c30d818c3619acda42853763d469367babd70cf5629b0dc9e927baf0c3b3589cc1b4d6f9cc8c9bf7185c96b899ed010f646180fcc73fec0a352afe5b1a8666849f75921fa36b7df44bf2dd3fa541f0226985bbe64c23501b4c6ccf16f71aa0a60c1fddfe83699a199279f00024fc6236fdf70faee6fb6506d340d08c680c6869b5ad71275ea4368d07526dfafd4d9c3ce04363188c613fac323d93435e10712b5a4fe4a11ecc7594cd7e48358ae6ba8e92feadacd19020df701dbfb26c3ecb1a63cf31a1a03010b9eb66c62c677cbc771a1b997040c1a069864000e05893b8c78792008e2f6cd3452f7caa18038dc4ee47d854170bdf981420616a796b183ca48643320228e22665e8b3c0830abc3b5895e1d6599af12d1673c3c2c5b75d673ce162d65afa9c4aebb566aa4335367b4dae9ed76bb4d42626c75367cb6cf5363b5d4da1310bde8ed367a9cb6cb6bb1e5f680f69b5d4d9ed74b9709cee8d872c75ced34f96a2a8e5b50becb61b5db6c36a673803369a9cb6c36bb3d9f2ef213b5d86d8c19e5f4b531919d3da6d4b11b0e5cc872b993db9ec534d34554582bc935a75fd3b055cf703dc472b48617203086b10edd78b856f170abace7587d55672b555941c6af757302e9ac0d4da72fb3d9ed45156d00546cb96ea84560cd4da09d898c6d7681246cb6be9045c0d37b48f2c336a15f08a9d50a2ea9da023886d13781f3301eaa35087c6b6f5568cacd5643799947554387337b37d0d324a96bb9846718a9d5d4f2aacd4e172ef48b5a4ab75c373eee255bd4b7c0d462ff55ea360a70838d58ea83269aace86769799f5baac53281c5146c0a99ccfbbd51521cc157f33f3e455cd01830a1d5783deaeebb822691c1ec2984671b04eaacf959a6a719a6749b26455ca87c613f54cf95566907e276bd5116e333b0e212624acaf6197420e34b3aa0c1f33466a02734297559ec05f136feab1b8039a06faab2c380000),
(22,537,0x6a7f55c02934496b8c53eaaad95366ab874e013aee03aacd384b19daaa9b20fc5045d508e03799fcfaa11c04e67ebea849ea3c9fc8f089e39c807c2a031be50c1c3f118000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part28 : PathN TraceStep 6103 s336.trace s348.trace :=
  path_of_check group28 _ _ _ (by decide +kernel)

def group29 := groupData s348 12 [
(192,5113,0xfdc16a78e6d7fc6a6b5149220cdaed3536bb1d4d9f2db3d4d8ed7510ecd54d9aacd355923408617cfe5f61cb6a6cf6bb4d3e5b51c29b13db9ec534d34554584156a282b438ef7c57f21352e069084191470928fc187836bb0db6d761b5e5f4b53960fdc39ff234df1c64c8c1ed397d8ed76421f8369b5d3daed60238e4be856d0bdb6cb6bb4da809cb4b9770ab080013162709b4c847201a811716c797da6a72db0daecf6770d80048f620448d2996d8a23030b36317307b5db6c36a049af69cbecf67b5d839352d257caa809230fb669c6f695338491ad1c3461c043525cbb2c0b25b6bb30da6256da131053601b6074c9e396d4143477376b26ad34f201b4ae194ec35dc5f120d9770050b772d5b4f68168448da6a077b6c7502507476d371d093675aa2b5a302ce02124519684e361ae01d0960a74d7600a5e6396d4bb4680ca51e3536b767b0e0263b05fa640a4a4e94824fa8da28dabada462491b4d9d35a80297a8daec2993891698de4c883694e8daece85cca072491893fd27d655dce2723113ff8218f8ea0063bf00879015ef918876744186b97902010d00014bbe8027fdc3f543fe58086081982e7a2884dbc86c462b184dd6202d24ae9f541c2584229a11cd14b34734709a28a3b12825796114213be59e2848596e0861e983e584f14865792124258a48a89a39220854667b88954b2da1657c2bba238172a20aa639a8324a532d3084a152833340983b3bbd314f2be78402d870cac471453568625882c190fae88a2f5433a1b14f3810c7f1606830ce402a3e6ae5fea98000c10161f1e5207b5c4cd6a1b9af2cfd7865baebc4a716bb36abc2b96b0b0ed625654e2015d78587561d75576ebc4aebb674bbe86621dd155660ce15759d0681df0000),
(192,4581,0xda7730abb566bc5a4c90576b5878568bef2faa0010d74030c1b018eab49432118d73d47240d7ba803c58b5dbc2b376ab76b16d1a65abc2b78548276f2aaedaaed06b10936b16a77d295d65d052b08d58ca188ef929a00a73b3856ebc5c230c47c299e4198e87327fe41c8e80b73732f63a028b5a4f6c63a88620e82d6d0d0e94afa647877ea723d276b0174386f33a8809a9be73b9e807a9b7f49c9fce793f2f29392863e3183080e1c62c8f70babeb5d84bbc73a09a794994a1cb3cc59f288b37599d7f5b82fe0cdcdcfcbcebe57f5705fccd003375b83066dfd6ebb5b97a1997f06765e7df2be40efeb6f855ea66e7e0cacebf99835d9b9d7f06667b918a8d5439ecd644402ec1ee68759af78c1b341b1ea1664b34ef50b09a59dea08330ac06874dfbd9f9a5221a4706b33c457afe7e660c147cd88c660f2b067e6d6a4afee4625c68699ada8ac898d69a7f9dc8db2106b0c84207139ad7b5ea48fc5a942659a2cefe6e0c1adcddca7d81e6e68862e23599bb91b90cd604ed118cdcfa4704af2d6e681985d679baec1997f3b72371c836007abc6599f6843a66b948873ca32dcec209e694b3019b1956c05c066c653b01500f6328d80990ccd69150a9b0131042357ea16271366a5fd8723532f453d39a01f35a0c300879815f091dcf034280eec790203614ca801cc9a886ca8013a601ec90d401b202f63fcf0bf3e9e400422862377c8c793e14a65a01fec002f02d64ff46b5c3620d70f620e78619df94f699a22cbd784ef4cf8303c82677667ca3a2647dc99ec4af64d1598990000),
(10,223,0x2b5afb6836193396ac351d2170a7ab88e5da0a3cbe98d0c7cd7000c20000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part29 : PathN TraceStep 3607 s348.trace s360.trace :=
  path_of_check group29 _ _ _ (by decide +kernel)

def group30 := groupData s360 12 [
(192,5299,0x3ec4107f8ad91bff926a7f575c08c6032356183286e82a41ee7b6749da59fb1824913a0d9228daf836383627c4d846d83db1c52360e8a42d1ba03e30a62283cf271885f32687b8d0bcdeb88a95282445fcb9f1bcad8e0d733ba80412d8df7c9289e7544f2e21c2b65110699f32b0e311ad26186c0c39fd16146a68a0cabd9dc36a291f06e31f4470ae1903b3fbc793ee7db34f2207af50c06effb170d013fea3353da8610daa318ac63109bb10c84b092114f2be7842280ae7ab2d88e28a684734734b14d1c268a05976c255dc45297ceeed14762503d32dae13be59e2848182b21a58f9613c521d8eec5572a268e48821669b12ac7726838e8c25c2882998e6a0c8b054c212853b612be108cb1d4c7b165c9a974de4d8826e944dfe7f5c5d76a7b209f280f50a00509a8105c19680ebbbe832e1e59bffe43c00181815ecd43b888d0c012723988689fc59e9021972817342304391840aeed9aada8686ced019735657132cc5f2b0c786b9787becb186b8c78b8816e500be8de185b8314698731eaacb70032b132326c8e932860343e42c8f60dfea3cc3010aee1c0b1e821d13510265a0ccfc1a383060d768e76b8b5f4f5ba39b82fe6eb498a133f067e75fced768e0ced0cecfcdd0cdcebfadcd7812ccecf325197af31f833f5d9f9ba3adbf83065bc0e89ebb3f5f7f5f7f3b3f3efebf5d9d7f470665f033787b5b1084c9126a67768670c099b61625260e6e35d9e0156b436f06668e0d76b74705fd6dfa416699d9f83068804cb5f7f3f3f399ce336fd2389974ad67bce5b3f5f97a374d3eb5ae363030d80d14185436a35e8ae5b8902184870a263578b86fb3932cd0c821369077589678b55b068ebb383fedc19b9b7f0665f0cbac621edaeced1d7024813e9cbd6ebb2f5a05d64045c3025ad32919bae32e8eea28000),
(48,1013,0x61f5d81814abec2c9d436302d992cd380587adc36878bd9809759275f9faec32215559ac2b80dbacb3aecfcebb236d2d6b185900ee97880bb046542796d6df02e97807bb0558031c1334053f4491dd45cf5069f54ee1991c5ee6e2b184c1ddbc00c2e7c9de9fa4353713aff9382b14bce55306a1a4defcfda82eb49ab14060000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part30 : PathN TraceStep 2055 s360.trace s372.trace :=
  path_of_check group30 _ _ _ (by decide +kernel)

def group31 := groupData s372 12 [
(192,4438,0x1f35c4ebbdd05350ac530c563079c65eefa35779643602f3809be5594150beb9b726cd58034cadc08d4ba60037556f44a8f4715eff44561336a68c2492f0547d9f3d886491a86be247b9af6b5d1143985389cd3b3373d227b5dc4089e1844f225c4838cc7e57ab9ae572bde8f71d7b56329d5b1a3c26c9ca4c465c48654c4b2b562304c2f22ab9cd2dcb9a7341f08caca6763321b66a41dcbee9234771ca708471c73409c93477b877273c4d1df2feadd334432084d690e5c32447abd5d75021cb4aad9e53a1d70521624b191f6a50976a46d46ab9f10b34394ead3196e5e04876a4acd42baea21904acc4a36b6439e28c942d1d573da508823b44ad53182dc383bc33b2d479761725e5318acb866b32c8d6b98afba1afa24d582f3505486f08e6fb8f76074ccffd896466e51655ef3c6be291514c7e0637f4283c1d134eef9d01158ef3ec01c778385d35011d98a1c5de580ee9877766040f1fd030631363e00f686a7386612b25bc61578ed03abc006d076da88ef788300ad44ee332d46030b79cce0975319d90cb78ca483acb7e86fe1ed07801ab40c353bca003ba8d7895179e9ad5ee23c0d565e0a6a8c1f180ee90e12f0961c61850775c4aac0140479e144840c8101444c0f106a1e05e720d401e61232495573cc58ef9b9e60afb5ed2368639f43a6554f5421a3d4d5926884687334346853d10930e1869e9ba0c88681c1a2e11e884ce5793eeed86d5768ed7aa864fa9606155f00fb9fca8c3326401d3627aa99a9245a28a6e9a0000),
(192,4113,0x8f361b4d10e884618fe3a2cd1665c2a299e8aac53602131530258443a3e6a184a29a28b33dab344d5514d8b2a2489d24457d71944d028b2105a7b554e6872b14d37c3cfe96309b1005cbd5e6d4f451f95fad5af87c8cb14d154d459b53d9a1e2c7723098998d75513d34614b668e5a54e391d14457520874ea3b69561b5111a8a03b5c6f8e289f0756317c27f0a940548646d07c51042a478c298a8c05ad2ef54adf7adee75866c26640f1a74d5559b54536ac96be6cf5d9b166aaa8aaaaadd166c1622535533ddd8a295ac8d52760e7d25422135e74640e9b749cc659522e2ad961582b3d1e9a6ab762d59a853a2e8acde6c46a22d1702d4856be7854d45ba29db6a7c2b54556a9a0eb9b562966854b2df917c9884278a1092041237cfa6484229e102ee2398ad684023ccc5549998a2a1be0600e1355569aaaad353ad452acbe4d45d5328479c5ca47a34e6946b458fe8c30afed0c11a30c1b0191a942c0166ab1873d54268bec614ecfbb6d59b5559b3630a8604b58b1dc8c325b0b36ac978c3a8b74313427b536ad52d5c334176d3557430f6515ba19224c07f538ecd02518566f939a2d58a137328d30ac596b81cf9daa27a94f705d251af3ac10ee5da2257d668018085b90c32de65694301832a907988845cc6292ad4c1d71c0327c3b15008012acd298ab191b5e1582e044f3a66c45381f6e9b64d08af14468f6b5a8d478000),
(192,4109,0x39bfb54285b2b7f713b9e70cd8641e51ce3d12e1d55dbaf12bac9a9896f170aab96ede2131312bbbe80222603a4db891f40a640316ac2af0f0b0f0edd7864f4c2b572de1e15baebb66590be512e0a3cad26a83b94d7858b6b0f12d61b3f8852d8593456ad7ce33acf616031aa08f5dac4c3af0b12bc233b18571a56b14d255aec3d0f28176ab58b6f0b16b2446859b772cbcfab425117f71cef4b6883f0a93e6bc4d78b68e7e5c4c3b38956262556ee57dc8dc2649d76830656f170ade20beedc3c5ab0f0eac4aae07bb5772e8def17a5a55284b4650000b6db130ed56650e66a4c61dbeb3c343b79d31f5930ad20eb0f6b401d4344048627461e13120506ecafae39ed00cb2daa04a232d728b3582c090862e8be1e91d77b81fe117db9bb60ac01d78ba399d00b47934a2f9c1b1c6f7be38c9f60b391268dd1cc17ad42e7e6bdae5748b135b1abd5ef73d5ab148913cbf958da5c56cbc94b8b3a36c45d4394e933793e228d0ce6b29d22475d3e77dab83275c0ef4f8d67d3dd3e29e1a75ab9f1a4712bd5ac91bd19be1d1342a8981a1cd39946d1799148031a88475b5ca8b1535cb550cb24d14ff6485469031d3ee9b0962409d481b8bb51bd2b5bd1b2248f579f6034f66288da69d0ad0165d4a3de69531394c033966244f3b136bac3ff12391c4e4556a884ca238df1b39364933bdb4c961408ebcd35a93691ba494ea4a661688000),
(4,81,0xacc43dba3319bdaf24d78000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part31 : PathN TraceStep 4540 s372.trace s384.trace :=
  path_of_check group31 _ _ _ (by decide +kernel)

def group32 := groupData s384 12 [
(192,4709,0xdb294aa711dd0ebf0062870500cbb48ecfa9f79771ee95586666021804c4401f7263cee66184e6d73fa861866512168c015c793fd39b986c7938515a147445f3002a918c04d406880aeaa1633caf3b106676c298428c21ceca86140ede0e83d182f9810bd480afec7e689cbc91ce591c18ca377d855f768e45370078100c0606d2c7f367803a4d0a7a70a7a0f191baf9a9dede065653a2c70bc1c807800c31a60ddaa5e71994f767303022b1d9dbe0000c07076a02d10a6bb1261030d2bd4b970060066522a5653ea81d34534d5558b5559b166d555534dbaa8b56a7b355178ded7bdc56c89f4de0597dcfb35d80ca2cd1552568b74bcf5ad514da335a70a7b545401865d69b16eaa68b750732b190d73daaa9f0019ddb67013e2041e19385d8b564255668a228a98235d73d55521933c18a6cbb9e2a8a34a6ba29b74d07745e0c10d1001824f84a1a33273d02213669a8e79b1856a812a9692e9a14cd4d873cb1187dbd044343325462a853361a9a183a4d184d53643a580e6aacd407114d4d263a22d59a01e56ec01618b19518562cd92f55a62ee53e155452c584ec098221fd8ed0b697be00bc63f23178aa618029bc3cef0bc0184769b8dc6a2f8786b5a6d777a4dc1cc718613bb17b60d47bbf41b90c831c3055ee9ba6f46a077bfde1840978fb52ed7717c32e8be6180ee87b01a8bc71200a1c711de3563cc0f0065860603ef4cbfdaa6a140314685b8ba4590537068a250be9e698971ab43834e32f00001a3f0d4c3d82313941a76d5fbe0c046864f6a8983601c8d3da4ed0acdf1070061ae3dc1d401c28603a5d9e20000),
(192,5045,0x9502e1640618920daf5b5fe1fb9f18dba115aa88f658a67a6cd2a7898972e5788138dcff37ce73bc853c3c5c5b95e2b8f4b5fa3a1a3af038fcef39cdf41ce03e47239be739ee45e39a594e6f2b86968ebf475fa00f9ee3f1b9ce7f90c03f4c82a8c3b9897313141f3bc8e2f3dc8e780e7791c6e7b9de45d0d45ad3a67a6c1a77104e47238dcef3fcda8c465738978e8dbae60ce3f238dcff3ad0da78fc8e47239e5378f9e1e2399a7a00378b5e19cef1b9ee3f239ebc28abe64cacaee62e2e1e23ce7a69b3629039ee373bc8e473b807483e75f6ae78437d471b91cef39ce86f1b8bc8e7f91c8ef4cc191a38f4f473b47473d4577002ac417dcb1b0f13171051b6e36261e2e203e3718517d1e381cdf1ba0e3f3dc869e0d0c19da1800e739be783f4ee0d1b3494bc281b335e3ae8528875c4606a57962b4fb3d2d7e7e8e8e7568e7433b00af65c4e8391c6e8057a31714404bc4e6b1e69a1f525c9a6c60b9b8c6019d0c570d3d0d7ebf441f39c8e739de6dcc19b46bf44bc59e3611418ced13b11b0fd685d7648c5d1c5cb4f3841ce735a6996c1a0d3c742ce2ee7414071cf12e01c8e7055ec19c7e700fc769c5a5a1a1a0e1a5a79fa39e2699e8e7e8ebef0a54a2f07605657182b9e43502ddcd6b3835a40d59676701c865d67213597b281d5654bc5539ae266b194c5e365c530a1edd3d7696bc0e47239c7a7468e99a717829339d80e97b808c6065c7ba6aa764bd9483e15934e6d00d39b079518ac7db0fb3d1d7e783e3b1b2fa048452988d0e30d71afd07d13a39fafc07dc4acc3c4c6c3c50ce47208190c8c46969e8311852988cdf1c81514a5866461cadbe4e88033ecb9fe4386bc670b431093671e86bc8497873c7e838f83c8000),
(192,4120,0x38553b0656d9663b3fbee4172305c5ef43bf801f498e471b801f19bfff0c6fe00d3bb700501815ccbdc2014ef18369a806feb2f3b17959252ff803d8e3ba1e6b57ff5580c002f1b804bc6a6f307758f0100ef4e3700c0cd003bef5001125e0a1eaa14001806a19a6232f6181e999343223371457cd0a333e819f41d9e07807fee5fefdf9ec5e8e025695261f530df400ba2fb000774c088d429bc986d1f25ee36b887c4cbcb931321c8de1cc25c92019321464b913097200225c898d6790c752399382873cdd9031b75cd199b4666dab501f7cde48a6181ae1006ba47b21e00b81e6ae28353d199a43427b899eb4f53c4f614366f202bc44b424265122157d917e71e79806be835c9b953d928d929ecc2fbc019df81d8f400f781c7b9bc336f1e6067bc0126d71ee1a7a207be3af8362f1b37b36581233a8c87003f7a1c3997337212c84f780d1c8003de83478b45a9a17593867bd01f9e1c036745b70e8215de67785f03dfbc9f9ca9a60fdf079ecef1df07efc3c16ed9ae1b977cc179afbd0f66ccb89ba2709a5469b47b37b36380e37a4347c38c39801977eed8429ecdbc1ef05d399e7a40eeb2dbbd30d66fcd9eec28d8b39693efc03f760385cc0bdfb301869ec3dd7b051b00cf7e1a8ecb53a80e84057c4a023d21bee401ef1a86fa3289a77ce990484f774b1236b63363ec979ec70a78b84bc6a30d5a688c4d32f7400f7548e8000),
(138,2491,0x3bc0026db4517c283f801861a6e9d013df0795850d14979ed0686733455958aa66e66ddc37186fa2c1934f4da8732d16b18a5e6f4d93d9b03215a64f320e9d6829e1821a54bcf6176f72a7a6d84857219ee99d2ebb66e3dd28d81a0969b6a2b310168f43f9c847b7ea9634c80b4080bc80371e87ec930cc538b931403202d0aa71643934405a3c405a5202d0202d19017260f121941c05a6327f9de3c178f0dcb698f1a1a6fd6608c05c0f63cc0d065e0cd4fc9a77b21c6a0203c080c6ba9a1ad34b94198d5f00d9df0e0a0036d303515ac7b0497a2ac0e060c27f164ea7782dd19c9803919d9060ecc0bb283a48a06a32279bf400638c071f7e71de0197580db893f4df30cbf08f0895e2fcd4da66d21428558001556a33ecb14f132dc8da9120bab3e99669b6402a81584677549982d4b1c2e5eb38060000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part32 : PathN TraceStep 2970 s384.trace s396.trace :=
  path_of_check group32 _ _ _ (by decide +kernel)

def group33 := groupData s396 12 [
(192,5016,0x7d086c7c92faa1694dcc03c0001850cf001835056fa9392584f14f2c2109600f3f5fa37f4f5d9f83473f5f9ea71cd09a0617d692203d0cfd1d6e9e76760d3ced0ce0ccfd0d0d768e7ebb3b473f47038492421195f6c908e3bc688a56da8d27a38e383bf5195f2923512333ccb3461be6178512e0a7203434344d3fd1d6e769e7e96069abd5e91b51aae78301f6cecfcfd0352fa7a79cd0af6bdae72ab5af7b228df1bdd14513e28af0d468e06a04cfd1cfd0c1af337e767e8df3735e4c784c1a3a19faed0d00cdc5a2f46c9144e7c1a589033cbc9d7ebb44caf168f7a66c2118667bbcd79da383434346f834d0b4f205c679da57f5fa39fa0ded6998e68ee14d9442505799a580c7a40d000fa73b5da59d9dafd17822f6a5be0c267082b60ced2cf18ad9e6d80a2cb60f7634b11f1239e2c59ac57d8d760f4a60f976232ac8c3b6d9613492c92b8533bb805ac22bd17f4848675ce6533abe7203297758006f434b3ab00c19800c078b8bf1138616c7352f71add105a8c1a2dab6dba60193119599e2bfa3afcfd767ebf5fadd2d7beb9d1ced00881a54c0aeccb2d2d777a629816b1a3a37f5fafcfd68b54e7286f4e3cb28c190c2b1eed40503f712c3a22e8af6c878b4bfc406feb40ef4ef00bdd888ef877880a02287008de30ccbd1307e008001813b90f3535628afb59ae3719f9bc6a124b43591987c1b8bf13545f63c5e11f5806e453d479e40c858c31c64a6f1ee2bbaddc80620d03389351cb367aa061439b0751315991693acabcff9d256976603c067a5c1402a8992e6cae802f52801d0c757e8c9968968f86f681d25c6a56879dcf16605709e5af18148be100b3da2f26145eec00c0295a5c80eed2fa5297c6705880000),
(192,5300,0xa55cfa641a9548feb2d7fe61df9c6d3ec03bd08451817f5b7efaa58b3550a745566c173a75d7f5b11d3417322cd82e7c6ccfcbbf8224a29a69efccefa089237a0b68666660a24b59bc719f6e507a3977f5a0f473359ae5794550acce5e6e0666d5a0e8a8b14d9a433432f05fcf343330cd114819ada37b066994cf273b58a293ed9b90c30cd44065c8c421a0a3f7166c49353553e0030fedb53432efdf079fac14e8155f299471c911b24cd4ecd362c97e687c81f7f2efe7017f2f3afde10ad433bf7f0660302ae86b4b5fdf9f7e788d20b7b3a291e63f10f4e35fa5a5a39da6bc3137049d6a74904a817dc9a7a3a1af8b55ef8e36c6266f1f6da07a5a5afd1d7e888918cb443423a33488a4a665b533b4f47474f39408c69a68b578471dd86f8f3f61afd8e7e781afd8686c33f5e1f55918ceda41e86c347619da059cb63a1b1d76960cd6515586ce28fbaf4f473b3e06874c2c329f62fe74b4745c69302c69e8056dd2454e1016630cc3f469ebc37b08a98ca33115913de2667ec3434f4f5d11be3156b780140b66907a3b0d769ec0e8cf4f5fafd3563098767307c868211af230a6dad2a83fe9a29aac81a4287c9b109afd3d0d1d3bc723c45439db65a19fb06a4fd0d2d769b49b169f801a3cc9835ed1d296dbf8474fb6bad3149c910c9c575116919723b88b365a42dc1494503ba6d5364acaa2f0b8f99203d8ed398d3daec36bb4d9f2db2daec75367b3d4da6a6cb539710ba767b1dbec767b0e5cec5b477df4b63b5d972db3da6d76180da847680dae9f31b4d8ec76ba9b4daed365b4d904daf66504d905da194b6cb63a9cb061e2da6a69ea6cf5367cb12a5e593f4a06422bdcbb55ae547b51ad694155cad5703d40fb3b3d9eccce99f8dae986f5b50b4b643928b7490a9958b566c54288774daa69156c770000),
(192,3631,0x3a2f372b11ac54631a4e5542b4358242b6622b3b0d9f2c0045038b4b97d4d3e5f65b4daec541a3d355366c9310d14014bcad88a3ad434ae4e5b4f69a9b0db6c7535364194bcced74b97306db2d9f2da6d4af26d363a9b2dc2199a125378da7027e2a07dac8d7a0a74398d57b3dad73bd9891d4446460558d34675c0d4b25136f056df1113ddb2254a0d2c06a6a0ca6db5d9ecf97199cec36da405eda106b6aca410f9b2263d1e2efa62489a0f6b86c79f2db3daed34f6c3341c0db67b469864616c48cba3a88cf4a85d0dc5b62b6c76da3b5a0ffc7b3efcf30c85800c065dbe36f56726df4c062db0c22ca2d5921395a1e3d52c7e5a237a5383014ceb68457c0b930e601d38404d0b16d86df61b43b064517cc2a4b58e0eeccd361a9b6d8098c6df4cc900db6983da3c880d3b2db5d1db6c4ec5cb094dded155a001362aa6801219b26dd56d1bf31a15b61288d9f2c4025af86ad01a1583a954366d14d963a6115d64c39a5ad603aa11836d800176f07617674b6db034a5cb8edeca76acd478859341e5d4060d81860c9f2833508d4d90a9b7ee9d3e5b6641ae7b5e5f4b6a12a2045b33db6c35369a7cb09038615b1bef0c52383f9705628d95ead2b96d358c1b39c11c51ad88000),
(145,3197,0x1ae5b97d3d4e5c768c241dfcde340aeef486401d3252ab0a88447ad86acc0045fada8039da6d76550f4292dcaa89b600f23604f715711dd6e77a20c131ac00ccca940cd8b69a95c73b692676da9b100519c60ad4710dca5226d0a09b153aacd96199aa019c3809c4a44d68c3832bc21ff6ad8cba8f28371a897bc408dde484ebea1976f0907c98ba00bc8709dbe204419c7efcf0051741f1e9df3ead7cce79fd5c4a790e3a01f40a3235339819cfb858bec60b9f2f7a378e309cf344d9fb7353c709ce84fe781d00673d178911f7a7cb31c2953ca34932b2d640c496b263315bad6b3892fffa065fa09f4f86c0a60efe293cb28d407dbcf677a61c81978d40388eee583339a51c94b541943ed6c1e14256415eacd9a3841455e307b92dcde70d6ad889f7cd215fc539f0a0d31e412d201319ac1ab93a40dbc5f5202400f12ce0db148048671359ada0101008c40018880cd00732f15e158c059340469903aa9032d26bd415fb99ec792592d374a1f05d29284f1978ba06397b1e113d384a795350f0204ba77d8034a780335768ac5000000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part33 : PathN TraceStep 3012 s396.trace s408.trace :=
  path_of_check group33 _ _ _ (by decide +kernel)

def group34 := groupData s408 12 [
(192,3312,0x7fb94e53e7b423d812f9bd97c03be6e60019784460ff9197f23e8bfabd44480ee9830c0b74de6a14d4c18018e005f65f17cc0ba018500cae479e79e87484b9b51e01b214f317c8a7a8c001a8dc1c46af4f68585f555780226eb2279c48c11cba81aaac53be60c52351aa03078d8a33cc0060de00829f04fc8323b050e08d008cb127d130bb0c694ea0d6cb70ecf0f2ab77721e61e68189e1a72ef4c001166d07b835a3642b02294bc28f824eb50b9a3d230f54b1ad51710f4d6390f56466744f858ee65b0d5301953e8a5e4592e5a86d3bef1c40a034185604a2a1402b950c899533ed935038bb57e8b42035b4089af1740a74a985ad829ba02cf29df601dc80c0c09753d0a68698d4f75aee9d2b0d874e67074fad4782614e21b3434eec4453130d2697e16c17817e00b3d118ad2ec0e93795a60bac030cacdec8d1b60a5a9566a508212269d869a06b27dcb0b306adca166983a4a6d592ea9dd31b51918006d48cbb31c6d521a65d9a54c48f0d6969e0cd0d839017f6d5178c37c056612e40b0ea05a6b9d2942e669ae00481b206854358a51e7758a1af36a000c578358000),
(192,2548,0x3640f22c5c988de60ebba577ea59d9a8349ba5a69237d4064825acee14a40a5d91f08e8130a6594f37ca3e21dcf6b1ea1aabc5f224ee918c3a8391e7d1b41e4000fa85d57f0f7e9d4e0887fa79f2edfd84446f743218165caea13c6f634d14e2f120d34edc0f900e2b10aa2b0d8953442c0c4a522430d32e0a4d1d28470c1459430c93113ed9230d089f34fa4bd07a7a7d2839eab2e80b5721d04fd3312258573be1eec2e316d328b82390f1562cc73008e19b2072de00305a0c5499d316a6208328ad555fa55c46d199c11db5e6446209010426eaeddf24276469b4a3b61d4923ceeb30f03709105f1f7e89a0f03b14d1704c7320750e7526a80657a8d24033d6916684383ac281131c9089d290860510950051a1196ad0a05f8e89a2200aa2a1f3a0742768584bb57598e9776d569028537108128d7ed59860dc684168d0000),
(192,3822,0x180d30f7f01c2349f752f2634060c553052d1d2d8603baba1f1740b4c59b0333baa79931a54ce2cd9cb347084873294af94708e679d9c114924248a11c9215fe983c6c7b9897722e6363d79186522626463e2e35cc5bb89935e4e2dcc82dfa3702e1e561e2e4e35cb9915e55776e5cbb5e45d3ae716e619719625dbb7710248661b2877f18990125aee2e362858cb1f12e63dc3a424cb16e6300c86d771f0ee988ab34b9c3c8c53569c7c5b85e99158c185630d00ad93030c5370e882729239852299a88a69454738470208d42b4af9636a7a9058295ad71a89212c92b5dd92288e887cc2fa73056769f6f42f9b188c561371944b24f14b1cd199533311419096437199b8ad205c1391448c8c30251355894b165770f1aedc6270a865917025d77d4aae58d877713205cb593531b131b1ae04c07f9e36303c6c618bd5c46362199171570249c3c6c70e6b1d84e38e18e2c662884cb198985f0229a80cc9b0239bcf7b11515ac639588d62a318d049d6a55c97c3185e5d5ce59a39e29a39a2964925969da0218278ead45717b97c130c33265d3353324a06462298642a6bb0fc31a190dd8540636cf43dc5140a95ca4ead8d72bc91356a189d04806c5a16d3220c4311a8eab06fab8108126786e3330dd4cb01b737e33010caca1980550a88000),
(192,3454,0x160018bd37a28caac674b15e7879e2c0f9475ce364e28fb8c929fb07f4588c568c5c718b88b8fc022eb205ae71bc133ed930998c6d6652d0de17e61b28aeec058c5a4ae0793611ec6fa70c512b64e98734b5ac6f95fb8ae3c62c67f9d177517c9b07ea7030603d97ffe145f0a6180c23cc33c13e6f54880b9cc0353795c5735d1f1dd7cd1ad20655e68084439c3af8d10a850c9a144735348def8a59e78512d13cd34a74ab059ce69e7a2102df2c93d12cf09a984d0a662ed4e5e704b2ccf63a28a2795f6c6f8de50d100ccda3a27a881ef2cd3513cb0a299a4a24a679e63336967b102e435180ceb308521329801f2cf623b17c355a849943d0a422392893a88b024fc4f0f836289d06c8581039df36b514c9d44db24b1a940b8b20658250933cd50f3e69113ca256d2c54529aa8a514af10a0c5b513427171b427a66111164ca55355621b3a0d3cd5f262aaa15e1ac2f01d40f405a8c542225e364596a1497e887ca784b258a55958a6166942d02f4a717a9aa4940287b039549714c4010727b1b078c1a646c0b191435e000b985538d58ce02bd18249544c265b3397a31252b13c3182ed2981f0c842869e25693a60000),
(192,3154,0x2369a3cdcb4a83b618da51322cbc27982fa78dba9bc08605c05d32e3dabd6e4b4a63ac281f0ccdc146f336072cf71ca694f4b3a18bf12d8d0a7e50b334f201eb7442f4a7c0eb178f991bfd5307d06bfc9200be64de615a6f0d42dc1ad3e7084b44c379a6a609c270097aa2708c184773545290ca65e595b310c48c8f4961b0e8466b26d0c778d8c1c5ea619a0d18734959a8720a57121a2466c898e303003d9234a5a7244731a1325dc1da882d43c6c81e4e771158c4bfe50d873230041b32285d7aec7defdc3e050cc88a2afd007fbc60fe02b37806f63cdadc9a3f2bf573c069ea98478151e5004495b01c46f30f3222370911135e5e89c5d55614d807a05213846a412a214d48d0f2d73cb0a074a6d2545e4450698daeac518184b9ef3062271d99ac453234c3d74a21999210480797b4a77d48c81520a12bd220cc58368619a834074e4a54a01270b431786b4e835f13b406c699144a1f832008ad8d76b2b5ca1d83a96f4b4a9d36b2027b773369120f165b4e93b5ae5092533416402402e1b6a6b0b54405cda9278000),
(192,3476,0x1d3092507c26825c2689e730dca750307ffa879fc19186559b98a20b89eaaae6ab98f6b4cf2acda8e69fa52c96211d4a5b990811b3f7e048cec0e6a4bb01bf7d22a4d70540f01e181e00bc0f0883c786251a5e0c15bc34965a0ce1c4b0aa2c04340c8538b6303dbaa6c01860cb2731ce44fe654ebc24c24ea80fdf7f2320b74a4a9bf0761c2891f655f74c1f0dc037dfa2d1ec61abe300506d14fbc0128a6dd3459b55536ad53552746bb362ab354d55630fced5566cd351cfaec615aa2ab36ac19356057fa3558b36ace15155562ab16cb75900560f25ab35516b0ac59b355549cead107eab0c2ac8558399d116acd692ad99ecaaaa8c2b2d0f25a881762b0df641fd91370d55ee519348238d93e1a444ea1547581514754c31906d42cd7c6a74279cc9a381ca22a6db86b10c42e07336579502fe650cfce30656a39574d3559159b58b355914bce99b12ab160bb018ac34d4598c6d73e155453551509ec4f86062d76565ad5273d6f3cf0ad55ba2c8a252b994f5daa6865d5628e4ad0114536c0ba6d4f64c969b6588966d5031c08742d49c28a2d42d30aa2ca813ac48d68db54085a45442bcad66e1c42332212996ac8a78000),
(145,2090,0x64454d51bb226b1d5b1920c5da32278add350b59a2de11ce60972a911da03b6d0a7d4e4ce614e1add38b53b75829a685e2d6742cac216daca173145b0f62059ad4e0fb02eb97ab4a65e969c63559746e6d6aa25c6d235eb3deae1a71712b1b49c8351ad6115c35f8ad94b426f1bbe16903b87b427aec063854dc88b7ab4250adb6683c234b1b3415c8ae7a80712156692815b31e2b9dbeb0ab8d2c4a8bd1c7e9c7028ab0a76581dc5414aa19772b162ac4982d995a1d2c742ae87f1dc1c08138c39cbc9a2aa42e59a248b0b3278b90f9f312c62d82c94f969cd3ed71a9559ad491921cc10c3da7464f7153843a37900940f944f206d6fc8df92b5f8f41f32601a56cc008d60000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part34 : PathN TraceStep 5911 s408.trace s420.trace :=
  path_of_check group34 _ _ _ (by decide +kernel)

def group35 := groupData s420 12 [
(192,5158,0x1e334fc294fec01801a21ce58e030c33084aa76d980aa2e614cbab31421732c0c39f499a8615172909a118cb6659215fd0011a55a00581016c110cda0be4e0ee8cd1e40cb0dc65f496d10b92d5084cf64c32e4204f46a0cd840e0d3652c25019e8d6f42c2890adc85a168b250b4222d628512d289917134adc65bd89a59f19d36752c149ca1489e92923616123b3902ca432cf90b29c5098cb0a72e373111b4a349922a1a18c9c57510556a9490e889d3f1173f3cdc4e8bdf307e836f76ca7c91c46100793fc36e62a4e32f0c7480d3ccad7a2183b9118ff0cd36a52c6bdd146b104aaac2ab16aa432cd55daaeab2d3892262b9f49b9cf7c4b1c491b5f1be38c32aaaddbb7554d46beabf8e936b9f13dd24471bdb4468f05fc81d35628738abc3087d2469123de638e1f8ad5389557501856ad992c6370521cf6c8e7861a0caddac20c08fa3894da2b5dfb7c3652348e3362305cd35ba9c8e68b6d1b34269cfd024ba3bb16b0ad5aa6bb74daaed092457683a9d3e4aacdac4b564a35b76ad576ed8b7edb56b0a8aebb15db14b8c3b420de91d1aa9b772aaac611489855615bb7e18de94a210490d33469714ea3ec485ded6a1b1518ac2bd89510bc4d3b852ceb4c1630e9ae9b75d9c3b74e10667a62c2348db45cb766ab56ed542479d35e15603492d6312aa449156d419ab12a655d1b18b5d8ab0ad555575d54d75dbc176ede4b1f664fc66e7c90962922a268e48a78a11cd1cc4ab1c20f9613c524b084248065a659a61d355bac697d1b4504aecd8c3ae9aade15ab3855d46ab7690222241366bade576e15929529af0ec089b6c667b2adac8441ca639a83505287698425354b4257c2b5788e0006d1356003800e56238a29ab022588c3b4d14206602d672be78422c3c98000),
(192,4567,0x21eda6f992574d748bccdac2a84a0e91750036b15e2d86c235962a5ac2b4d0176628ec1a6c4700cd94ef96788350b65206229442081ca90888dab8d60b2dc1723510cad222a34cb9b34d130fe0006800366cace1dab3680d46ad6a6ddaae9b36566ddca2d8258d6003ce10331ad630f0ac1d4ad15d5431704ddb62aaae5ba4a44a7b3e0c3b656bec2e0f320f4372a94354a407c7c4a38bdfaf6fbf642154f2c279a79e149224279679ec4289ec4b35108534c07bd6d935701cdc2ab7889b587bd2e902a6e08232e161622d957bd2a86b28cf942c4b0a4ada679e992892934fd25324b60b180d2e41b689a5b13d10b1380bac808ba9874d9cf5422f507a85022586e3162ba880ad682b7e28c086b2b30d53a340ad4cd44c5ae22b0b1cd0b7099a2ba14663a95aec631a696821b87311268d6fe474dbc3b21d2f1174fab6c228d376b26c0eab675c57436d80a20a01071c63793c379006c23c633388dedc1c44bc2354e0dd156216fc51ab001a0d7630b0ec5766d5789982c2f144e2f0da0e56653de8a9bc9d3a42146d0874d89aa0bc8342c36ed6b587670854b0e415bdf1842941d0d5c85755e26e6abdf0c7a4b43e39d3ba4a94f7d520fa8bafd1d2d76d306983d1d3d0ced9e0d2c1d42a2b5158dfd8cc9bdac2b7f6d920f4f474afed35ba419a3a5a383659fa2d3cbcacbcccac96b32f2f26fe46504cfd3d1c1b3cf034f3f473f619ed1979860e596d6e4e5bb3ae2f127350468187c7a1a1a1a7af6ae3e665e5645fa6f39a848b463743619fa3a79da019b0d0d0d2cfd0f0dcea0000),
(192,3753,0x3ec94c68a2678da46c3475fa1afd7b07ad796a3c30be34343496d95981050f3cfd2d009a02962216346a98e25ab58d4ac81ebf475e0005ac4905178066e5e46b2f65b572c53849741fb6e96bf3f678345a979a77c594d3cacbcbbdacc8892924163e5d1cfd960d109a7a5adda5fd2a02a5d8a1e49afd2c1b3143ccf434f06d35dab1be8510fc775bf503507aa306d5688ba40c6b1aa180b9cb065000c6db3d53d11c92c939cea37307cca1cc491c674e508a11485699a281b6f28cae56f2139c4f47c513e32955e58e841af299232542d2e65ae6b4af0e7962ce694a74645046bcbad2542b898a5fd89a8d312d1b892b78cf91885611c51a931a50579cc9c8d27977972c85da2b35c1d249b34c709629e48ea747250db892e52491c906926721488f8da44226572cb448b25e15ddcb4ab27962b620e59139b13cd3b495b5796b1bd72088ddbd5311c8626e55625797975524aa42ca8c4da309cd54b6e63243ad5c2da433375fa4b58972d58553d26d2d94f14b08ca0d1aa2dc0a335394629ca215950ba9ed9c8a8b64a66e1f2354e4a24782a27d3a63588b291f499a413353be74c1a6aceba5b2af6d24fb1342cc14a233a5ca4d52c8bb3b8c251b10952929345862694af24d4af2696a031cdbd4b53009a2141b220000),
(192,2965,0x984d35e71933d131342f3a89e13d334b0a27a25967964aa59ef436896c54d51ccdce7ca69ac492980aa7b7bb9ab6d81741bc9a12c92d6e638da854b5b5a44240b768e124e74a98b5144658e52cef0cd6554512c91cf21ce1528d8d38922a6019491904327717d4543185b8ea183caa48ee86d276eb8ca442c558a8515b7051a756076db3268cc4ed1cc0510d6b6114fe84470ffe9edc80298232cbec8d766b93b3511434a699812850a7583a4a4a54425238d129a49e49ed131ba40ef1481b9a6f3114f514a9a6a29281411f3c3aa698e9f488435f4e4e2b5c0c792963a4887c4de311b997b3c56cb6ac0d646e638d9aa49475a38b1a8aa4b8540d2666a27beee9134c5750062d6d5ea5aa4469c58df15468ad2c96261dcb73310947098decb1080e547506d9e7345102c01ac4f21694e3b0c8b3bffe0d815405bd9ba6ccf18f4513481c946f71f531863d953c208bab0024069a734f2f497298b96f9ed08e5bca66a6051b4b9b42552e8396edbcdef7c76880000),
(192,3323,0x21b011002a5634053b616669e42a92517334f53888016de1022498bc210047cb750dca6059a83b14b8a696ba9862c925d06ef605925cfa7882b50de2b80996a526ab582a432ba62490a1b68f122dbceba6114c4eb9cc1aa75d92bc9eb522912e4f304e987c8676c4c48ce83b24b19304f25a59f879bd12ecb3491312ec7085252a8f6d1889879e72db569987b10e905d2b315de8e44f35c74166a482a05b5253cb6180976a72f1c988c099acc3449387dd0d34fbea61ed6ec1d4f4fe433392e8375a9c2645d22423ed492db92914cd7a961ca514b4dc552038413466a078b6f505180e520f822195968bd88d203c32a29e5071713d4cf8e15941b90f1382ed41d008054e51f7b25bdf5b6806180b1d151f395dec8c204731c1c665d58c042d40615c26c8cd8c032af18344057550b19e579d88333b73532a90c21ceca86140edf1f41fdccbcf31c5f4d93977cc32fc991f543e8f2e1ddd48e32b21482356f23cf0ebc5c624478c5c4aee3b591dcaf1316ae6d8d8b5e1dee6716bc477364c4c5c37851a8046502b0a0d91ec52b9cd389878972c4e1e261d1a931da2bc3c3c22b8000),
(13,363,0xc258acb5a711ecaf16e6215c5b9abdd1340c56a22b92729dff283c46737b1d606b0b610f2c4712447fc59af0a00000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part35 : PathN TraceStep 7507 s420.trace s432.trace :=
  path_of_check group35 _ _ _ (by decide +kernel)

def group36 := groupData s432 11 [
(192,5381,0xfac3fff782bb8ef06e0dc34f67b3d8ecdc7b1d96c765b407c9e4f27afe4b86d34f67b2da1d16d86cf67b3779f59d6f59d73d9833f06767bcf067e7ebb03c60d7ebb3b5da82e90407d6727aee4f5a6167a19daeced4655dfaabd5f27adeafaf03abeb3ade4f5b11e45cbb72ec4dbb88745b70789595ac0faaeb8428456eb793d7f5b8bcd2e4d8ec769b1da08846c766fa3c7b0da6c763a817a8ebbaceb7add43671cdc7a7b4d96c44ae3a9eb838b458046978cecfc1aece7d919d83422d9a74dd7f5bc9eb03bdb93d675fd5df4160ce4f2445e41f56263975511ddb82227408edb237095b0179ee1b2d8ecf65b20cea7afeaf93d5b99b3d3dae90205b67a5b5d33a32d96cb67b1d9020026f26981d5761d4f2792f3d7679a7634ccd9d4761d6f55d580f5a009e612d7827d9e33f3c13f002f20e4f5bd6f55d503eb793d7757d56e0eb4c7d93d7f53d58c273ebf93d5f262301cc4e8b97447b407303500eadb003b01425d5dd92ed73369b1d9ec762e00a474231b765b0da0675e10cf54f5000b43422dca3afeb393d5f5619d6f5fd5f53d5b13415acf5d760056c370e43ebbb0eaba9eb0275bd7f55d46a69b91ed365b3d3195e5d7f59d5f51d68453d7727a61c608b0e16e2700207d6bd887757d6f57d472438ad7015e1b4a60f351b3d311d0555a42ee2ec0e51b71a6217d32dc9eb393d403967acebbacd47065b05dd0268ee76f4dd706f55d6f5bd4727026b34e7b3d96c9c7a83469d883ac3a78e8ebba8dc9cf06c7536213a8ec3abeb3a87a60d241bcb5c34906f523a16efa1626a00f83091e1c25baeeb7aae48e7f5f5bd7751d6449897469e23ab2069e09b721cfafeb3a8eb8070de6977457cfd9ecb65b4cfdcfb39f71e19de48dcc718fe0c3a3ce00c1eafeb0ffb2353cd80af66a17d9060008c2612da2ef06a11966532371ee0cb2630000),
(192,4423,0x25e350ceed7b01ff16070a29840675446372efb577dbede6ef79bddf6f77fbdde9d3f37785126ff99d5de6f779bcdfef750f16cd5559b566aa6aa8b5f55559b16279a69e620e70bd772eee55ec6cac9c9c7292c83df6aef77fbc3393abccefc320629df6fb7a19677bbcdd96f95ccc9c8bd76f64ddc9bd9190156511b51e731cfc0d6a350a13ea0d085564429a54d9a68c21795ae3cabb7b1f2b2aee45ec9345c1486eeb83ccf0399deef83967beddeaef35772279c852aef37dbde677c06f39a2e4c1cf784c5df6e456f5946bbcdeef77fb9151d0a507f39d58d87b3356e0eff7bb913c5ccb0acfb67b8deeff5757727587db6f351987845f19e8a6c6ccf4a6eb8067a9778dd6f85df4eff75bbd5dfefb7d84835866ef81bedeee37c3b08ddefcc39e0733bbdccde75061d1a6c4a94d1e26c589b06f055caee565646495a32b25aed237daa66a9b6c6ef7a73ceaee779b99b4385f2608eb268a9185461ae684656f9a305adc2bc38c6981ded8f7aee536292e3c86d806cc16de8a5379aa2f76de70375be0ed9eef7bbfdf6e77fa98c8aaca733aadd32e68222e468d1b8df6e6033a8cc2d0ab50ae329156c3291416994efb7bbb79d66adcc02750eb1ec7736633d7ce8ffacab3deeef81bbdeef2f9d8dc6aec637f41e68ad631cac46b1518c69395514ab5d401af737f192e83581369c9cac6bd95772c7a2a154380c8c844a6bed1da66da4a54deeedcb5063783cd052d918122de8d0c1206a5254ab6670e1505f783a0a048c368b58000),
(192,3278,0x65277babbc2d46eb7db991c041b18fcb4c44d24285bfbb230cf312210d44384234e6cca16350f0a83f190c2d3c2a8581ef77a36d13b0143d3cee75778275a197814aa7466a98da9f531b9deeff76d83db71bddf70071823fb996085331b9ab19cd4c02a35af1c2300870a7efc3fd6452580c1ef456056a37bbf1691105bedcc8e1c29fc2eff77624b7a3c15caa783bcdf0e882ad4c921c94fe177fba2a1f3649881b87ddcb7fb9df6ff7bb992c015a133641bc7077431c017b192d9e15c0e78542b261cd935ac2703e98f2865add28c3a629b1a84a48239a264a3685b9230f73339d4168113535bdd9b866f591d4c486b396ef99e06eb7fb19a46a3040ec6b7ba6d68ea34af1bb85c70a9e7bedf6ff5777ba0d7b99098cf1ea5e196aeaeff7bb83137311e2dc199a1926181b25ba17d6f499493273a5b0934b709f785a7a5a4d52cfb122ef42118b8f2cd8b7d5fb105ec445eb86a7ef63bdcb87d99c3350063fc587983d40e40c2b9756dc7022378957a61e613f8b31037bb4aef8d934bed188592fcaf72a2c15cdbbc2549586851f532e5355de4f4a447a8600000),
(192,4101,0xb9f0c9c1bde7d31e7ef7b5b44217cd15d91562247890f3d48ed571ac982860d45c9ab3dbb0cadc010d7872889a654395f6f19d50fbe1a17bd77ea20fe61e12c4fd49b569a26d688e24c1dc4d0dd704d8d3752226e6816e706174547a375c6128820f0240d262ec261582ddd965128c650ab931545a0952dc8d3c3084a6662cd457ced6e0e689056a5b118ba7051b8486e0e0052734ea982e63f8b19e6d601d260053205414e60ecb83c613c193cf7f0c2dc5113dd18e995cc20d398597ce365a8602dbb1d13c32590d560760aa9a2ff69c0e371b9be7387c5e7b83c3e3f139be371f8bc4e3f178dcdf0b8dc7e6f87c7e3737c5e0f3bc2e3f19c7998332fdf254cdccc17f32fe6e69dbcbadcdbf9a552dfccc19b9b7c0f7a1ce70f9ce6f9be272385c2e470f8dc5e470f8bcd9633e0f178fc6e271ce98e073a197ca07039be2f37cdf1f87c8e1f0791c5e6f8a21c414f37c1e2512495a4357970cd68210e1fcfb2cd3a56b1a0c424e1c59a63635264422296e88989a630ce0f139ce189bc723882671c6e28886be27179be7383c2e4718463938fc4e073dc3e2f19cb97aecbb99fa48082c3246f1c0e208c6de6f8dc8e17079ce6f8bc40bbc1c5e371b8fc2e272387cdf1c3489cdb87c8703376d66bafeb02ef541fe7e6ee0f2f288e3b97312821641f0787c8170b71b8fc4e08735c501e040b905e09801a47038e5db696c351a20000),
(192,3396,0x7d3a4cb471b86d8880f00fe5d5e738dc4e737099596471655cb986ce1b624aa8a6824c2bcaf2dacd76b335b4f5adebacb9c494d34538cad80e0f147682b56e370b9be31a98dc046edc3e0f3dc51c74f1b8dc01aac6e0f4692ab7a4c3833e65aecccdd6dfe70924a9468480c1e5034e5c7244e20750d80b51c2e30b415f2e370791c2e31a8471b9b1db9723db9931b89ccb84776d289bcdf138cf631d086150e62b6296b82b052c39c4070f89ce060621db89c5e73883032c5b8dc5e27199702ecf1b8bc524ef9990c9063e48a45b89c6e6f8c3cf0e3edc5e27238831a6f74d9567c1e27181f100097616db5a3a41e162a138a02f24e370b89c71d7d2c3399aecdeb321bbb0ca2c8b97308118d638c2c53570a87f2e235a17187dda857177c8b0d5c81696b5e8d66f331119ad310b4474d3a1cea680435019746bb59c60d0a34033044af861eb1cd862b8f7151be71ce0a8419493d4b65f4f14023b2e25ae1899921cbc405b8c4f413c5c332bb16c56e96c4837f8e470833b3719522f639be15679c16b774b88cda195ebb19fd7206c84483280411a5323cb54cd863b8b21a18eb2d0b600dd239de08000),
(192,2943,0x2d846732e1dd2c8e171db6bb7238dc4e0865c42880b56982c7eec76aaae8d09f473dc02528185ca5294c0c6c02b9076470b8d896facd62b6a64440570baf8718e8cc51d575991400478cf39cd72035d4bfd7384068806c9860e6aed05230666a915f4f499038ce5691c8e23ce1a1183471b8c48204b2783cdf2038e5c1e371419208b737c1e4719b5e0e94ac0c62783ce71ce632eb80d539d6dfd607e12aeb272d073c7e7382730c5298f8d8a387ce06e10632024e33c30a6a220c8da1818a9b425444c72382e30d71c9e9e066abb8665312504a5353fadd62007bd7926d71acbfb33aace21d01200207862d8bd91acc754f239ae70626b904f861c7b948e658436606706a54dcd51c5e2b159712936d4f10b88313cf81cf71b8bc3e789f7403a78c2379709ca2c65fa87547079d326e74f0f3728eaaade119b2ac8a948278585c70adc180c083b8870bd509eb9c1b02e749ec0faf845d58ba2e41b0b11961899d4f3e44d8bdc70b9051be39de0ba080000),
(192,3704,0x37181c171aa37d204407a47d97b1c6e38a06a8c89b972e54e6c0ef54056e66b25525d9a40662644b897d78ae6da1cd38d752e38ca09c9c386ad93bacc9f288eaa666e81d1cd0dd305e9ea65dc399aa936eb1d2031c33d6ceab8e2ca597394bc8ec46e389ce091c01770449589cc0d8486014a2752e6c20df13dd5ba5f5916e14f40be9bcae6ccf9417bb1aaa158016f74012354129448731cf0c654a530c1028058b8bcb88c7838fa1d893f9d4d5d62b6af87d3d54865f4440fe4512f1f8427848805c1718052e08a32e388b3daaaa87c4268d686cc641eda06e28b9076e365ff266cdff575df3a31ec6d037f781f06f8de8bf06bbf00b8f8295572182ee02441f0564e2e2ac18aa26546397f060bf5a9593f9f2cb0921248f9238e48a0f9229238a111396392335ad6282c45f9dd2f84411f0169fbb11be28a388fb279dd6895f1843ae291f11048cbbd2e12cd08e62e4ca86db3c953b471c8b4fdc8883628d9653d98e4a7467a518ff27406bfb10b3d30967b12c299a6a27a212d89e89a98427a64a2796884d44d6678e7b1318de52359e796c4b351627967966325e48e98589e144b45324e590a78eb665b45a25a835e531736900b5f38b9e42724b2d8b134935898af2510b05a484c40e932cf38000),
(192,3177,0xc3a64a29a6784ac05c52977285db2533429008230a6337958a279e05d2a0e7b514c73b4ab294bca843b6c5e882345a6c474962d25144a1f15b352ce6b302e32bc6092d7d0bce96bca5c249ec1789092c28b05fbc1288b4258406203021b47ae63725a7ee1b176c586fa3101aeb23a62c3151b465096484665c35e1a67af3847b207406e1bad8a56be8e799508561037e404f6600860757686c4f1bf9dd69a79652fed625b339e30ea502809950d8e2b0392540284493995ce3b12d144e2f633f0814e17e4b494cc861ca12968a0e2c72a0b614a8c9b3ac62e62ccc33c329ae79cb6085c741d1e7fec93d53c61ff32f2812898caaa019aa7008ac8e48b81a349568c15a6985344b2cf4e667c325377623c6cd82c96026f7369cbec032624a1f453f22f9016632aded19b0764664e65452cda5cc9278e125c58fb76451eac53786dcd464290c5f326a950e218e0183cf1042a362a81744f600b8824055207559618d2ac23ed145482ba9dbd9a8cc80bb3162984012b5754e31fb5996c406982b8db529c518ceab06886f475442c8000),
(192,2812,0x50623eba68c2c7d7612a80e4ed54f2c8dd09ab05710a0506659a9330156992a94b86901a9af78341005692c17981828978db23154b232863124ba341ada9470c385549d40c25218934c760b03558bea31e6c61b1f88e90b822951d8ac1781cc050c159a54c17d554ac8160832d0ba0e82288090453184618aeae0742422108642482ac921948d2735d04849c9c9e9049ac93950c45a6ef06381ae9f8044ad6df6e53571448a9a6099112253ea959417742f725bd4dd2b179cf692b0b38e39c8fd1e31bc0ea1f9ec9e917a4a9e611fce798743b23d616f6950a41240ceccb69a584b685ad4be9cb6863aa518ed4b69c795e5b4c3f72daa0aaf1f40cc996a90b43dd8ea0178cc0120fa825b69259eaa175c8f1580b63e405e1f28935c975e9aa4d43d6ea934dd926e9344974a9e6933b7cfec499e01ea915322f148ad4c73756458d11dd22ca0076245aa909a0ba8071106a1298d9d994ba24b002196e3ae46ae0000),
(192,3199,0x1464b39abb9976285b647a6bd6f913be1483c3ef7641c4b5926a9073a3d9346b52e133a49bc4f13d67b1d14930f30524d7dd2422b40b091de1ba821aa43edd46142bc881a37d2910298dc27d8c881c568f5ea90762b0f7511a136aa5c8248c4a38c952e1234269a24c6ec06701cb0c572c58ff65f34971ee39792e148f8c60a47faf25a291ef4e4b3c90a7368f7ce1f271ddf06d56f9d9302b7dac301f687995e58f42cca6af25efc95aa61a88ac59086354191937878e12cb030c8a63c7fa0d44266cf54222ab15509fad611b81c709a2144376f560d84d5048ddeb5cda688923626ca69a496531492814b228386e88e332ba669624446dcd72a8a732606b823114b493492107e9e4072882e4cb1c8423c4b199753140f51822cc93c28e3c124229acbacc239499e5a1aa6cb98525cc30f61b4ca941f7134622de4908d204f49a28a12be529b62fa2381b63bc0523de416d16bc735f9a065c1e9b384655249b0b440b52580184a1c4208b157996ed2c74463c608fbaac54e591391485012c99a2809643cfba88eed4446d48284d4f2b0000),
(192,3275,0x3a889f58b9000cf8d6cb7cf31d4c22846d05918c65395b490bf518a18d41b5920006cc68a67780ff7367ad0cc1724326066ccd1ca1a85ad4a386ce792c42494d2dcbd5387e434e60a0cae2e546519417601972a600da610a248e58029940800a7489c8586974946d0acccd02c5275951f9b8affc694917b953649bc371779335f08e2a75b2dff937c3e3366c1ef89ee49fcafc22c2c22ade58fc17b0cb2b0f30b84e648665c98057726fb338e2f4b3123e329af9ce99ec5345251226c55648e0d7542cd3458a6c12f88aa82e22c4e5400aa26c7355139ba929ae8eb9ae99313be4a6a9e82a967b53599da6dc14514592cf4b53cece0f681caccf54b60ea3b0bc0cfc94d8a2c514554d145339d516677b1d4d9b54084cec525de0e780a885327b432821a0a288f84771aaa98b98a223284628c28dba4dba0db8d938d315819997cf465900f9c0b83df894295070223416def22f9a1201d0bdc8b17b4798069a6cd805b53dd98b1aabdbf30af1391b7c9b41db1f9c7b05e84fcca2b02386506ba651d2172cd38ba5958001515142bab0064aa1879b76b10d586128000),
(192,2807,0x1b2e8b1646005185b368a6819b0268c30ed272f32a40b44c5cc8b62062b1c31988ed2b676e5359a2cd016ce1be94681166639c48c64e0d420442caa5ecc33551844f28c9b64d71194064ca619682858a249c716760c9061c0936adb3c0ad124c6c7b05946eca34689257b518cc2c5c1f7c08096cbc63562449887e9ff011c1084831a42ef3631a0ae499a2df541307d5e613391c4e713eb2c7e8c012a07cd2e394f3d554a2eaa0098dea9afe0bb425617c18b8b51cc3c52b0c283778e0a6cd32d99cb5c960606ac18916671e715002c63618589a3e388eeb2e4a525ce2cee0b03b8601311b69cc09d33e1cc6de86d8609eb9c04204602da7d41f3013d50c4f503b5c9e890a9af1b4e5694b8279c64a4a843a40b5edda3180538f7a00f4d765be2048c1641698b34c1d8a6d7e00540a9aa6b20495182a93a1afc38f17e6b9e14d156b4f66a9c5945f8273b14a2fc6f5702a069180d576ba2b009c2b2a72d0b90000),
(192,2674,0x114583266f388b5018fccb5540523dd68908022c4d8647cd4790beae745d04fd5141129071a2fed525003063f8fb4146c31271850801d64bfe2885e3881d60433622a08d105971a4a47180675c62546b91be46d178c234c699808d122b14b1b82b232d48748b3aa1ab8a7baa036a1dd2a4d594f895db83b021784a62db84c2105505b3b1afc4561165a22f54e4af699212d09a6c541a85f8d44bab513e150c2492c080491c89bd649d40c8055e57cc26dd2bd92ba9aa57804cbdd813413744a2b74a958c85da929711cbc3e02a10f8a221f141d01cb6a221f53fa70fa8c53daada35fac3e22385b14e3a50411633a9ae8738b181e995032c4a3c7b608eed000ac82005db69a5153105c1b0d25b07c4a326154e5c4556036aa5f13625be3f28588b564dbec654011c3e925362eec927542e70c93940878d128d2234b3d2946d8b83ee039332f95a24cc43c11bf793f8000),
(192,3374,0x1258bd9dd7f639287f906f790f8ac893e56a8b53503bb13c17f54b0c158726c92c75622b9a04d0b353db5a72c34304528ce3228d7a0b890971cb239b88681ad83b8cd37b592dfa0b3c68207e6bdaa8099c789da2f91c79af21953386ceb486c1cae6c4a51662df3496dcdb2fb20624577922ac272442c52fb1d73ef0f0aad93705103c9460f3bcdc16c303c92e81df3d506625e14b483244c8714e634e27b46e7670dd06b505249c71223538e69c65c94e846999e024548c0158043548f1a0d33656c3351910d3036938c1993d60496cd5cf847d0ceab54166287463a54ee49b7923319979238b4a5d124504bdf28cb16b521d494658b83ee86f92eef93c03c21e053449c14b1bce770a645350a631ddaf274453bc9e253716f937711443c96a80ff27b439eab3fb791c3ee322f90c8901c46185ccb2233edea2190426fcd6153fbba48be73eab647d0d1068f28e918da48b029bdc9c86d4c6d4b0c534eb484eac03567535b75f992b49b80b5dae2e76052ca5870285d2c7b511d19a2c46d6e15b0c64e8977e18c3128cec0c118b1e830f0e7b931cb98acb0f0cb4ab2af07929fa93b75066530000),
(192,3057,0xba3065c1368cfe246b51a76d2566c96b292a7a96b419f72d02d31ef0f72391722d08e6a06f32dea2d48be8585adb051b0658a6f687c68d2c3d467ea2c61b673624a14f52bed1c68aec451636a4533cb2d66b0b9af32b8a2bb38b74166480ace1c65d121618f6a7c2892c4c225d3700243a0c514c300c6ada4a56d7b804904bb9795dd45ecf44b4b48ba9e11196531002dab172de1be8595eee8b324c4b96d6285aa90326f4cbba6e0135896835b533cd31afa36e9af2c53f2c4e53d10a283cb1460aa4b05b2a87929148be27ea76678ed2d9a4ee7f473aa0fb665c042de2bc324244764727d910b2761ba907a88505e07f0e913cb4822e59ded60b2543b9a5eb8e9289a5651e8272520746562c4a580db6837c4267906730ba7860c9727d651daae44d8b6a80e2751cef3d48160d6afa9742a813c948d13c8a20031521c2269851c4ed4ed58528616a8e65cca1642dcdd25c9f4a205df6e5b189f424ea5bf430992c44bb080b1db60c1f30c1732e4fad40296fac9a9e84c172a1770ba3428000),
(62,981,0x929d46141c7c4c209c4d307380573b0692e4fb1674beaed270fed59e35c188e1bb99841b34dd83c95e46c1a0b3c9fcc6dd37304a3aa3d4ae99330b40e4baf2ac7b116cd2770b5996f5a5d0b43e2f52284ac5657987599a322ac730b9cc3bd51a05704ae115ae9ff5072dd7900bce2d8e0fd68b4d3dcef21727d720000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part36 : PathN TraceStep 33504 s432.trace s443.trace :=
  path_of_check group36 _ _ _ (by decide +kernel)

def prefix37 : List ℕ := [100001,100003,100004,100005,100006,100007,173088,173097,173106]
def scalar37 := prefix37.foldl takeValue s443
def fixed37 : FixedBlock := ⟨1,1,5,82132,199999⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part37 : PathN TraceStep 82141 s443.trace s444.trace := by
  have initialPath := replay_sound s443 prefix37 scalar37 (by decide +kernel)
  have fixed := fixed37.sound scalar37 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed37.finish scalar37).matches s444 = true)] at fixed
  exact path_append initialPath fixed

def group38 := groupData s444 12 [
(36,2066,0x1d132300070f9be3587fabc3a98e1adfbb043fefc6b184c3f8de358601820cf99e358c4fc7e3d1bfbbf38300d86643cdf890d02acf2998323ef3c4808697b5f52419ecfc59a1237ce78903e478d630cfd3fc20e1e77c484f11df230f86b7d7190f2de2435dfb7cd867a8f166c0c011021a05423fa56981843e9f8ba2c0d0de27221a291fd1b48151d9e82a7d6fd013e4f52810c775cca0b90717e58d843c1d140a98eb8fc7a372d4781cbdcb53f9234abdfedd4953d0fc203c3fb4081003593d2f64be53da199c7defed0a6cf21ccb7e364190fb510485247f6620744cecc20abec745824d45f162983c5e89a1a34da8684ffa7146686f17c8a86847f62261990fb310000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part38 : PathN TraceStep 197072 s444.trace s456.trace :=
  path_of_check group38 _ _ _ (by decide +kernel)

def group39 := groupData s456 12 [
(192,5035,0x33642e29b2ab6b6b423d032fcde3071848466d8d1aa8f19f37f604c13222042487f4f3661a115a51febf0d3fd9f7a1087fb9b184cfab24e6843fd98c37d7c4c8d0ccc93ebb8337fd1330c00a1f9d01c7347083e1027fcd820610fa5a3a26003e880958e13b22806fa5e59f67fb129a191fd1846ff73eb04fe56f33e6628fa9e50278ecc09b6f1db706c0be3f318151a43dcd0c54267e4487d4830c87a5b411f1b5a49e8ed4062e726bdad8ddcf8d86688c46137d0da53ad17d4a2b099e0a3023110d84df416a729d7c77f9b3faef94204375f907d6f4214d44e1595dde535a3dd6c6aff1ed8049cd4d8effd4791fa3603b74d3551553493fcf32a061def9503151849e8590f95801009d2045592cc9fe7581af2eee1f64a86b2299c26ee89074e0e2c8a50d8d39cd3d030368c185982273a28853a2ca661aaf40c060328778c2d7ff5f6421e95871fbbfb8c1e9398c182fe75fc183309febceeddc4bb878d8b8b731b0f12ee2dcc5bb89878d7317171b0cabf3002513857592e3c7dd9b792f2afceb355ab24cfb4c9fc84aad576eccf76b1bd2bd16fb5c08d23fb6c4f4d0a69b35127d9606b37b03d1c999fa607672b55fc11acbd9a0a6ab34bd0430e8df929d9b55340403c2a3464659e9a539957e642b0499a4b151d1ae202e1a26bd0b07b2c3ccf4c1ecb10862814048098500d327d71eb5e47a7a7bcc65386aadd28c24f597598f21d3413cbc34ee29d945565a63b1748b56697484005b409b21d9ab16d30ba5555b40ba565db808f48694bd2d6b1a03a694bd2eca2d554e0e159a1c658d55aed6a65708c0f3470843d4e311e879267a594cdfd35619ea2a14cdf63ccbcaac864dd3459e56271878e6def8c29c073b9e2d991648000),
(155,3854,0xcb3d30033253b65f6f53c57f7df618d26d5ff76d3ddefa1f09c3def8f0180f3ee7a8dc5df13fe8cf99ac6f834860150806183081601a6c3001a1d5ee602af9be0bbecc22301d107022801040428d3c0a6c36a34d19892d7aac9e14ce49e78d4491c91471137ce1ab22aeb7d569fc7549538008a0e377f445d04134b34b09a1293fcd9a1cbb3b75f78604f3d3066de8546c21fa8190cf0c9ec4f2bbc89cea788bcfb3fd1a59fda2fb48fbe30c9a89e911cda6f7b5f45d435176a785c9fac19267039e7a2678f28c8635760c90c9440b4060d7461c9ed24f3ad7b3a4b6d6fad5249bdeb53305813d665c76d7641cb8edaec81363b5f67d1c6c8fa1b06fe2a1a6bededa7b3c61f4325455ec9acf4122b10e99bebf5c6c3530c770da17910039ffc28634d4311e12a9ab1f5bf2821b95ad46b549ff1040180093e380327148fe480cc8b95664f1f19d9b5df12c479b961bc54de4535add591b90c017cae0f098d87d642670f77100f07184bb4004cad5402b0059a88d789139df272b7322b268564eca1e9bb16ba1a34aebe884145d86a0605f0f0055f21e98f12558d7d09986a56f8c14eae202d67feb301609ff1c0787d14f131064e031be25ebf2a26789800d4abcf321e24f5404a320275846062850a3c8a6868004369ce6ac94bb506a5e90861028000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part39 : PathN TraceStep 82234 s456.trace s468.trace :=
  path_of_check group39 _ _ _ (by decide +kernel)

def group40 := groupData s468 12 [
(192,3405,0xe81713c46c2ea35a84ce34e71c70dd67481a7b3d9ec76456c89fc10756e767b3d33b33e001a9a5b33ba367a4616d69dcc4b970938a5a2dded16cb52176382db2d4269e0b675e4a31ae62b4258491c97b3124659907a5839071e046578785875d7895bd140d960c868b362421099a0a5312e6354c0172566362dc0c3080cdd68c30c866cf1aa3d4ec7731718d4f5d40c871d8618542b3938b7319e7132b4b33f4bbad9e11060f83af08800f9805ad09a0ad0d862e35c343219b1d893ae00828c6c5b83300d79d46f3b206cf089d1c70b45d2c5b2c69825834d89241a6979838179a994e860d0c300ac0c367c1b836ea68f75a6e9889060ec1d4ebd86e5c0d02d7618eca0c4c0461589ae1563ac6bf8d48ebc322d0c4d7170e9b408ab8bc2e6570385b4ae00b3e11f3af634a3af42e8b8981d6b8b86382e6b67851425c063a0632e2d2e8b9bd014ae270b827a86351ad416c762816e680d9e00e01b80b3ff5c49f62784720c8b4d682109232d7407f7c9c6c723c45f214c0862ab1d8e06776f8c86237c1b02b7e43c387a162231093090e0161da8646160b56077320229538194b0662e49d70d41193a118000),
(192,5182,0x15d13008684d04817688e322e3ca263ca5a7fdcd43a218748647485941207c0f7018cae51920821038c699cd1a051bc3c2020328076bbf01865e5f358d52544351dec064e2877c17ed57a900bc8818adb56b08bd81e3e3614ff122f8427013befcacf2e66666673ffe0df4ca8753e9ce1d68301dbe8a7b53606183064ffda07b269db2c36160c09345304cd7a0532957f742fc83462933f8856310b5f4bff8469f77cd05fcce67f046ff04877e63f7229ab27ed01b5e8a8c1d126fb1d64e601933cfa90ef32060e2f1b1a4c946a2516afbed635a6224fe77b2d6487f2f41bf0fa55fcdc09fcd668f8dd2b44a36ddf1550635030ebde925814c9830896cf8bc26b2f05f8fbd31a80b6f9deddf1b7d271c798e59bf235e0da13eb30e790d018cede56b5cd24ef246a90f7a771db5dc76e9f7c70f5aa6c17339b593fcc48647ef0224f32f0ad09b4bfcbc8847ef5ac3d45634957f02569b8353ca854cda1578c843d06b5a4d6fbce38f4195405808db77d177eef7a6e508e0085cf4be546bcb5fc8fafb440861434cfea8f9020c011815c681c2e32061a8c68020031ca5883b810d9c8867758e01a644bd314ee81c80cb17181651beef40b53ce7af183e5768643c8b20238a22678f0d731451bb4e3f74e162dbc2c5aedbd631634e2e15bc5c2aeb39f830f0abc3b5895e1d784578c4b45958664bec0b47e98b3511a5366ab34d5648d4a1dc01cbec76ba9b4daf2fa5b5d9ea6d769b5d972db22c72ea6cf6ba5cbed769a9b5d8f2fb0e58eb8da699632e5b67a9cb6a17dc9b0daedb61b52d9272fb3d9ed4c55b40b0b646369da6d74f6a5b14798da5a0a59684c42e96d0ccad905fd7b4d4e5b61b5d9ecf973032daec36db5d81a4c6a72c6432e5b4f69b5d9987c5cb96d14bbb1fbc060000),
(192,3523,0x7f573ece7ab41844746896c4d4fa6a20946a50e4b62dfb55004488c747ccbf314fa5a2052331f7cbff493f92e857853e01de5fdc1ccb13db9ec534d34554582b8fe275f44abfda770db111ffa10f2e7c80c63ea119c6317d70f5b168fd11438384754f6e87bc9bbe6e6f6468b060c8a1dc84e66eddf7bcc2f3efef734c2e01e86e948bb077beb77efa7a02793fa069bda47e41822e945d77deef010fbc3dd88ac7f318785880c49de00eac63f7dc80bcfbc38fa14a106f805efbef54c1353e937d147cda8fe806752990e3dfacec6b8deb5610f7c51f7d746b3aab52d02cf0e660e9471c48f64a968830f5e3fcc7703dc47fe6d21e5cc75911c57759cca47e91f669f2a106f72fdf0ca9d6f084cbfd364527300ff4702b4ee7632f47dc613c2fb782cfbfbed532c870d83a385f5ec55fec3d54c6c04c1cbe36943a60d6b86e7e8802845f142df7c7c58b47e90e1d9bc872debde030a8d0437e7fbe836758b55709de7fd01f764c8c27efb8af68f9b42d8b58b235992752440bc1d8ed34441422ef619df0c28235678c245fe7aaad080cc271f1bbda80bedfc4018ce7c6535f4d72033199f89a6ab1b119b117a72185fa6f53903650f14238000),
(23,453,0xef8e62a71217b78dbd7e16e089a47fe75acf47bcafbe77c3d66f354f840cc2edf19bd8ea6c700f19af8cdea5706267e968e7bd38c8bbb1fc00000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part40 : PathN TraceStep 67449 s468.trace s480.trace :=
  path_of_check group40 _ _ _ (by decide +kernel)

def group41 := groupData s480 12 [
(192,4413,0xfb0793f90105c0860050c6996a789e66bfa5f2c35a8a49dd883228e123b76415592b2a4e7f3e9aac91a943c500397da6a72db0daecf6659f436bb1daec36db5d86d797d2d4e5b5367cb6cf5396d3da6d4b19ec397d8ed753685f1d79ed769b5d972db22c726a6cf6ba5cbed4b649cbec3963ab4ed34f962d8b750bab6c36bb6d855fcecf67b53096d0d02d9043a769b5d3da96c519f769682965a1310ba5b40fb3b2daec58160303ef4b333b5da6a1935b1a4458239f3949f069d89e879d49dc96d17a49cc9742bd64e2033d35b9a7bab35710b5675a35dd5cfedd3ab39945456560afae9a69b13db9ec167d0a0a96935b4957dc5c3690f303900df46943b3511a70ba4b789082ba786f32f1002ed1acbd207768640a77be0c700b019d2615d719125a0866ff1031b915a71c6f26796013c4bbf7468fdb2f3e0a839a40471c95ac1ceb356b51db806174e6fc8c2a7694b94653a9e6f32878f019f98863ed29328e1be1caf10978755fea433ea4e1a6f0e3e72579ec8abfff5c1513f9c0e48a38533b43f4932ae94739ad9d4a3b51b63ffa3f8c9a1b54749776120241ff9bfec04f168be2074c39353a7ea4d5576ad36cc8fcb80be23b7e91ddb61553e95e5dcf8b85da5bc6872f3d07ad5152b75267fc919c33f7b78e019da641c23a0d57f1e39e1c3a71b42633fef03078701f960d47c71932a9b9e150ede34405c8600ed337ed3d0b677ef2f41017a5137d71ee4f63a42afb88f49409d25bfbaec051fdf9d7438c737cf150dd10000),
(192,5948,0x4f201e880ae1733978c17036b02055bf06de2c066001f1fb8c4067e826a9d24da01f496cfd1ede70d3c475fd9db2b773ff9a9e72dbbced48c1fd370e443c06821e5a00036fde8c2723d51a1b8cc7f98ae081a6537c5e85fe67ef318d363109beb9a1432a9040ede0f54d0268a28ec4af704fb08a109df2cf142484b084534239a29668e68e0597e51a0e58a48a89a3922089465ff212ac7083e584f148650cd327f235111a4cf54643c720061cc73506766584811880d33c257c211d1c02d289e63c9c80087fcb518d6bdb139a51c0e62a2b5159117992143d43456b2589cf6bc5b0584669b36238849d98e258849d4c284cff9453caf9c5099c80b93430ca35a184831cfd3b503dc2436f60d69ea4abea7c6a50543bf9e3a7dbce6f94c57fb4b6d3560f91c0698183d71d5eeec05ff218639815f378e7f803c7e1096eb3a8001a29a4c48ea4f7c64ddd723da3410dfa1c1b499644de64308e3d754f4cf3d744ce737d1b53d354f6699ea2af44328aa9a0c6e2b56669e8aacd8b3352f5a2a8ac4c855455398d6b554f29d3aa7b1b48d0abcfc088d05c49135ee266f21dfbb439db732f6a53b8111b0653499fce59eab53d0698a83415b2e33c23348ceaa279acda004a864ea872528a66a4695a7b40e53515cf399bba899599eaa673105d4d4feba228b91cd278741fa62081707a43410e750d4962f6ddf1801980c284de3f4ccfb942008860dcc6fc1c08659dfb3269f35de99d308876fd272145cfa9b01861937a4033f37475b834706bb3b475d83016a73f3b3ce8fec2fe76bb5f7f3f3f3afebefebf3f5d9d9faec1a397afcfc19f9fae2d1d369c1f06c6f8e0d28ba10ccebfa382b367465835da39dae2d67add1cdcfd7679958d7e5874cb3f3b5d9faf0c796767e7dfd7b2d6bc07190ea6aebc7c7180f02f4ae0f73e36b4b1b49f88f57ab54b1e347b555cae735236a0cc5358c41db7213d0a5442c86a3820c95a54a98d9a5355bb55867c81ebb5ba2d2e59e230299c1a3833b433b3f3743373cb3383475c5d982d208d1d68000),
(192,4177,0x12e9ccd1c0229adcc6c89235c3aa97e2c420a15d48634ed2f46c68d7520cebd0900c3b2a5a85aca49f69311e53204e90abda64a6a56f006d8c0c1f0e09aed610181a86b8e37be37c23191e9a98d62315ab099d2621da6802b1017a4b8768407984ce9255da569b9748dcbe94155ab56ad8e5f6f20000c93a6159b5ab5856a941e9249da551a82874924edaa99168e90674925ed2aba1f6b93a846535d387512f490ad78635eab9e15ab5baabb25fe51199a0ad67bc42dfc4874c1b4ec4a5b80bd2513b4ba34ad0e9289da5d0cc5d2b807d2527b4bc99eb7a660067c6af3856adb59e0274918ed2901761194e59e892f4922ed2a468b371b637b8ac9a458bd6b9158a2ad689cc5bd71354a4572688cc4dd5151a50a6469639966f5916ed3014b4e3a874b409a843aae7695bac1f214de6a7c1e038c879009fde734b2871a5a4df1421dc6cdcc32f101191305e6cf1a22f126dcfe44888464724ff71ed324dc2f29a79e14979ea4279679ec4289ec4b35108534c2162585256fddcf3d3251216b1b4c25b058cda2696c4f442c4f3ca58693ce48934f0967aa05c242c650bf33513041e42b0b1cd0b709a39ca6581762102d65e112709e23b2a40301044b62fa975cf6d27ef9f0520c0b42154ed6282eb9aec888178cc415f96f9773827808c4ed2feee3622b0eef9adf163d333aa043c784646f46be27137c4807c60f04e50f6a883667a911ecb3180ca3b8000),
(116,3058,0x15a9fbc9e7a4e4e4bc22e865a63c001d5587a9768eed1c0f1eee3d3fbc2edd0ae7d3d1f4ccf22010fb213e3ba78ec133eb81f4a7c9c5d6645cbd772f1f26ee4e4e45ccbbb76f63e464e4e3dec9c7c4cdc3bd8e5e79d8f7b2aee4e2e662e4ddca2b8ec3cdc4c7c92ce776ee5dcc8c9333ea63e5ddbd7323598b9391957722ee55ec9bb771ef5dca337c974b5c9772326e5ecac8c72b70655eb9939174b9a4ba1e56507ff1ddbb9378b66b905dd8e204c5c5171647bca2d25d12f848a00a9e185774d09577df45c34fbfa2cc34b60ef0d29b8d84f34adb8670f480d86ede4873cb3538343c4a6fe893aa7048f55cb337b8a2c357fb54568128749f3fc14587d1f7345182736fc336a236cf9bff132272bb7e8723fdcc0049f5822426a099f5805f129dfa24f6a0f136bb7033fc2d727bfa2b40c42fdb8d7dfb8a32203be8c4978576f455832bbda6df602193bd6dcf280619bb59209a795da88bed6290eb7d5019d2894e1518587e1d42a6068ff3d3d4e9224c13935111ac477df6393899f580000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part41 : PathN TraceStep 33395 s480.trace s492.trace :=
  path_of_check group41 _ _ _ (by decide +kernel)

def group42 := groupData s492 12 [
(192,5357,0xf560504406102e034341704460075feb086a793e1e31637743e3e65c3430a1a0399719705c30c53060ece470ee80460018a6332dcb82bc6ff04c066477bc9726f30b0bea6455ed1ac631588c21ec021ba0d92289cf836223f580327ae89a9a69a2d4f4d53d9a67aa7b657f1d33957df056422842398ad940a349cebce481048df3f42484229e058891965f741442f71ab2b251a994ccab484218ca7d02cbf28032d599a7a2ab362ccd4db9ec534554554d13d55a4f2a08a46c1d144d83dcd20e471a222b11ac546a372939af362b510c91fdb369b1c886279c8859de385e3744f267b3151b18f2bc043d8802d553cacfea9686db628a88d27a68ad2b30caad4f40bc2a0bc309501219252dc214784f3a6ae58ab580a9e9eec5e639f13d336a31f1c5144f89b2269f6d438a28df1bdc5ca6dd4fdac4544730da27c8c4fd1357e0ded5cbabfe36a315111859de3c2a6a667dc02e5e4029c7585e9b66c65780b2fc900766d4f50baaa9adf9589edd330d3ed5513cd418d92b9e7d43273b33d54cf6986b1350f162f014dcc99ff22f18b23b5e42cbf63fe97bd448d21ea5979882f197a8655e9530f6d9b7d2313ebc7a83602cf2143cfb07e2aeee2e4e2e362dcc839a2e5d3ede8635cc8c3c4caaf20a74c6b98d8f9172bbd878cf024b2902408161b2533274796bcbaeeddc7c6bb70b57ee183ba16f4e4579589879171e582d5b1722e62d64ed72ee363e0ade9325908cdb9164a645c0c0cdb95eaee64639a5665b542d5fb14d634b499e9d8d3c5a8466a708286d3ef25cf7618a8c24f4cc77e25981c76a239a0735a592595c24a96a1d329a5921290e8a32bf9242b091c658c8547f130ce3585845d758ae2434c79c47a5f50deb0b34b372b8045ceb1f6448664972c8298a71378840522259a9ea450c52056ed09a390c251f1a990e1ceb88000),
(192,4441,0x33aa70bf124e7485a5189e60245ac32dcbfc8fba1c30647e9d970dc1b6649e9580f9d75fba1bda4b57ed9afc0a310c5da851ccb2fc3b159cf127cc559965f89604ed307f0dec332d5fb2689aa709b62740a1e798e3e764e7345102c2809fa930c09b3a6c09b35caf069022a0600454114f6f46c0dd422b151637df3d1892afb58895f4d5666bec44473077996afd535676e588a1a997dbfa1b86f784e78a2523738a3316a27ba2547f338006082137d1310f55116628a4a64286f625cf04ccc0cd0a37045468851ebe6f4bfb0acfae9bc5bfc181e1344ee418b954c05ee6babc37e2666ff6d793fba1fd52e7b780f81d42fc8cc53069fd6e011c7f5a7ef4fe35357cb9044801bbdf6b10c26a7f7683bdfaac9861b013660664a809feb423030c1852b1675b0a6561394c8668656911e54e69630cbd1bbe9d1f3003228e983c3e51855491d44dd8a8b125a36caf52c4b2165fa517188ac6127c2004914f15353d64ab1c20f9468ea433ccb19c524544d1bcaed70086661857e00c052280667424a1eba723d4887e960d4f03afdf00c922961437c3ccc257eade110aa6923df451160152c62d02a59145899728a92ea79aca114f2be87c28c45958a067a2563cfd37bdb99b18849e3027b56358a87315b26b18e52fed6158d039d2a55f643ccd3ab701f16e33e32afb7b9f9962691f8d0062fd4fcdbf4fa055f6cefe46c46221a2234e90b254772d8295d34ecb398c6d000d4535e524cd0ca43159056d2615dae31cfa412668df69cdbf30410000),
(74,2078,0x1cb7830d1849e2c05a02753990e96f7fda55f29430d8c39caf625432d9cf9a946aa020db538b2faab81eebabba37cbefdf5cf49b5c6362a234dd14e37353bc12103bf46e7f770f9f4bbfbb13e9238ee00c5ffa30bf0b09fe36b53612a6d0430f43abc6f634a3442a7fe92e186fdb2471349ac47ff6987fae26856034506da4f5b8fc9c0d1ad45568bfd6d3630b191874e4c2a94db365517f99730a15af2be32e3a15b4343881889aebf5b23034b02a197854631585750d158150b6a8185dd8ffb62a36ae564d2ca6895a412c12bd3f0d1e186298add1083056e68adc46b7d0299e5a3e9d2c9595fdf6ae79170faf2ab1fea6309c800ca7a15f8d8c32e046808711b911018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part42 : PathN TraceStep 26895 s492.trace s504.trace :=
  path_of_check group42 _ _ _ (by decide +kernel)

def group43 := groupData s504 12 [
(192,5336,0x7fb575c5d76a7c28d4ef1a3423806b4de1c3ba1ed803002de17150d1af60406e303519703854030280ac7b1e770c341b4c32e18bc418f003823418793d97823cfd9031c6474b8fba0c0c33fe7229a1bc225602b50071b39705c6065e30aa1e9c10c9b981ca11c6795e6822c4ab018a9d482cf0183a8ceab22238cfeb367c8d6dffe1fece68e52020d0ae1e5e17d10c6195b4343881888d0aa9181a58150c2bc6c9585750cb0af590b6a8f29b5a5710cb9c469636ec91091c0d044b22e6118a68393ad6b188a18552997362a914c3daa5dd8f021503689bb1f40c8d4a1f724304109bffc1c66618019b01d29299987bfa3690cc02b4a0b23e3cb885895793c277f5c31ecefd41c82dad77763903c06857ab8253789015b64191237d7d1ff72ff7db7a0bc1425401bd512b2c95e88651011b5590a865b5b2a3d47066dab176a4611e1e606fadbaa41ba8d5b31780356d0a512368650a296e866e3106ccf576d9b6d43514228566348d0ba6b0d3430db34b1c074d933ba005331322213246d60374ed184a2185662f1b53c5669f02ce369d1d9010d2618d578029d98930315250c5854a5eb32e3f89d9dff9039bf50d80938a0f7dbadd6f375bddc6fb79bedbeef79bbde16f5eeb75bfdc6eb75bede1dbe7733bddceff73bfe637bbcddef76e56137bb8ddee8ee9dd6ef705c9945bd0ae398df8453bde6776635b75badc6fcce745e2aa689eaa09bc4a90d586820391c777171b16e635cb97710e61d95ae625db87717be8ddc5b98a591b144d3c183430676860c19d8346f95cb7c98347068e5957b60ddd6e8443a1badd6f77fbadc6ef7bccefb75b8d5e677dbce6003fdfa83609b8de99f7910c3cbbee675771badf733bdddee375bfdefda2164b78dba0b5bd94d3629a2917ccaf1b4810bb3a3833855e33b00abce9e5e88a81d85d8000),
(192,3648,0x6dbfa255f2ef3a690a5580a81040c78c34e614b22c8d206d96501eecb452003adb80ffb552e4b78b752640de7af73325757c040d9ccb98bd97603ae87016fecae3a4aea621646891e698307f25c1245146f8e2889fc20cecba1fb552788b848acb109669671a3c2a96a2161f4c03ecbb3fbbd5e11bd2820a838704a99d96e3f7809d2f14d54553b8cfceb61a1b0e6e81b18c4286fda6f691f3687d27dfa7f71f8e02765e7fee61ad2b906f6070120d9d8065c57f7882e9471d1ffbaf6539f70c7a6a7aec89fc17184fd84b44af6f74030871c18ce0443eea2364b974e751e140fa5ae162526f0c33ee1edfb3a5eb539679a144c1ce11bd27cda7e572a1d2cb1669a67a593a4e90e0a1f013f1560d18c61b0d0e6ccca1be09d9197f76a5d9a8d78fdf019d9761f77a5d9c98973b237874f17180d2a1b4c6bc8b98bd91b2cad03255960ae01f65ff7ef14c9bc6d6f70997117dea1c75aa4269e59a86ee11f486dd0f3ad90a6cd363038137a436e879d3c42b212ab0de221c0123b2cb322c8d369ddd4a176c9eed1330e30f1d96f06a70e05e761211cd5af1ab847a2e307394e929d0fdc40ef65438bc28f92a701a444b60166027646c7ddea7089d27314ec06eb670bb73b2280154068000),
(192,4472,0x765e47ef12c87a37938a6c8b9ce033a9ae766043ef356f1d4188c6212711c98b73b2ed1ace8782f6fe0a2f08de94355e20b22af9671f76a0d9d805b8abeed0c7a4bacf659b5fee1be925f9bac6ffda2190426eb93e0dcd8e0d3d1d0d3d0d9e768e89cf3a1b3d12d46c744b196cf433b67a05a5b33172d1d3c1b1d109cafe3d88fafaee4f65caec0933ddeaa9efd5c79ce075fd8f614550317bbc4d66844e3427ad473d1d4f2ac744d23d0ee87f50c21a219d8765d73d2257bb8afb788b4f10675fd891ebc1f5dd950333b9e51b442933214c72bad653a5feda4c6c3c4c32df3ecf8b2c249ecfadebc24846f5039eca59981d8769d8724cfb40c761d6b40832a30f1186299eb7819ccc87d45fbb201c9ecc5c3c5a3d49e2dcecb36da591601f63caec3ac327b2944d7ae71e25d234eea359c02765d8729ab93dd036cee9d1f67481d1e60f95d8767d5197e5db724d864cd01175dd8764da16a1d5a6af4e6ad46bbab1f61d8762d9ce6f4c4af16e5342ea32cec875000775d75339b61d78b8c339cc45d5767d872a8ef6e4f2bb0ec99dec31712b677970b9ebaa57b477193d3c0c22751a47651d87303376448623649d6761caec411b56e7435643bbb748e367adec3954c0ec6d456c0ada88b1b83a867247c86cda430db36196c75bd9d33696761d6d65a10fa8c13b2ab19f22b6f02935e262d308b6362d7863081e5d75e69e604e2d78973f11794fa7dddcce6c227505deca2d671dcb9d90f436dae0b12d05387938bdfbdeb99253dccf61caec9c038000),
(192,5288,0x6cdc772d75c3a617299ecbb1eb683dea04fd94807f4231ea31bb5b7bb8c6b4110c6afa51509c8dbda53beaf219448855292221a20c5a7b0ecbadbb0f8ec7b0a85a4c249ce16b2bc66c6353a6e24e4664247d413bb29e9079ddde599500769d85e5a166f61d87685aa963f695f3329c0d6ec9cc22b541aaf5e939da8753d080ad603ba1595e39c3549c0a2bc7394a74d80ecbb06d627390fa6d0bb2ba0c0e3b2ec1e7a1e64fc96316bec3625b177df8eaf127a9facc7797d7d6a8637fcd3dad203fc6475f9600d1ae0e058e89847b307aa0d343c061402ebfb23d4173ef286bcda6111a0de1e6e65c301c031c7c800d12b0190f2e02061a1d658371ef3688d7d16603032d92e2720b6dd3e90c7a80f34acf7068f06f5087205e86dc67cf21c0c00a89126a310c3e59158ea3e7d89784f1757aa1f5b30d847501dbf6bd9f6bdaf69dc767d9771daf6ddbf2bb6ed3b3ed7b7edbb2eda06d479cc73fa8d6a350a0f69d54d24cb219e17b1ed3b6ed0298ed79457f9dd9f69db72bb4edbb8ec3c2a1f137dc6df70389ababc4e16af135781c2d52c6de26f388e3c9bd772872bc191957722ee4e464e3e4962c17b6ec82e79dd9f71dc72b95dc76fd9f6bcaf0bd8771db769caed912b30b84570b93abc2e005c5c22d69dc19a1a13801e54699931511c2f653342ba1abc7918f9177232b232322ee55d47d65a389c001e0216ae845f5e0342168012cb72bb5ecfb77a8dbb8ecfb5ed004351a437b4c2fcb94572fa7b4ec7c297cbb8be6726a534d42fb08de92c425b9dc4aebc4b657db5d78b6b170f0b0eb3ab2a6d5907420868cfb8ecbb3ee3b4ed465a2133e57f93d67a1f96b3226d0181f576ad7e1118ff2e504176a501813891b63b1daf70233866fb750e58492c268cad9c25921081dda6392272e3de17d8bd8c04eae8000),
(192,3359,0xbc0d7326a5d44e930e03bb3c4f4bf1f00032e3c818319f0ac6019655ccac9c73b200f30d86dca033ccef5b10869dc43b3ce7a4f029671cee2daaee5456d81e69af16cd357205e5a13483f30c3105019e66c030580cf335f0598718f362f2b205e9630bbdaf5cc9c91eaa2e0ad2b2b7895e1e16a6a96aa946f986d8e425e2c09aa9c4d66709e66e002e6234dd0ab250885c1544294d217ccdf415e10fcc3a068f1a8c1bab6e8dc14948a7672451def320033301c11d9f1a2799b9095401e619e349228dc22b76e5a5900c3a84a80cf337c125970c932210c5dc7052b64ddcbc621fad7b191be60d0d4e350687aa1ed44b8ecb4525c3d0e4e495464795caabb74ec0bbcc36cd3af240319273bae6e4f27332326f36fb3918d79a87b72ee5ec7bb7b1d0fccc0446b279d366c5db6c6a188d54288c5b430f807ce3f1b91074ac80dcc7683cb3c7c8bd732b285f75234873bcdb72f171a3c254038b68bb4576c78697331e9e96f2cf12a9c6bd9033680ce71eec24f25615111558a4f941f38eb6d9a1c1b770bd48fc9355ccba11be618a05f8947da97b28ae583a7f5e71aed7a80ce7180d9e8000),
(136,2901,0xceb35622888a468825e76dac5c8b88439544153a5db730b0eab566e1d6447bbfe4b58a4f6d75dab3539804637a1338bb90dc139c64237ccf1838780ce7774d9940673b6c6c1a5e29ae5666afa1ced61b046c653342912f658ae5660aa1c1ba3185c11b98c463e4b988c22799e28637019cedc1b09871e8d8b8ae3a1a1f044b25e76f4d498039d9db627c1ea806191d907ced0d84d52a4a6226bd796d5566088d6b5e8f439dc9920273b57623c21f986a0cae02f3b19629c01cec65adf089e66be58988dbb80800e3513451ac19152b8228a11be661003c8a2c3352719a218201f3b776c07c6a186c0c25430c339f4a9468e3ca32ba3757d50a300195f36d23087e6090543ece52947b9a42063bd52b917617fbd3558bc337bb634da80e4292eff2b6ffe661845bf9d92e012f071b4c333cb3fc01e92fbdd3a1d1287053547980d3afa67a1b29b96fbdcb6ea7f5180ee98695fa06005be7a86acbc6a023b9d75878f001abb8dac0a06a06a0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part43 : PathN TraceStep 20255 s504.trace s516.trace :=
  path_of_check group43 _ _ _ (by decide +kernel)

def group44 := groupData s516 12 [
(192,4145,0xe427f792773fbb3c10437cfd026fa90ac54546ab11ac79cfc451a153e8829b51e064c56b50c077e607abe8006bdb1c52360e8a4483dcf6ce93b4b3f4a09244e83648a36be0d8e0d89f13611b605a3e24030814465ace7c6f0825d141e7ece6c1e5e32787b8d13ce78e22a54a085a3fff0c73d97ef809ccf616cd582d85216cd0495d5349328a467fe86a18323f621a6866d3332cd2d1f61e947445d16a79236fa66773f382fc16a81e6a01a038e9fd50ee4d58a615a86986727b9000e65c1a19f5de012b0d43ba18a152067adea80684de75de79580c34238f709e00353770f08204d0ba98f469c59d378d43cc324779180d9d9e99adec0c69d61e619ea0232ad7a83025d40657b30006836c4517f167df914d9864234d39a3ba78a5c5fe09f563a4b8d58afb502d6c6a35047cd2047c0d938cd4de0af534ad1ce2dc1f8011406aad2ca6493c58f00211a4e0ccb017ad1c2b4201769d400c514f616a36b3a882380c6a9b0e854e425f322c4e33d98550c79a4ebc72c7ef4ff09ba910a606d6c0524d6b006dcb01b5a29221301f4470f65bc2f56ab49a7d802f903d8d9efcfce4e642472dfcebf9f833f5dadced6e767067a41e807991de8ef879c2ccf9e1de96577a5611853055c4ace6b81cd70787cd70783c32d6d0be8879f1e6879b0aa7ce8ef1d732cbcd996800c177256085971990c3c18241fa2102bcc178100815e7440debc84f465e8000),
(192,3699,0x1dcaf3c60af3060b35303fab74edd759322be68c563184d685f423ce848bcf8486aa12340af36767128e0735c3d5e170783c0e116b353e16af0f9a3a6383c12d78de71c91c248e68e48a589a56bce9a42f3f84109ae019378e9ba541b579a019852c23ba9bb6b0e556b5a457d27c7e471b8dc7e39d3928e1f079a34b8e0f04afd1e69c2fe76760c1a1add760cec19cace1ee601c0e3bf9faec1aecfbf9c57b6b80f478602296d9e0a58a4972d65c06456694aef70d632f541860ac997b3934f91c7e3159a209aed2e43442d74ebb6c57024dc19c06b332f3547e92441716817a9e1c1bd44bd6c4de0a635fde9ebcfbc5c32b658d2e1add0c18338786e5d6e85fcedc1bdaf7923f50f15c1dcce81ffb83c907e819a59adb35669c3c28c3a78dc6e4530e869b6315d2c06c33d8eada22ee65a9c7d0b7257271c4e52c807a031c591a9b8299ef879932a18cbb15fc3ce069c41d705e651511c6e1ae215f442ec8679da1270381973107537852d6681c1dce67a0f134514257cb08a29a307e7da0302f2f378cf85dc4265a30cef8ed0930abb746e171dfaf34efde9d8762f0f930242109891cace06c7259b92fe86b73f0f5b2a7c1d8cdc687b19b59e72c55074a0422481e859e43a813b3b813b88f8698000),
(192,2741,0x6c369e2724acdaa568734ea86a53566c98e96d59720e917cd8bed40a2cec40c4867a06b43169bffde26416a1c6426ad7607bd0c66e39e10e397a176045b6ea07b88e2c062d8a02db88079784c38e66c13c6d1d8b063c576de3a3bc0134338025e80c762b40791f988006c39bae70008617a6d128af11540adb18f69fe2c0600bb34d8c6ea444a3196ec642805a6b2b7eb5e60aed0cd77869ea7e28074f71b089906089b356458902b0e9a2cbbec414afe0343846b59538557040d4f63998aa4516a69a34c59c4f631010db361501b320e7e181e2486762a700e836c6a2bceb4a312eda18a96863a3a18cb8d718ec63574ee1ebb1a605b6f46e7cd88a706693e61a613e65e85d86e2b0f7a6ab81cb43331aeb5e7dedf09e0cc97330119d87a1b5e166c1778e826efb1a2c063a1ce243d8656c0886ed956956c5fc34da714a819ec0daa946ea94e92d987b496ca7396cc51015b279bb1958000),
(192,3076,0x2012358977cde6f0a033f8c6f6336871b831c41dc34e981d69707e6b1a016d68c35e5c0924367220489283d8c8d8ccad0d4a661867986616554e06c7099b8f5b9daecec3bb6c4aa31b0bab45dc2fc3803056bb031819e233863967333ef99c7705d2322faf17e031c5fa3694331e362ec6ec1b28fa95a44e782d2246d2ca489064dba7cec08ee654f9ad8deada82268e3603364f8ea63786292e1a03f80aec92a5e2f21c6e9bdc295b9c3905db1af111d8d3819f83331ab0d6eaa1c78d224433324543c062e4d7380cc5199ad2f3f88d6061c513318700e9d3636cad6489e642aeaec7650e37bbd618d91b7b1b20726066edf66ee61775df0ac46318c50c085b377cbc466bacd55cd6b70c78650d8f6e98fb74fe2a6d045e07036327ba6f87adddbe121eade8a2102c5a68829017b1b70498895b1831519ae9bbc0ebd5ab6226b1be5f0abd3a5d8d421cc7497e1c539873d4f66f85bc60ecdea894dea9b18a38c987b48c9dcf63aa4df8df3785f1c9be95b14ac0bcd4a71c8f1f76d970d6ee9cf0000),
(192,3664,0x6adbacb2e6f37880bbd7daf1d8b2df811ec83f9f2e3d0868bc2ac03d827973ab6d62459b1de46a1de09303e03a1048ec5e0d22f0a3d45e0d0f016afb5122f35880ad9bc8ecaabcd6c73549ee2966e1de528629f95e844bb87787fee718b1bc01e980f7f283c1dd05f92d77e062a29864594def1d5eeda977c79ab0301b8bd8d4e75f7cfe600ba62af3c974e23e84ba1cff9dd85ef9814de259cc6a5fbe8b477c73c0d2a19b8e8301be3561990088288d4364c115af00b5cc7823c9e799db7ef7684c0f468df7d7d19df821b2a47844359faa184a2f188832aaf0605b8a33b378864815333263c57e01ef4096b150127d65eac7a0b1abe535599ac664ae7c1e8408414f7bbbde6f773bdde6fb75badeef37aa345be4dd6eb7dbcde81e507911dd0fd5978e1dd8f265b5e54aebc81617761c67bb1e3cec5e64ee5e59929935dd165794317a2e3aed615bc2c2b76c9ea13c98f24612f2e622eef5640ac59db59b98f6b5cc7aead5add98b3cc83ab1c6130843326a017580999710923f0634a2ef06d692046f05d677abbb314cdbd19dc85fa8bd79160f6a42f286476fc66f8b8810903c1793c263b08615980e98a4b777dc526353c7769deeeb79bddd84b9fb1a06621445e50bb854c115148000),
(192,3241,0x8081a9d6c0383e04ed2ae569f2db6db6a72dcb135a0c247a0d8ce004b694dbfb4a8bcbe33aebc7963041b0424ca36e08d78f2c346579408dbbbc271d1de6eb7ae5b5561576abb7864f4518bda2080946a65c2b2f22579f303c697205f0bbadc3fcf1a14faef17d2d3db72db6e5b50504fb46a72c75be9c6ed1110c24235ec25b863cd799d4db6da9793a584b412612f0af09dcf961e3aef4fac5baade2555da699e1a6f038ed5aaebab0b0ab2ee036927dcfb8bcbdd83e3c3df370b585876c2c3286cdf09b25c3380a363386f81b19c265009e361c032867f80caca312de51dde307470e5b3d59b9dd14f9b8615ac4b44362b74ce717b4c5654f75b9e6d0c00a9f65bb6d43e262378cd6cd6a34e8b235bcb5334199f8eb62a39ae6a395ae56c51b206d311dda63753b1f550d50e7875adff2a3ee01d60bbdc451b7885e38695a5c955bc3c2b5760700e91079ac0b6d82b747af50da8a471605f9566f373dec0651f5aaf8d5dbb05e347a7d121280ca42e179a1f58ea807478c3c53c1c42218345bc3f9b547183a8db3135076e73029c35f893b5c6d0000),
(192,3050,0x12abb9dd08701290988a35e5599311df2a379ba10f271d55d63e0461615de42a011c01e350a8c1c165794639b66b2020d82c3c6c0b10d4d5102e25ceb712f0a7b276b5a74625b1a35343954dd6e78380c693e1ff6ed3f07080b4012eea552eff0226af2706380bb7945cb50fa63e712581f6f73ee61a2ec320d16f0b6d3f61309fee24789894bb6e100f10d8d8bf1d08a3518c7b28f03d90c1b30f998966bea7127b2026f4e04c6198a18e27d7b18fe203f525ebcbea1008c1dcfb501366cb4bcb19f5e64b7750b2a6aaa9b75cfae8aaaab3d1af63ed0c69f47dc3e5cf8e1e63127ddd396a42e201dbf2e357119498807bb4ec75330e8e1629edde6c7dc8718f5f6aad61db6ef1eb3f63e7dfcb7100eb53c1de8580eef55431778679819833c6dd676fb1db0ddb4ecf73a9a9b6ac5fc45a11c584b4f8d96db67b6dbea1a43d646c7c9bc3dc06526185819b9848c2a431a830a98117962cde95b870293128fcadb87980ca02bcb365fbb5ef3ea83367a03e0036fbdd0598a01405ba131ab0000),
(192,3703,0x31b863b1ab602c69989cceea2c025e3bb0d06e9d1832d4db54040bc160a427741f68f1374f2fb73e3601f46bc1a6953c2e8df16b4d7bd21dee00e0a1ab859a7eed79eedb5874db9f970cd52d2518788a179f516e96ec43cee6ae5db0061fa370ca7bfc6da81504ef76c66b79b9ed3132383ddee7ad430850cf832e8a8f50c21708b885d151dc04ba1578dd5bb0e8a8b05b16d9c9cc5b3921477b6aef9d3cfe787a595f08f6ef7f73dcceff0cbed5aa77f0013cb5492cf2cb44f44259a99e13d12cf09a89e59a884299a62bf46144289e79a89a59679ec4259ec18be58e6aa69e12c96269a79e162539d50116562584f3981b4ba0e3064d4cd205311d80e8a631266a60f154c209580e81e03099b0b3a69928926a680e8136b9610aa7a23982f9a751be4955eaf6b33c73339642ccd3c948888805953872a4aa67968300bc2ec4096d4e2ba59b512d103a4d1da9a668c078060e61c85f958d0beb4dfcef542d980093d306fc0543438cac59e069b49a84e56bd9e20ad5526157cef4c8ed2d1ff351245138f123e589c517a10ac8a291d11dd5db17d95c935c484df48032c4f3494cbb09e004184b4b9506044d64132699a514818ec9549413a9869b75094f4cc85b94d76af4b6a9db13d25d07141d148000),
(192,3415,0xb6681de371067c7114d3225906b016159681b11a41b1ca65607133d5002a06019f8a661aaaa5bba18bb626d9d246e158aaa8bb2dc248290a50e3154a5c1a50e84d269992b14ece6c492980aa07bd0ff167bad0d32545042a61379c1de8194a36cef5d3fb8199b4db3918d2715f5c488552921d113a7b1b993350c98f6d22607ada18651b4cc54c28c7d6c602c7561985ac15b42bad05e40409758538e289f01cad9e517a06e4e2378e4260f89f6daf9b10727ea2937d1837fa5e6e9f4ac5f3f05635aac452b3a73a18f1da6ba7c4c77fe5203001246a006217f67246479089de4979d884c78a6dd0fcd4abdad7b8ade36c6ae573e2492256a971c0f57ac6d6c4b217e9a13281d46447b2caea23e2311382396bde61981e38d2388b7892246f48da65d441404da5ef739ae7077ca26b64516a4f0c162cd442d4cc9198c9443c2445a4f10e1b138ea4d18c7d252d256c6e2e1a97b21f994be6351a5deb91e5fada8f5085398025a5ec0c07bc417ed64197ba6b8be4387c3330d46d636c65b9f70603db498cc8921a1656a3a4e61b21a9a40ff7091e0ca41acdf940b355c04823331b518762ae630d856209f0000),
(147,2216,0x600cd0e6d0440706006605e02a2eb247bd6214f4a6026b5908e118e888273088ed613c5f562cc354274d01e2fd05c7a5b8d46c5fd1505aa5c4c6af417ec6c9a154c9e71a1776d416962602258bddb50e992f48ea7cfcb73eccc306820203a36fe659b294b84ac4d5b4f12265834b69228188dbba90ea3142492ba821187c9d809d3e83e33ac31a184969bb0ea24a343366ad1123495398d1999af1269f201184624fa5cb234b976b19e36d8e1a378dbad70d6b5b300103f0be2de37a4d00525ff4da01b7366145e4ae792d72b26e5696e7da1d7c03461a1b86346e0ce3dcc46b7e58d42c727c7890a44614dcb560c609088bc122660960be23244ac92154b8962b5c4a91287559e54f88198f125ff5101fb77c0c18000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part44 : PathN TraceStep 19561 s516.trace s528.trace :=
  path_of_check group44 _ _ _ (by decide +kernel)

def group45 := groupData s528 12 [
(192,3538,0x1d08ca3ad95850ac538bbd307db81a948793fa2f65b62f2180ade4700758f045bfedb7ee7f5314ecb5d308f27e4ba911e79ab2f808a603159ad565efd02b69f001c46a288026d611afa4d4c20cce2680e0c09ef53c83cda865326faa06d0e795e3bc004d929b8e23a95e0e70d434d2cabc6682140cc0810f2eb2c01d5380142a1a485a55b2aa40d8238350add13ef989c33043c5683255892f87886b692880827964566e1a608d97b830235ad3ba8a02f0609d43709c2be26014d2616893b9365e4ad210fd6ba811ac0fb00540786ab5f0e5a13c4108483505197b1a7d84d82e88e05624832db6a069dd53419db4a87333cc1965b8a05527a9b8cb088279625cc6b276b3c33019b5804c0d0a0dbd0c6c4127d2ba1046040904a5a7e1ba05669742fb631f4a9aaa9ebb362cd555155555ba2cd8aaab36a9aa99ebb54d1498d362d5463f25aaaaa69b75516ad4f64c978ed962259b54536acd25baf441cb823810492108a72bda108e62b6d28d6788ab581dd7c692cbf715a5e9b53dbaa9aac159e9795355bb16836dacd16f08e7304b9549a7d1e4d2ed853daa0ebb58a6dd273094496ebd18bec42466ded6a2692bdd0e4b27b637c673493feb8958000),
(192,3751,0x19329cafcda2153d1a192cbefde68cc2699b79ae2ee4ccd84cfb861822313e108882009b345a93213a584300a4a4b9b516eaaa96214c89ed1622aa2e9f8b589f8cf7a0d791ed1551a884df4c614cf44f68382b6d9bab43550e8d9b812dab9e9a865a1a5590e14db4c78ae73195900e274daf51bc5b7591ecd55aa983849d1502ac614e1acd5062f6b3630a8670cac58ab1260dc17199b4d451a535d0d919dcd076aac61ce5e532f477636a1d917b5965fbd302c5bb96c5d55a1e2cac6a01a339aaaea9e87ab8afb026a72cac07c10d16ac88b829521d339dc96fd30736bdfb73777349adcdbd75a06bace720b3948d4a1db11fde01945cfc2d43c7458b22b8a939f2b544f55622c2cf5069497822d27cadd3efc518422a222b50092de84fb9143172fb66055725558dac5a18baacb17b29b12ab160bb338cfc32e70f913e10ef69ba4d53e18150b7d19f0db25a8a36c6daffba2b7deed3b9f78d361933df18fdfb1b98b56157878587876ebc327a615ab96f0f0add75dbc4af12de25b2625cab0b16de262565e6bac9a9561e35464f5dac4c3af0b12bc22f270ae54622c533dc968b252bc4ab12baae6106af2625ac32ea16dd57708b9f5b96c35462da66f8c3b211e58955bb9599be0b9562558787562e1db328ad8000),
(192,3888,0x820d5a6d5776d5aaeb002237a7130ed578b5619ccd099e1dbb96ad5c2dfa166e5b2f08b8b845e2025bc5b555dc3b36b0ccac578864f22ea92cd6188cb69c2c3af0ebb78659f50bd406d7885f102dac5c2ae92f1e7b5bbfd65461e01daf76397d38b729af0b16d09c06155b474b6b08d2c2d33101cdb16bb38827b6c5c3ab1010c09f2b38776ab420a716b219165b04b772c8193490d30b62b4732ac36003d76cba04b56aed62b818ad856f130c5d857032c5571b219b96ea69dac36cf62d629cf16ee36996c2c2bb50d5da8aad197584d99005ba43172d1aa2b6d99b43dabc4c2ac58c66d18d86357c8be587e208255367e38d92e9d199db065840300ea9db2a80b72d45f639103eddd978db9c83a470a5e4792a4228a37c2291f13cafcb24724519529149141c63cb5242c796ca41b02723e391c5af48cbee088b114b66a5b742e0ca6508cba340b72590a1bea62e668e967635f05c78dd148e89f13a489c58c85bc8b473833b2f98dfcb7be6d414b7cfa821f973e8b8cbb17aa09dd8cbc8b977dbaeedc50732aed6c5162cbe44633f518c25b406dae9a0b6aedb853784f1b85346a9758416ce6c51374aa3315e526a489b942cc1658d8b0eda0b7417f7b5b32adc3aebdb871b3e1c3496c51b85e02d1cf8bd356d3332be9434432715f5c488552921d113a0000),
(192,3812,0x7f22b9855eeecb236b1b4535fe3672a32ef433aecc5949662f4a2c24ba05c3adc44ada327a914ae1fc8a5e944a2df3ccc5f47138870cb65c9a7b72da7330eecb6dccebdacb72a73b896e93a592cd5f5b2dfc4f6b32dda972eee94f508ca49ba7a8e2734f7218664c29714cfc7c8c6a54809a322f5d232b5a2d828bab126a467bf73feec8cdccb808b86659b4bc704b570baa6f9b73761245d37b4f26df6a047fc51cede061af31858a30ff59b995055012aaf4a0a927b573ac7f7e71cf7b7df2d54734ce3a2ff5f8552e2b94dd51dfaf487b963eea441cb44a447bbb0571d1a96f3b1499645a3b007ef0f7ed9afad7c0eed467dd7c0fbaa8cec5eac271d4678a48543d6789bae6f8e90a4f1baea68176cbebe90e28b71c45d1b0758b9d471b072785cb15b57f56929988bfdaf471c37ec8b47403fd6433d44cfbd434dea3521a7f4bc701b6ed37fdb218233be690c3e0bef73eb3e13817e67c369a8b27bef1b88f303ef1f148be2ad44bec78dc30a7d07c3f10bbf4e41f43975f4986154e2f58e57b85721a3511549b089314ea14eae51dd3542fd34bff4006be258dae72c8d6946dba150ccbcbf00639ed6c4e7a8f8f6735ee2de950ad46b43759cae43a8b9d61d136257be8f43ee66b1286ad10564935ed2b6891afbc3322348962a0000),
(192,4443,0xc0c9c8e2705908387cc31cb1641642f463c5051177af9df9dfb59a871ab1d5e760806ebc780058d2971b6ffde603be023272e0b3c512037739f717c379cd7d6710bfa33b942eef79bbe6799de6fb73ea807730486438b79bade6eb75badeee6f090d6d38fb8bc6591e078a354c7c7bb9577231f24269ddeef7473716f14eee3e3e4e3e45dca2ef8379cceef75abb8dd81bd65bdbabb7df6e0d0ccc3785bb9721c0ef48d36f12aaed28a324e463e4188f14e6f1866f777ccef399dff33bb6b15c56cd91b02f322034eeb7dbcdd606c1f9fef2a6aa00678b6f37dbadd09363412e656e1ef4d58584a322e88969c9c6c870aed1062d0b63c8c6c9139d7772026ef73bcdd87bd7bc7b1cb135c356cb01cd4d27345ba45176ee775bedbeaeeb7580cb9d34554554a8124161f1ddc7732de15ac4b5856ed83128cb77b8d5dd6ec00e005219ccb1744b65e8a0ee6a0690cdcef37bb9de896e9f8cd008384eb6f33bcdcefb79ccf32a29858c4e5c75ba35ab4d26138681105385556d519c254a114137943375bedceeb77bcdeedc1eea8db6df73180c4934c2dd34d01834fa4574e04a28aa6a812a14504e05e324c24e3245b86daadbce61450620722ed1b8de9a0dbbbdc3cd226b5e3e8b720b7229dc5ccee7bd3f160191b461f35625b12b187d24c22e2782499d56b0eda9b534be2ecabe053c11e17722156ec6290d3617a40e5981b9df6eb725e4ee3c3344124215416a77db9e644fc8079320114efb75b801c3cfb3f06f67e0d6b083ed056dc40000),
(192,3313,0x1426b86ef3af2de19915a6fbf1cc6f8806b78637a51e215941289742da27e02350a05e58d370054e81e896dc0972dd448695e0d7f4ec959f0d9c3c6a780280e5fdc1dec42980ac8ad83f0c8a5e64a77b9d0fedc0dd4b3e5ad60eec44d7c8432a015ce421d29b8aef1b804c23d66ec4308ed23008c677a26b207867ac34978d6bf271a882923f4b94b47332e1486f2cbcbc34d90c3902dd8d110afc8d244561bd8ac439a09c38086298676929fd6c36a16774cb78a93717927f8a00614b253a13cea4d0c2178fb59a6c7067340cda1d2358d66a82ce16ad734b096384b0398f09bca39613c6525332c92b37652cd44222930502dc472183a6688b5a9098c774a1ccb14866625799f295c2f0cca98e789e3341d19e58e52e59228ec12a511cd08caf109c4294b746dd4ee3522964d72596d993023c44b69f8f01b1588e020c06844a01294d54c1232d28845ed620f809716c3ced26a4229a13495ab9a7a88e85414078db2523ad33ca57cb3c867d4a5ce65c248e3a0c888e1916b31a115f34713c4196658461dd583b6303411b23f20026f4e68dfbd3b4f2d87550b9ec28528000),
(192,3264,0x193e084c59eb44714b235f940cf88eda12473822097822362a6a10f95b0d030519741f8bf92eb11a640b8d9e5a89a592f10c0350eea6e2e75bf7a857adfb2a0190bb560c117b99628c3ea798e08e7380509cddde2678632e9b7c51606a665c942c74634a4bfd5750d085019c29d72444ff120010bb13b61db4f1a4fa13d510d69b623043708c8f062621ec72511ce7499611382e034337025c9ce2241962295b92537746b08aa90455477454dc4870108f398e7c8a1e1958016a66158d06f316a55a5acde50ff8501885841f863db70668f668b78d0a666cc2bdfe92b3f3f81e00ef0c2f20fb400266e087d203fa437c31b0a7dfa193dbbd458bce04ee3d4536ada5ed42465e4c26f6d525d0a7dc369eeeb019fd4c3cf5e3fa4b9f4bc7ed8bca1a5e3f60bd789acfc30d0cfe68fcb178a637cd085c45fe685c2598bc904e183f92df273c1f58beb9a70c1f58bdc31083e92f2e61a657d849504e68f327fe8601df93d35cfa927b51ef4ffbbac492dfae3584c2e50dea17b5d60e27a4319a74e9d4fd6393f49fa8771d27e9b17f509dd7e91c2a6fb67e71d18000),
(192,4242,0x10b1e1f9ce4c749d67e7b17f709d37e7b17ba62761f9e14ea46c48f9ba488bd55e467891fe450fcac5bd5286974417a60f1240c63b91c124078faddee51ce6a46686884314394b31123de607316f6c4d52915c911bcc215c7892a6d1a2d1a35d4489a1eacaf5695ea57faf5ea5d077cc53a944600f0e3eb15b3ef5c0725753ac0292e83d05d4e6b8e0fd45149d6a2aa34f7933d80192d35dfabb53a01f5659f5b72fde6d74469681d5dda3efe7a5a4e429eb25a422b3eb427bd4b51c84712d4eac846c5f08d3d6c846c5e7989dc908ce0f76a39ef38f5a688c46137f099b08fa507ef34cc390ac63af81555f765b5f1fb827e04b73d6ee0962f18c4f78dc11cd3b66e09180dbae8bec1d6c21b75da58647d3067345ab5aba7bfd0480715dddfe9e1710bdea2f778847e045c77770aeec5c7bf6e146d4c93f0770a74fcf6770ad6567d67c7183fbc1eb3bc9f2231f7f429aa79e99ea9e9a0e7e5967aad4f3514536289e92c29dfc7edcb4534552cf4d534d54f60bbdb625aa7b34d1352751d116a73a554578b15060ce72da25164ecfa9970a8a6144f668a67b1668b13d155154f359a2ccb60b410b0259348e0a2c58a68a0a74a4d31541419054886ca62ee526195653cb459b41ae3028853547e668e29ac5544f3536a162934b8b330018a2d1635d92a1616a99840cd89a90bb05bd66ee22f941279ed59a259cb889aa14d04e0c9345164006b2e99672f2a1059b2aa7a0bde0000),
(192,3693,0xa0cc4d562512999a7a84d4c8ab222a14eba214d1852d330afd8bcb84a15d5865257538020d925fe6a1b74cb6272f76684e3c40294d298124b2102182e6090e699ed17f7359df6cfc5357e96ae22ebd27aaccc5e442517b4f7c695176c8c0510b0126485ef9880304080d027116ca14dba603186da01674cc590a5c7469e698178b634bf89a5c752e12c19b7117fb2975285c752f161e54e27dad4bbb4f5cdc0303203a0a01cedca619b535dfbe670c7cf719c173181466cacb185ee2cd5bef37e7f499ad410366d4fd3d266edf0763372052a177c366f7821eeb39d514505c51eb6c5e74d2f142e87394e5f48274e286c5e78274e28451354506d2ee83652f8e17113cce5e689ea47a15089e06172fb26f803f32821f26303d266cd77e9b3654b74bd3670c7c7af670dddfbbb38540f4be1b386fc1fa1671be5ae6b713bf065a8da3b89cb177a6805b513905ef0ea9f2012a27ac5e358844f07f9496c92184b789d1dde7ee1abe735b0c788dd89ff6d8fdedd9927dc685ed337a6ae38654ef674f5262b5d9f0ebaee5fad4601a27e1517fa6d13e2e8b9d968da28b8da3fb1a2e58bf91a7dc5172c5de313ab45cc8bd8b128e9d1701a3977ed53863c51d8d0b44f8e2a1a098d9d377fdcdd6dc7d0000),
(192,3597,0x16ded6eb754063abbacfff028c7dddd73f3d466eeeebce8cdedb75ef7fa325508254e4c794e58d2e08df1127dd68143cdef686dc2f3b4467953fdb6ed516290afc1682deabf6d6ed1ee346f065af620cb51e3ce4ac65cc513d8cb977755fbdf9b02c5a4886a1c04c4299ad2d6b6e75e02a54b23ff2251263ce8340351dc0693df7cdb9679612144ab34ad36b515cc503e323e93d5f1e75ab13fed30990a8a8008fdefd05412ade9a865d0a15a53509794c040b28082df46207799744f4163a505ca9c6e11cfbd81c4c7e4b7b0f7775cf6fbd85eeb9dddec3f0dbae7777b1ef96b58bd1313ef375a22efa1eddafa3e2c17fbf247ecf6414c32abfaa01df95ed71322690e7832283e383de42a697a44f92371ba76974523db1c6fca51673e45bfcbf443b964291f314a445a88258740d1444e227b8a473cacb628caca1040a57049a667df3735fa103a4472ba391e1788cb0c61ecb21d53c30281769a1edeaa1dd4024112a44cd56bf0214accd3326b202b0a538a5c934ba096268836672c57d8d70854f10b3cf865ff03f086c7e07e0e024e9e1f74c742cf13dc7510cc1243660c2fe6d935289d0cd2780824a32f8a63209c696237940ad23985ca50c87db2be1af70000),
(43,732,0x6a42092441e1642fa8844e9330e9adcf8a75a237b4e012daa60a3745e0b31ea7259a833e33e1008eeb7161a4459c8d721c305394af7280f96eaa2fdd6df99d49a3d9bd2a9d5ca33b7171b43948fa98920d8429b75ca3bfad6649bd20000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part45 : PathN TraceStep 55795 s528.trace s540.trace :=
  path_of_check group45 _ _ _ (by decide +kernel)

def group46 := groupData s540 12 [
(192,6037,0xe84a52c497c065f308f5683abecc2888c0dc7a26b0997bdbc4101da2b5d17e87bc358a6a1ea0c31c3706f39b7bd3e200d5ba0fb1896071199ccbbf3f6614c7e86b4b5b9ff7290cac045478be591087d944674d4654679d0a979df4502679bcde14ef879830350dd48ecde110068bac6752cf8c27961f2eceafe4895032e977f55999047385e572bb6ed3b3ec3b5edfb5e576bd9f2bb7ed3afed81f67d976dda72bb2ed7c2f625d7abdb76dd9761daa9e65fccd75fd660bf7f5b7f59aebf9b7f5b8d1e9d5373dcd79cf2e744572dfcfba248a27491c6f7c5146f8e47414f59adccc17f335a68ad7efe0cc2bda24cbca7abffb08ecf95daf6bcae576fdb765caed3b4edbb6ec795da34555d9b5559b1729b16acdaae9aab7b2ee3ddbb9376ee463ddc6c9b84e40cecf95d9f84ec395db771d8767da769daf6dcaecbb60c4167e7f65daf69db72bb1ed3b4ed3b8ed3b4ec7a20c43463109a88c32d46a8e14aa1a405881999ed3b1ed42df4395d9f2bb6edfb4ecf9579934084f78eba3307da76bdaf666167daf67d976bcaed80e97281563b3ed44295f2ec7b8ec3c2766281651acc02c595f244be2cd3997f0070b767daf69da190cb95d9785ebfb7676c2e919e603b49326be2111dbe478c9bb917322eddc7c8bb7327185773519983375a3268d76b18a36c1acbfae1aa890ebecfb3ed7b5ed395daf60d5ccbb4acdad19d252b197ce26b9a0c4963b5ec453d76824abb66174032caed4720c107409f43d9760cd86bd40631378e56b5444748fdafb248ce81bac676b06eb1835a6afc99b7f5b9b83342f61dc76dca1716bf8839edbb5ec30a9f138e89a8a29967988057136c61d54d7453894d037fcb0ec5b79dd5c6b18871c759466e01659cdc17caed6cd3ae03b2edbb7e5319c0ae329b767db6a8d8da12be893a6b069746c5372c59aad59aeab40fb1f0bdaf65ca1681fa45cba1db76ae16279e99e79a8247de0d57ce603b5edfb5074042413b7070f1b17cbbcdc28193b5bdc148c3f835ae14d145134f38a85a9081c5cf10340c328d14c4e9a7faa05e028000),
(192,3577,0x67e5d8769da784ec29e240ee973a3b8f7cd05b5c93d16669e5a5885e3659b5856acd8aed536a8c2b42ab0f65c16ca29af87b598d13d4f310f6094f18eb878e1854306300693e4490063045d9112e44b03af93b7ed7b671cd4599e69ac1aac38f5087688276241f82cc765da31ed9f69daf6fa81486a0b93784d717976410aedc7b96439f65daf6ddb358261e7daaa9b78545aaadd56ad5375914523a27afaf1922c7206761e1795d876ddaf6e6a81b47314f925cc76dd98d075f6bd8784ed3b4565fa796d90586b59a5adc5476bdbd4a6635583b6a1849e5823beefd5332b092299dd8fc50008019e50c6a9616229e650c72d81e3d728797a937c3d9c315d95dc9ba054ba04747bca92d4287ac48ccd6ec7e58d51a80a95c90b6df38e423981d4ad976cdf0d76b52828be1c3fa99b3054e1e02018711136f8424c30e80752a225513d876bcaa930e833a152840529ebfc2f655267bcdaf29ba208c72c5844a96a96e14390d4665fd8ff38c9429b8ed8cdbfb1f92032a572bb51598ee3b1a94c43436f43de45ba4700df36d1372b2e80152d16d163b5ecaa4ea3ae5687536a6d5760277394b7827f2ea6f550409adcbc32a5bcbb42c09c394143cc92ff1c510000),
(192,3543,0x2de0002a69b85d5beb54a6a0254aa0cd12a3a92f688f54752ae1f68780a90d403a9394f65db76c2415af88bcc72b7853247d37f59add90df01ce47f6ebfb4edf94646b5f90a7b363cb8690a31b07113559a878a9506c8f380078a7ad462856b7a140c98cd6c1b70f652c5b23e61e675f1c744030bcd746c32a35ad7d914065396a318c571510039184f61da76cc64d467400e3cedd872bc2f6069f517d977a660dbcb6913d8a2c4d353cb26b8ef5d882f08fd45842b3650cd66103739cacbcefb60d0888e9d339f61d1aee9c7144f839c7e8145a48c1bd7086b36935da5479632300deb1a3b2ed2a7f351cf15b1d1f25ed6947bca22891cf612c92446b4bb511b0959af53bcf7f6360808f5f6bb06c402e934b8bacbd24c9e58a057eea4f4a0bd286fcb37fed62f9451fce5d5ff56b0203ef4f0c1bd8a146a8530c0cdc565cc9dff5c76db54eef9ca97fcbbf883edc8cf04ea5645f193a2da29d86066d69bc29a29f04c57db5a6a6dc32f9df66375f698488d4e23082ca1e6f4db351ec79319fd6a65a8002401f926e114334db3f8cf61933033d4018f33272a6fb9a64f706d036fa967c7a1772cbaca4dd1d14236a4b41863801de5b545f3262e80000),
(192,2564,0x5262852200320d6e8880d477cf5afb02991817d82eaeed122a01a48cf3a4dd81c235aa26ed4a3534ea5c5015de0fe87178391fc59fd8eeb429750d410a65f0bd0003b4be14a80ca3e2630dc5711b5c13442166b4c5a8c95030e18d346f4e8fe2c68fdd32908b75ac5516a99fa31d34c34210513b39273268600e4385bb50a44e5e8054633d06a0ced44c2f0da909e50805eb07c31448d4429515f2981e6b65741d0a4e4226a99611d0750dcf32f6ad81adb60a2a60026afd24b1fc594329b31a49c4f695dc951e6b4efd39d8a19867a7c0161a6917bfee952cbbf3ad4307852768eb4c8a0298b5290a3486d098482509b7e13225163ac2985174ee0231470f174da9cdd7a7b75f0ce8817900e06a14da106cee73cef98829f63acc529694bda6f61e86b285308b329c91599a6a0dcfd66d2d3c8965ac280634291da74ae14e9ac0000),
(192,2991,0x200a16642d38853865daba8018da6f368de974e00c06f612f1770c4d0189c3805d4cbb80936ad3d4c0bef42dff618fa1c4c932097cdcdc049f726c7159a1ac670a45901b9487a9d941fb1b6f2620a9544c0e100003b86e2a32b5ab571574e148a712ca886806c1ce29db6a091b8741b720d19b18d4441da15dedc84f40b3056034233b8b9315302212492afd40bdc30c3297725ee41896332533c5a774b1ccf2c67d70511b52594b67e798ab935b06c44cd25d139d5a5ca8f89636b9eaf6bde6218331a461069574891bd0c34a648c8e9895ef739a73446a4d673914a36bc3158b3510b53324663250d7091168311998571d5eab4a7452d256c6e2e1ab5af2e7d1b19728d4b2492256b031ab8060caa410c10e7ec87ff0d5609da61cd06c17492879f0381050c60c9e1168262b8b2651ab986cfb2532604762fed56157ea419b066dacbe0042f7c168d498c30584d849d92a56830646859aa605b67e7c014db241af2b4c11e25c9c2322a311b693002f2eed1bcb10058000),
(192,2896,0x652248f5161a16c624600c0454c6065d4a3de0943283001612984656b629a168ca02fc5f519919b889c66d3d8ad25c75a6a41459a5e4018f4d6443444f05a6c745ccbbb88e8375c08a74375b9c3ceb2f181787cf2184da069793fcab0329c5307441a001ba33a8318834f348006cf45fd2e49ecf42834be50e64b4e641966d6c6706642949e2aec7aa983508ec23dadc3af87289ec72ed63cb27bcb8694f649c0ee88d074a0145d441e05c0e402057c04355aa3844c8b02850ac6326018b516eb021865f3ba4a56fa06533cb47f49d0cfd57757e8c57bfb20fb184ff42e5f19200e7f1b435e2f006fa8ca3aa83e443cbd9ff55c0b797dd720220503f3ed517f31eca985c198c2b334018ac336f0b010b277205c1ce81dc648c42f60b5efa6c86f0420a7968ba8dd23c0b63216732935c90ac2e1e5e4b588cb72c2e10fb1b75ea5b246808f0e4b4d0e75fe66311b295b818d8238c8e02e0b58a5cb3432917d2a0bb142ad97530ce34bcc98000),
(192,4170,0x92e8aa698191756a61e7e4cb9426c9c165792a3cd8b0dcc0e59ed10b92d5080ce03c9720d36976e2442df297095001ebb242894dc470952f582dc16732d356980b334231e358bcd85112342806f314445ea51868d3c5f20ba5fea61c1732e761417dbfe42b9a4d2d333ab95e5c2706a006150aed864b0b97bab762df2066701e9821e149d0f4beb7fc38beb08b1d705519800566a17285cd3b8db9665dda7f657d423d42d2209710e44b77a70e362d1fd111287e0bdfce61edeb7fb6b779c2a41dead9a34f07b5f4edefcfcfd6427bf33694ce7f9918d8e8207b1d59e2b06c750af0e2f7312fdee3f4584af24c92b3a8efb94e4a8f65fadbe53a822bd28f07d13dcf61ab5a35114a3c35a672c8f4ee5bc054774043764a20aded0835d205d7dfb117755bfd0b1c3c1e4c0b5bb55dd0fac7af96f9cb34f2cd003a3e8ba2e87a7e88b3d0e979fe97a3e942747d2f3dd3749d13cedda32b386e326b1944e6a9bef30f471aea8c7c6c8c6bb919e91c08244789556737284e8ba4e77a7e97a0c168c1d0033e87a3e7fa5e97a2766dcf751d1748056aa3558c2ee5c1df01a3cf0e9aed57683686cb63e4283be178ae646383e83a4e83a6e8ba3ab33d2f47d156aa4d3da4bb7a0e93a7e8dc8b2444d76150f004e5b98f917c4d2cf34b07a0958678ba63896e2a4751cf858f9dd234e144f61f18674fd1741d1749d28674bd1f41d2745d33d81565855dabc6140000),
(192,4687,0xfb0a345bb6730aeab82219e4679c2381f6e279daae9c3b5681f4866f2e97a37088dcb4002606f5406fda7d3745cf74dd3741134d11cd37ce718b5a10d4373b384684f95309df20afab834ee2ba13a4e87a3e8ba6e82b37b8eb8295d280ecba5e840e99a2cba119ee5d2747d0f4bd11abd0023545f62f9be27168ca1053c71788bb7415c68ba71f1a23b75d6735833a3e898b0cbedc30afcdbaab136d3d2f43d2741d3830f7973fd3782605ba0d984904ef3e8fa1e8ba453a3493eb71f02400ce5d288be7d1745d174aa6fc476d740e9c69d6ea01f505e2e9046da39844b30de8fa3e87a3abc2f47b558e22d0f00fbd76f082741d373dd233cdb1f1f1b18791199cdb06d21b74911d6d3a8beca7c58d4631338140e87a6e7ba6e894034b3b98da81aad836627a613443c499b5d1344a71f1ae10ab9f4bcef4fd1c494cde223c33da19805824fa96e189ae84626465f123151acb13cb0899e84a60030e3a3e91c0a011ed892ac4aeac406d661f0d87db7a27e978e9dffff1fceb84d7965bfc1017d605379cf1cd010ff59027e3866befecb37433b475da5a19fafc1a19f9e4c4c1afcfd0d2d768e76866ecaf9d3c99da59d9eac92124b08cac0d51c7d8a3494ba984b21d0592244c2d2173afec7375e67830c68e00dfb746febf5f9fadd7e7e887af535f7f637f473f3f5da59da00f3b5bb1d6e76bf3b5fa5ad0838b5d9fafd1bfa7aecfc1a39e64b3d767eb7617f44d436e9e0cf8bc486bd1b233a0b59bca1877c0869cc7800d13400cc51e2f99756d62b221101c695f8267cf2c92422960271cb24f14b1cc584858e920000),
(192,3436,0x100bf19e0209bade6b7fa5ee1a75b4e4808de56c0b1d4c2cf5f9bb1bf9da0233e4c1a3a3833b433f475ba79d9d834f39a436ce2442e6dafce07b04f323c19f9fa1a1aed1cfd767689d76d2cfcec05eb0d275e06e09e34af84c1bb833f5b9da79fa583435fae0f05186da1a1ab56ce03ba4d0a18819b8368d2ce6252ce0f8c08b3865e3039cfd7eb8bc07eeaf39dcddbe186f70f4666d2fa4b32ced2d767678636eaac512670ccfc79d9dafcfced1d0cf5114268c608dcdb85b89246e8f8239a39e29a39a294edce58e1204d8a9abe2951834401b76f6d0d1cecf0f2b3c7810f539c18d536b22d008da654941a8834409408045c1a486c50d6030ab20b38784acf659c56534060f3a6a281ca03a911b129cca749639046540c088a6137691c04d8a8b692b3c2e8d666febf459bed9da5833865cb4447f5ef1ed23cbcf3ae8b89d00f627b50aa08236c8ced78280ed9bb119a594e48dc1ea90d44fb11b43c800b68e0275a5282027c01b16159cd506f0b39da59e17869137f61ad100e0cdc0692506a7e4fba199cc21a5be33b5aded862f17f484fc1016883f56bc474cd5dcbcbd60f59c67ccf4298d68451494898000),
(73,1084,0x54790de88466e48bc6e484c6238889122593ce639c79ec2f486c0ea33b5c3616e40eb204c0a7648aa1e092134bd4292e58364278b4ad6d08e4350912d0dd21080bb16fcf067ebb4efe8d6be675fadd2240fba41f1aa3771f048d1b47746f62f2b5a66a2fe886e581b8f114dd1c40e117a51319d33be66b752ed114cdac81790b2c28d39e6f691e58000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part46 : PathN TraceStep 13646 s540.trace s552.trace :=
  path_of_check group46 _ _ _ (by decide +kernel)

def group47 := groupData s552 12 [
(192,3948,0x7cdc3a3d77ad17cd4de6d30c003354c1df17caf984500cad0d53025514bd2c973a5ec745144f2bfd846f8de50f971815492cf2cb44f44259a99e13d12cf09a89e59a884299a62bf46144289e79a89a59679ec4259ec18be58e6aa69e12c96269a79e162539d50114d89606482f6729741e223be6abd023feac611aa31184c69485d439bfa7b72842aebcf6b49d3155f111e1f06c513a0d90b1d1287ca8d42351ca8f44554321c532315a8ac6aa9661af14ad2f6a14cac31b4ab1c8d2d6bc91954a1419619acb4b2028e22d9a144d6156e4096793e4d800179d32a6423dab19a8bd9fe0c699fe22c452cbf82d0e9a4191447606a2a6188ccd4c1b12530d7d581a88d5467c32c19b674c94493526029c26d72c2154f44730cf06d74d324955b748b3397ba692e83c3c77ccd3b49ff46223182a48a9aa162c54fe2006da033cfe4a039e4a7603af106a7009432667968300bc2ec44cb6a707e166d44b440e91036a699a313913000a01079d56343ce72c2ccd39741fe227b1b078f9532360586ccac0e6929eeb08132aa76b40f8c6044d6408e699a534d1ea64aa4a5794c3ecdd0ea7a7be11b535df8e91a0b41654cd0f929b1ae1a9270cbdb9019ab69c372399386d567311cdcde65654b0d69cd0dcd648e4134c13223655495cccf1238b82aa4f42db0c32393e54612dc1af66dc60000),
(192,3047,0x20be837330540e3158a741a5a597ff4d798f2e9e458d45d8b6d42bb68e9834732695b4434334fe314fb9cb294b294ce2abdf204144177a8a5037176175a1bca51dda985ed59622588d20dd753bd1a04cf5406646b1ccfc533039d52f58237fa6f74333350c6bd1aef41a22bc1600e14e4ac36b31cd5023033480460a90d40354b4c20b3257d0b490140b0658cd0a1be90a64b93e506489806c9a1dd281c0c727f531b41ca6820d41541c0565bfed3cc61d103194a2b9154a5c0ba906c2e94f3aac54244d8925301544a06a5123a3a1cd4ec15143fef059f55bfa7ca6c9ff13a55f5db01e37ce0bff67341bc035013c13fa800532bc888c98ec314e997ab5ccf51d4ca6acad5a232ef2603890b2574a763905a189b3cbd54214fac8a7d4e2eb3366782619b144f48319e4a2b3aca49ab2866eb9227be48a0e2d651c454fdf34ef58debee067c9741e7c52a116a0becc27fe700f2f8e33994401b28e474719d993e32a7ee89a7ac63df74ddb49741df1ea9b2e0549702a8802d6a47da1d20000),
(192,3488,0xb4fa09d0efd17beef636a01c041f48026801a92b68d510d40a025a291ef1a62fbc34ceecd47eee74ec049e445e6e6c4ae79296971389192db918751050e608f17495c908b083a0cd0a673a684291a7d0e21c4d12ac731e373f807b251d6eaa730a49d0a4146a617eb2726a426a5f6b3ea1e50865e56bdad8922693d12418864a546d63a48215a267520ea4e04b928adbdbfc526a664b2cb427f5356d653a16bd4b6a5c46e7ed0a6351851c515474a79d14fba87ac9f8fdcd12294d25b7935ee5886b72d2889f44d1cc36f48089fd4b8a4a753a6096af4e76ad93ff4e2654f6cf8ae630da85e5fbe31bd90fadc41f5b5aff573af9cc57201da15a357ef4019d101ae4a3275fe43a0c3b31a2b72562ca8aa46c6fccfa94892b5db6db71cb6df98dbee36dcc6e36e50cfac6df96dc6db6db7dc731b6dc6df982e381a7d0745d1f41d1f3dd1f42583a73e7fa2e8ba2e83a307cebe939fe84ad2741d13eee02cba81fb31ec47fc95e7da0f615617b2aad3ed47b02c2f6756d7af31df755dd590acb658ac15eb5d8304cfd6084359b5eb0aebd999b5ff357e1b5e4c25c9a7cff47d108a88dae78b0ba2c03329d3a1e7fa47b73aa4a018000),
(192,3090,0x1369a7a135a5184d9a957c92e8825a55f0a0074c28829984c97b514c2ec4317f49955d9657adaec15a6a7514af5c761dc64e4a082cbb13babe2b1940d868a0329492b562d647607602a8250cc1b00943606aa10a80b4c2b722f577590a4ef43183a8eca4356a955f621a9af514899d7668556aeeac686d859d0bed23157748c19fa6d858c0b6052766ba73ae5dbb771f18e78b99056f431b1eeddc6c9c52a131b1ca77645cb9918f8cf075e2dd2098f731ceaf1ddd53a2c91c944e4300f13afa4b2bb340db0115640b8b75dd4d12b0e92a05d33a58a30d3efe86665b16c76cc8875a2ee759f31cbee36ce0f96d8856bc289d4b982ee397e61c28e9ce68e83a4e939db8ffa78bcfa1e939de9b9de8c8656f2d3d0749cf976437127615570efb7a1e7fa5e8ba1e83a00cde3057b8c318d0e8c46e913a66da12bac32ec4ac6e1495d42ed370a74456a4fee5dacfe86d100f78c45edeb49d83982dd59a0b700934bd0f82755dd2133d3030c8a8fd8b03b3d0c80162a4878927823c066f19d5628cf4d86ac0000),
(192,3862,0x1a0ffb0ed4f5cf495ec3aa8e565b446d88f0aa5e07f7b860bd470a3f17abd7d202a04f63002eea38b0c82b23b99e510d7768d6cd3701bc2f634c73732a2c51eceea7ead1af2d867dc12527256a60ba1fda8bb5775dd50554da2a0aa9faa694c4a88ecb1b1f1b1b1caeaeb89d58e5d92e8d3938b8d91771b1888092bc858b62e4ddc6227b4e263e363dcd51aa24a75a0f73732c7c3ced25ace88841d7d074fcef49cff4bcef48e17b3e8b9fe939dea39fa874216b5f3fd1154e2911c4795f6f3dd373fd0f45d23474a7499ccba2e77a7e474a1239e15b9fe9fa2e80cd5ba7e77a2e95cf1239de90cad44d71749d07425814a74a45e4a6b18116326e31032c6c8c6c7c562412669c4bb904a215dd128724dcb18c812772c405dcf1a26ff0540b4385e20bbf82a04c56cadd2b1bab546bee7942c7c3d0610ebee8bf8c9eaf23ce78e4840936158a9e4627a82fd15b2a79189ea30bd26fdc9fe1e74b2d674a40c474bd20ffa4121021afa4e9791d1741d2f49cf908042e4747d0975a79ee9ba6e779fe83a4214e3a4e8082c8e839f289f6e91a7d316e3a4e94c08e87a1aa7233e8f9de83a1e9fa3226c84b0a08698e7fa5361c74749e8ba6e78859b745cf751d006aca24bb72e9ccb10e77224b435c0faf497e8a1549585f69423807be921f82a094520d658000),
(192,3565,0xa9901ae23ec4c04b7c588542645cbd5ddc7c831963624179645c23402c08271e23a0f2839041cee1430449812ab058f647b3813adb31ec3cc68e04e44e0f30395196c747d28cb573c34ca96615d74670355cf8e0875a5dc9351cb027a1ea390db0cf41d3f3e39f807be990f87d9265a3a7354a79c68d1587ce1f32932b73fd2f47d088e9364bbe74f41d2f204c49cc2e889d6c567510f889370fbd7a5fff19b4a4066fa613e1f650807be978ebd0a8870fbea11cd2cc67c0beb75bb6393d47df364d7ba2677b0eeddcac4bc0c3809cb22e64dcc7a7f13651b6a8a6c1baed702f47be9aef82a32c56ca9a062698e0fd358fe07e1bb3d701872aa5d10f0cba27ba265d3745d1739d296af2aa1e52b756290f1e6a290d4a2bd6e3e57829abc6bb5b132316e64645cadd46827cb1ee5ec4c7ad629babc03dfbcafbfb2b495b4fbdd946033af4f175f651348fb8d930637b3824df623a4d703f04d7e1f631809be952fc5d0b20337d26bf0542cdd0d3158d9bc4aa91580cdf4a67e3672305a40d0b357a0e96aac8bd086b725283e55946e819f23a8e87a2e474c6eb93d2f3dd154e727a8e3f4953aa5d118d2d1d156eca748435bb29a192a909cf19c9e8391d38000),
(192,3506,0x1549854f1679fe9f8e10ae90b45dcd2cb8f66a226a51722a478453be008492f2c3c72b28e4b8f69858a57572fb59ce3650ebd389f8c9f521e2721f0f3ea969f44088d908c530d5094d3634da665d0745c8e97a43b5efa71ab2e949623967e7d173fcff440f7c14fc05092223c5339a298ecde278491d55c099b2ade5b8aab811d55bd89cebab812efa427e0a84852b407f3d2749d039f30c04ace7c4e9f36c3a39fe88624b9f757558a65e90620100cc2dcef4958a975e25ef52f2df4817c14fae01efddf7e0a7d70137eefff0f3da36e0293e35d6b18a51a4910905159f00574a82b86bdebc888e416f5fd2592852ecae9c05cc0c7136a7b5889b87c1a7cdaef4cd9c00abbd321aa700025720c22576b9fa95c9c0417445b6eeadd1745c8e9c8ab8e979da957c73dd192af258014e7d0f4549e35cbf0b7118a941d262e9ee8bb8e520efc9f2c1c26524e52d2c7258a525b0177d347f01b1b4b53a4a9d61e4a1721ba9ae9c34a2a573b7b74bcff39d314fb70745cf1632751cff47c8e945eeb7814f3b59ece0638dd377d2cff05b41c03df4b3fc3ecce875e956fc6510edaa7629c6eb278fccc2391f8fca1c2decb1f0f4588ad9b38080000),
(192,3487,0x2f09b27d2f417f00d3bd7b143a28995e3a0ba207e9bb014718e839fa98d473bd2131a8e8ba2aa43279fa4cdcbef09d784db5c2955f000235e316e17cb18937542c4636310b070368c5c73b602615dc0fbf80d8820377d3b7f05463af407d78559430aa1b549908c52ec644518ac413a1a931c73dd3126331cdcfe7a3e786fa5afe0a8a75b92ecf21b579591337d2f1f054658d51aa1166b4dbeef6ec393923f59e103eeb47cb357a2e96fe0091cf74da27c64cd4f00420a573ee808ba53c010bd1b838575d3537c1b794dd6ef73f14dd4b59d184f87535353a88eaa5232e7b9dea3a3e843a2e7c3a54470382a6e46fba8e879da97b5de4a941f80a1221d7a563f193dc37b24743d1d71012aafa91b542e3db48db28f13ab8a750b73d174bced495322d04e8875e995fc65066a14b655744293aae4aae8aae65ace968623a87ea3d0ef0207a1e66e5d01ac85d3d71e08e77a32c31e98e4073bcff839fe935459a08e3a6bc9e699be9f6f87a3d4b59d2363754e9d3fe0f7232d27c4ba02cc74dcf8fc2e9f808c7e15d0907c28aba46fa8ba22ae3ddee5c7571a67acf123f74d8acab8fafe247eef424807be918f87a12718cddf4920000),
(192,3601,0xf839fe4066fa42be0a7d44c6b67dd0f531aaf82e7cdf06dcf3bd374070725d3d7c1b7ca5969cef43d3965c9cef4549be1e1e6fbe415d29418c7c73a64a769c42e49a9b3ef918c61e2ddffe0a8870d63f270f9bef5b2d3897ddf7adae7ea59fa3ef5c9e81a95c24747b9963a4e7b57b99574d88ba2338f732c273cf61604e0df545580cdf4b67c050c601efa4dbe1e8630137fb523e1e7f36d53a6c1190ac38c8b3d6103843be10c8f7d251f0f3ae26cdbbe08a26cc77c06ef7819df01668e8fa02a4b6f4a43c03cca950e97e5f13b574c3cbddef4789309f9db7594ebd1f3bd283df482fc14ef60377d201eed3bd92c09c3f7674345491eb6527247bc3981d5fc6ec099740f6523a6bc3ad8735b30a1d7dddbf173f7aa533679245ed7fbf726f839fe45295f01c5e6724ce1649338af810afe94d68c492a1d0fe19f927a176b19f25de215950e15a01fc3fce2bbfef4f3820d4c9871f54c99d78ef36285d25611b8eae584cba6e74afa5512e3a4e7ca25cd69b6ddf79c543997eca1fb864b21a6a18c9a73881738f3a9c44de2024aeab9c421bfe13af83a284077bc7c275d79ecca56cd9e3cd8ef5edff09afc3cfb201eff84d7e1e7d96789a3385cbe17107d2390e8000),
(192,3541,0xbbae24378db401bc5a07098474f4a47e70b9d9422809be90bf87a13435387f0fd969cf54b5973e54af435bcfc502dd1965c62a46343409bee98db86a37569e88a92970afc4cb2597318e67a226e8e3c35c7b6be15edff3b5fc150e20337d20ff8ba1c60cdc72cfebd21df8ca08c066fdde3e1e80168bd90f04e0fffd9fe7c46f9fcd1ebf860eb00c30329eea5ad9c6e2f1b8449abbddd11dedaed767b5d4da685fcd20807bd1f08af97bf1df8f825b9f743e09d997fd0f783e055b314b77bd5f00bd3b2b0d7be2b186ef4af2593d21c05bcdf45c495969d587fb84e8c9496b2cbe4353a2e83a0ae025bdfdedd195a40847f70967a268dd08213f88bf5f4eb04f6e8033df3070992f7403ae9c55c9597c311a156a4cac469f0a95f5f02ab529a612f7cd3b907ef8e932a14affac5bd0b12f88132eff0bb5572b0712ed7bfa2579d5eecafb4b27a5acf8bc6e2f0f8592ced3533eec9619f01951582c07a3573baaec392efe812bdfd226583aaaf70475d5597129a5b689044eb53a24760ea129abd2e688e9045e9a8082350ac712997ff44215b4ffc56ce2f138dc41308ddef360d606af2ad69c3e2737c524dff0b79bbd8a53c104aa44c1de048750000),
(192,3268,0x6e0e29490505ef773005f06b4cab7812b0ccfcdbf398cba95a78beb1a5ce55237e6f045a183c7f5900f3900c5daab0338ac0ce6ee97c1a61c26184604c046019c58c385ac90e1602d27fa153ab0353a1f2417d75568aad87d2c03337426d32243416aabaf874bc563602aa76458d1980d811d4510475188cbd8df9bd5faa12d749109e52c97bf19fb4a4e8c8b1d4a57d7e4b99374b6898d74b1dc5a4b8e312aa8464ba55d9f56d665ca9433dedc75535b205a81951205f8933150c1a498ac3c353b95ee4afbd6dc3d1d2974f6616a88aaf6a364806d07008e8d9a1a6e8881b70b89cdf187b79e26eb7adedc7cf8d4da53dbe758e1f37c5e2182b878c130235339e0e37f803858c8dff5659bfbe9e80eaadfe16e74a447938e83a42b0f43a768a5b34e7fa53cf7cdf2b22d92749ce9d11c3438bd65d07425b46e3eb2bc8b95484a4f292ca89caeaa72d8bd174a75550bb4ad038f1931ea0c98b0553258f1f6e1f1e38e93a1aefcaa4c4e88e8ba4bfd085ba99200ed672accaa6c44dfcde44dccba05e77a6e84518bd133ceb3e27179be1829ae0d6b156d29868000),
(192,3241,0x53ad62d4b729ad61b50e56a036af69b709b9d58d71d362ac9d37aa5368bd581a06e563689c1d0dca100c105ca3e506981ab8823a8f330a986d5f70c46d3d598b596d06ca6763d260e151f10d4c7886031f778862e8cd842b78a1f7f6ae7c920f1d15b2e889a9d01e9ce1882d21d9549516d4b46f5d4edfe2de14bf16f92cb521d61e1ccf9ed7750ebbb5d15069418548e6b5a541f62e6a74d890117b506990e3737c4e136cd53865a95034b5d881aa77cd517552e8f0d3afaa1ab7edb77ae66e4cdaf34713894e83a31e401c02cec6446aa9bfff1e257917408538b88a3038660d66a097affc0fb995d4e78a72710b6406d1ab2d48d3af4867834a753b7b8abd5dc5fc0dd524b27a236f78e6f89504f5b7c46a6d0bea17e01f5f72ff07771127ca2fbd08e67e627c89bdc83ebee43e06ec74ecd21b7c2e2ea4ca369a8264b054b9e19c32944c0cca52cc0a52d33afba8f834898a5c34773f8a2973e3c0cf42d67acfe28badf47459dfbf3c2e6edf9c1950ec5217e0529b43b9275f737f59bba52f9bd4ba83c17cdf5504f4219d7dd67c3a46eb7d68000),
(192,3572,0x75f75bf0691da3043cdc9bcda74e18d89e7e07a2d6dc7a68c07b4e50f4ac094be3b1b9b783bbc54d6bcdc2b5741b3c195740783282bc5629fee80da11f57f006ebeeede0d2715230ebedb9e0ee3d5bf87afb2af83b4b9bf86296e3f839ab7ac56f9637b75a45c6c7adf64741be822553605b5c2be95fc1f86e346f8fd9e7848c5c7af3c22931e7847be93596c9e5d2a16d0b76c76dd1d8dae7c1dbeeb8f075f6b9f076fb0bc52a07130d14a84656ea9ea29d0c3531fc20e79e92a9c4a91f2e9347c46e48f81d80e82eaa2c45cb779f96a9c2dde7e58e9b9eaf3f28125ba02d92bdc1b90a085ac42e54ed67418dd4cd1d6ea6b9d680364240dcd9e7a3a2e88d90ab753f37a01c34989c7e8061a96cf402d526facb3da5caa0275f734f03776a8fb9e8dac7ea85bcc9e829d1bec4993d540faa718b9ef379aba4b2db51526e6318138fcd54295550b41540aa6ec607677e71df6d8a1d8d7aa302a87697afb83f87ba48a5a1eb7c57bafba353e4f5f6eaf0772c1f24de667129c6d7fa1f26a4d55be6a3ffc3c1f162ebee8147e86710e2ec1f96a87ea62271765b4a3fc3479b69aa79be3f254659757405b037bfa89b633ca166f40525f7b7645ab86d1dcf2830000),
(192,3550,0x189ac451d13aa3e21cfdfad746554162d5b83c1f1fbebd2534d3d275f6f3f077351a7c34fd6796ae7a10debf8c77acdd5a0b1cdfdb6e82248cdf16a637c647fa0ec6e01e0ee854e9570cef281d2ae0543bc6e751ba65b3a74a6de4709c36f25bea978ae668605f0a033afb9a781bbb50b287aff282ae43db76814b55edbb195b8a4963659a7dad7f35a3c0f28fcf3a0fafbb478349556b1bafb94783bb557a0d30b8efa91a973df522471c783e2e5d7a456938ec6ea7e0d22ba37c84fff9acebf021dd08349fc5666d75b9bf53c4e1bf40675f73df0777fa8c45d17acf4acae81d09aaa2d5ab50274f111b5d86804f5e900f06942a1bdd7da53c1db5a8bdd7d83fc1d9442f79757f2358647ba213958bc929f699a51d7d89fd6ecc95c377afb11787b321b6abd932b81b9e987d03686a034fb6666b4c78af5935b9e79a9cdc275e374e4931cd8ebece9e16d6d52b9ebfeeb7f8a4ed3c768ee783a6ed754f1433afb19785b3a5535c8fafb1a783b3b56d47d7d84fd6eca14e8d329d19448aa526a2d343a387b2a9b247d7d893c2d99a9048f1adf5bf105a1e3969d6b79668f5470c27874f54b98008b67a30e1ac1c27725a0f74447d7d93fc2da469ae8000),
(192,3923,0x137af462f07624a7c6eef920aa5ee6cf5d8d82fc1d934d9eb388e11c262bd89bfe63b146cf0f62eae249ddf24bae91f8b058f9be2f0f6531b3b7da6a0df569537c9cd07d7d8c3c2d9ca8148773c7a57435e3d4b9b38406ad9356da9e1f009f03fa3151d00f0fc337afb47d3c42775f60cf0764e1e226b5e29c3b762a74c7568e863bd7d8a3c1d9aab650ebec51e0ecd46ca17e3c7eb3fa4ad4da0ab7303c86d02a5b15449d7efbff59b4b808f03fa568ba0238fd6fa0a679f07d7daabc1dbb2b719ebec71e06cf545ef07bd53afb10d52fd999b08f99aa5f632da52f47da033af471f07633a487af476f59b19d41a2e21c7848345bd2821b06fd7b5c6789c3e2d60d511b7609e4d1f5be9471c6f5f629f0766ba9f02e87d67a1f679f68ee6f2479fa457afb0bf83b2cd6b2bafb0af83b2bd381ebd1b3c1d8baa320573bf20e5cf6296a4cebec1de06ca1c7e80e5bcdc3856bdc96aa9682985d4f2eb96be1dfd0568e9aef7246edb4f83df3bd7d9b29b4a675e87fe0ec034b6ae29bf09aa353495cbd4d271f1a223ebd163c1d86aa959aa55ebc9b299d7a23f83b04d78affaff15dfaee4292d3ec7187f8f7601d7f377cdf97cfd887a6e034c31a1ab17bb900095989c511b4e94a405696d02e7a2f57ac6d6c4b2395cd7b5b03ab91cf744e57b9e8f88c54e0925af7988608000),
(192,2970,0x194691c4a64f291237a18694c9191d312bdee734e6e28d626b64528daf0c562cd442d4cc9198c9435c2445a0c466615c75269047e7a9692b637170d5ad7973e8d8cb946a5924912b581b81e5ec87e140227984f42a301064ac906bcad9c10a54709407188db59c11731ed1bcb10d5b291247a881a50c568c01490e62965d4a3de2642e06026892184657288a247528465051e2fab5e861a9c66d3da7d25c75a0e828b34bc8031e84110c25d9fe24a4d543288c363291e09d89e68b94abdba22a937de2c477ff93ac44b227fc3568b5426fb17819aaf04ccbcd2d11491360306521a9cc1b182d973628244591ab85c2e6d083dc2d4a074c968ffb893b5d849ac850fb622401e81e91a3431c302917b157cc2089a6b44da709e64134ae9e125375b38a3709c2da8c3b5a137dea8568bd53ad180538b34f4a24348706f9d46284905745f062426096ed94ac1299d6dbe9e852d0d41e1a4a343360d319e9aa17b68d26680e1b619502a5a41706611cbb44dd8da8e1a0000),
(192,3559,0x29fb5387a988d0805008368107875e9469abef80105703e3260aa20223682d315f5c1a54ac1ae0578840c14d6ce58b6a2131c9a5dd84323afee2358e8364334d9d90c89eda643601557f6ff857db39c9b3a4ed2c8726cfc1f41781193e8b79c491c6d8dbd9d3974f2f7a09bd713a2f51b21dee706d3f1f1a2238f583c42c4f0de427239f4b031c3c307f6cdbf273da293125ac6961e1452624706d2c9922efea5c656bf8e5ee390866649f6404b1559aa6aabaa7a2d5566cd351cfc9630ad51559b5629b74d8196f8eab166d59c2a2aaac5562dd05e705166d554dab54d549d16b25baf426a7959aad51385e530660aef867445ab35958b760d0cd54610617a42a2e745683ae9c2b166cd555345e9a43debc05d9ba7872382cca9f982963ba3ade2c94897c492a7e4194dc51a31eb0640a802e99b12ab1629a4d468fcad0aa09deb9f0aaa29aa8a80444f86039ac9749a6ba693345ccd9aac979acb75e7860506d928281633287d00d03edea6ee5c98cd70ca7aed5343422b145956855629b62d536a7b22115b24d1366d500a010c4f5b3d3014d56e835758820addf00a642d668b78473b17d54c425556602f4614fa9aa9cc67863913db2c0c6a8be158000),
(192,3948,0xc46375e80750a965f5841cab2a124516c227900914e37d353a2f8786d354edd889e9d6cf06385f1e2b0c4c7c0494c8db4d9891a564f398e76bf17292a4185c0d16842b31e916a92d5ee4e9a86f221ddcd37b516f7301d84f01585c62b9e9e744d559a4f05c014e2b9d8eb1290526c7457e67b56863ad9b8f3627e30da6f1460cac58ab1260bc6629ca8e5229ae9d51dc1cc7ec8c39cbc197da8ab0a765a07254219a436a92e33a1829286015e865a6032bcad406880aeaa1633caf3b106676eb532a90d80dc2320c282979c5d078f15e87b1ff3a7e6cb4901db47bac9c1ffc6df4700c619d3434924371cc8547e5845e7632eb36d222683edf57afd1d1d2d3c1b0d1d7e8e868e9e869e96b7697f4b474f3f65a19fb0cfd1d7e9696bf5fa1a62ea104e86bf5e10ad20afe7ebf3f47474f473b474f5da5b12c64ced9e0d22ce42df26c33b482dfd1d0ced868ec3435fa3afd3d0d0d0d3d1d86bb4f619e5126868e869ebf5fa61d35e897529a3afd86817cbc594c04f86fffb8711f319bb521e20e93434630d88c28bdf983d068ace76c34048583ada583679c1b2da1b1d2d7500ada3a39faf6899762553afd1d8168cb2d78882d1142e0d0d967e9e8e95fda6b749a8ab44c78c1a62851afcf3558d7e88c616898ed165a14bf8bace9ebb602582542e228e2104917c10499d2d1d78000),
(192,3370,0x1f8b06416901adb06d35da4d128d1ce3491125a2c1c16ce69cfd2d00ec168d130452266873d1c1b2cfd1d30ace7e5d0d8e0d8e86c7433f3f63afd8678c4a367800e7c7a5b0cfd7ec73f5e5d026bf5da7a608196c0b4934045cc94976e80276ffd0c0151aa873eb6b2262943c983cb224ce6b1ff5f5f367c430ece0186603ece8e9691a7cebb69800c969005c2845d3d503880c0460558d3d7314d6bc074e7ec3480d2306cc63119fb001cb3cc889618b49dce7ecb00a4b144e61291d71d838e9d0d2cfa5a00969cbc03e11d0ca98e96e11bd6f803ac7083d6d0ecc3f5496dd37bf48e1403749f9e80b0d33f85240d883c9c5bb8b41fa308981778df69dfdd8e0a7e011600adf78a453b6fbb70f5219d1e1fed46e54237986ead76e7de00e3eec9594eebee008d3f083462e461dc408c6b94205a23a66274dad3cc0a2623f623885aea13fb0371bc3f986eb7b3e98dedcfbe2574fbc3cef99f7479dc3ee50a4240b16a08552e43c41a922a244825e4d873a093cb8a30984333dae9d7785f34bc29e1bdb4bbe4bfdd1c015dd021dc1e5f0d2d3bcd7503bc5b44d76224294554d092090bd90240000),
(192,3637,0xdef1edf03ccf2152efdef23e0cbba4b9c4ee4086812fb83b37cb303efbe4b2f0261e1246c151ba7509b934ee62e35e463a368ba5bfd60dcfc4cb844857be232fae38712d6f00717ddcb568468c0caff1b3a528ff2d6a5f6014b5b01462dcc0a1d71c7f9497b61e5fb038e84cf00727dfcb4a80e4d8d6354ae479258da26c6a8df193e00effc6cb2f140b8c8c5c502e2ee2940b5f0ea4631454e4631351540b437bc5d0370f19f889779514f3405d251019e00ebfc7cb4a80f9786372bc9182692305e1c130dadd53b84c47e06d3bf772f01ea3d64bbeaa34fad9d3c4f8f36fdedfc5eb35a3d27fb04f0df62588c00be1834c300c1ebe0d4af1c67ad2aff334247530bd734b950edc9a6f461d5c0c47b10b0d50ebbe6f5c66c89aa8a5daccbffb715566765c8a621dfc819e1e6655e1252c2797d0c78f73c8aae42e9d0b3d18d756d5baa4263efe2b740d620622f724638d0d4d20c727cc84204c3205c51926b4f0ee1d134d1668d328205a0faf32d40b175e886017362f4a1432d90bde8667dad552b08468262e574b4dcb1732c342f3604e73f0a88c2fbc20ade3cfd9ed8c00046ac90d33c65f636c85eab9842f7fb752430ac6f2d61a336da8cefe26b552509013dd5f152518000),
(107,1674,0x69714f8703630ca6b34945f676cd6300d84e0bd4d091204a1265e254d8944fa4a2fb5b606da13a551d42741bc4da5ed30de5d533244f0da94669a8f6898718cd5b4fa4cf536792cc696abfdb18234ba3a72162e12349ea8118e1211a31282e08b1a361b5bac47a08909281ccab586580e21ad18025336326855182b68434100305e1c63b1d2a038a9ada69866432697b208785aa5bb877a62fae3148f5629cc0a38bd0c8a3e56d8d5865eb6c321305782768a70ba362c9e60c7ace604592185eae77f5371387c6f7260dbe9be88680c0018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part47 : PathN TraceStep 124278 s552.trace s564.trace :=
  path_of_check group47 _ _ _ (by decide +kernel)

def group48 := groupData s564 12 [
(192,4084,0x7d268f8da8efea1cc0811c1c6e33506021998615fe60603363013501a202baa858cf2bcec4199db9a99548610e9b2a185052f35f41fbf1ccbc46423d1f9c5e2721417acc89cb23e9615b2b6ef85dadd005634ae001e1e6f63c15f23d4fcc60d2a2232b26bb1e42b7f1f63b8f0ef6a11fb13dc1decfa2e108e37c71c248a38e49228a3845088ebce2841f081662488b9ce38a29248cebb1683a058d2e48c8248625a66cd1165f6b308535891d07d0118322ce5dac97b3d4b32e83ea070ec92e14eeb249d9d464ba0fa21d7c1493c10ff32e83ea8727dea43d9d399c7e9811b5cf57b5ef7b5aae7c691c4ae574891bd23696f92273dcf895ef739a737463589ad914a36bdb12966a216a6648cc6cd55ee488b4188ccc2b8eaf9cd29d14b495b1b8b86ad6bcb9f46c65ca47c42730ad32c9e6af0b199685904306586c0ea873cd46c57510d4fe6465ec87870f134b09a109e12ce4ff526f395dc5a39e135fb930eca2152e3b8c9c4b02e2259abb9032769a13c65c631d4863a9d90bc75a843d1cde3618327faa308e746da49c0984e6637bcb19a364491e26c7517024a6082c8a582d9749053d442fe73c3da06861195ca22891d4291940578bea32a3371138cd97d939e5c75a694141a6d8bab48e9a8886889e0a431519da750094067793db02cd1b48d1c0f72f100234c73469e17037bcd2756397159a4a5c0a88c3853e9b28000),
(192,3775,0x72f251a0e3c6c823c9e256c60a983a1a4a432a1d16905cca46972ed1df0dae4b8682e61c477511a0dc45a052441e0300e40204cc0450fd0807221adbcb42c5496f144934289a89a69a92b96ed02553a24abf3849af9ef94c746655f7a712735ebc8df0542b0775f564ab0d1f3df5164ce6df346eb1f0045f5329cb9bc7b8fe326e0ddeceb718f1d61da9f825fe9f1f0f6c3d4c3cf0f640f9c3e817f69a579e1ea8c0878c3d31805fdde887ca9d4f7c9879fa7a704ec3a28036302888f0a29cf311d1a8463ab506d11370a29d45fea5e56e08ccc88ddb83ae8f1ed7e00ef32771a3b831c17f8e1a27b1ac2ee0e2f3200d08ac8ceb01b6fe2cfa6cc4ffec02ff13aa0dd493040c6c8551a968d86c79fd20f55da8c07d97f11498639e8cd8d83e940d08206a17a3b8f3d9bcdeefb7bbfdeeff79bcdf6aefb79bddeeaef0a710f972db3d4d9ea0cf33d4d4d8ea6a6a1d7f3f96d4d415d7895d78785864f941fae1eb87b01eb07ad1ebcb0bd71617ad3ba7d50f58582b55dcfab1ec4b320fd79d544a59aca964c9bb0762f6213d64cead3b83bb70859000f4cde058061b4cabc9af655a1a3096d7b1a3785f3143795feaf5438854f1a3b0d868ecf474f63a3b2d2d869ec75fb1d3d8696cb45c37dbdd5e677e2ed96fb79abbdde8000),
(192,2821,0xa5e6779bfdee35380cc1c307ea52b162eba095569d3ff2055c89c635600c67696a33e77330982bd40611b7714d2cd3122c84241805644ca8693334a309e195be74bdc6af012976357772bd69ab9dc14af5357a20d9ecaebd5987010cfd34c1171a62f585e86f3278110c1332f07022438dbb5a1891ccea818f06fb7fbfdeeef7dbedc25c3110d4ad61c98882f645ba67b83150586950e3c3096c616f47978df6fc6373be71e0d5a482ef37bbfdf5614386318bccf77bddfeff7dbc1a94065315a320c94b73e987b12b0abe1d80c57002430c540fdb0703f3b02732666d7a92e44630c56cf3d1d98320e60623181719d0e650379a102224bc180f6fa1efa1e0d0f99e26cf3d8e9f48e31a86431d43590d10e14aef33d809f34684f86f54dc17a91365eb70b52f51a954a5a920b935ab0bf1d985a80f01097fc96c2ba16a354ea0dd3007f9931808372ac853743307716460783b547e51c0096a2d7842ab72d11ea0000),
(192,2952,0x38d2df82e05c818c40bc3994c1f99e4a03048e9ed31af3ab750054e80c1200af0dd018488e95fa816c4115401516e843c467438e988f33dc4c49b3f34b061e06bfe66e10f616fcc27403038c341d52753512ef0ddcbdc45e46a0bcc62eec532974df069465a7322a21768cbba45d8995922e6fdc231bd29c8ac23c08bef4a0bd4312881be623940d70e20b184fea4244d6c9ad5aa88f67cd35b26b48135aa28c3bfc35e0dd84bb05e0dcdd78ec30ebe0306c1be7895a9061c67f13f6a73156f193d94283274ee289477060ea4b16a734660c2751462684d32c6a45c96c6e347a367a8966dd372c4dc352a8760aa13542c6a51a982c3853c56f9520f587d96f39a46b01376cda59eced32870ecda59eced33aa861092d27dc3b30051d9da32e94addf349e84a766c7857ececd0e5b9ccf8e5c12dcc520ce5b88f8e67209169d399d5c6d81aa741d9da8a1cbcdb83d8a751c3b3e95fb3b54cea32bc4db49b6403ddb4515bb3b5b403ddb45167b3b5b4c4dd98000),
(192,3332,0x79a61b897bea6bc8f76d1617fb3b5b9bd2afbd2693449bb6572bf67683870e7dca24825e1ad0e1d9ccafd9da7e1ec25cdbe49c49321c7cfb9e875438760c0bbd9d8e21c39b7680ca49c7cd436480096bfa4f430e1cd48a838090379a79f00f76cf057eced498959ea6d69bbb66a2df67696aa1af30997a1af4940809bb6492c767675bef7e8d466292cbf056ddb2e049d9da221c9e6a6ec13d0e1d864add9d916033751dcc3ecec47aa721e6a1f403dd466339d9d849bd1f4b83ecc4dd8f34fa6c9a875e35b66b69e6fa5553d5465bb818767646809bb60c2c767638d543984850f0e1d86ceaecec8f8dcfb987956e7fe61e500f76c600f2ececb95410d88a3e171d2e0e300f0ab619df67674870e6a6a0d9d201efefcbececba86fefcbececbbb9e079e6990137f7e5767669dfe10e99bfbe73b3b2fefe12e99cdbae814403dfdf7dd9d91e0337f7d8767632c50ab63c6efefbfecec69506fe6e34c305e79aa1cf00f7f7f6f67662c4c4f63c6f9a92f5bd1e3526feff0ececc90e148f73474406efefc6ececdd0f66cef47928d310fbc7c17e01efefe9ececea878bbd5bb3b248000),
(192,3307,0x38e9d943c5dec7d9a3570d3053009cddea7e9d1a201f377817a7438a878566f6201f377867a742f7b64f9bbc70ef19e7db2e1cc313c5c6cf42179b8fa7a745a439b8e87a7458c29b111d3f913e6d40b8798ed79e6470f66ef15b928d58d287a1b8173e4dae1cdc2d70a32673778afa7b17404e6e3f1e9d174dcf59c79b8f775a8c311273f8a72d98d339e619737c38da7dbf5f3852f9bbcd3adb0c5cb7bf5a90139bbcb7d3a3e43cc8baf13398781a8f3b39807cdde8fe9d1f8da696c398dbf51fedf247c3f32353fc30787b806e3e0a6e0c2bbd749178789cc70065e69388dfe6def3473a8c717160cd5f2e58bfb3c72d4372075d2b20d2f40cd400bd33a6299f4d0ba185e7337b01ea831e11ec86c8e1117af1c3ed63ebd4604d40e430d2186985e9972f64de0ca85d2e6f9530cbdb1b9913ca9d50e332b09aacfb59332a205ea77f4cda067d39985303fd5bc827f167f83034fd31f607ce1f58ad97d01f447d52dcfcf1f60bdcbc01f507d2ab95f50c1cbeb8ffc1f54bd3a8215e01d4be8d63964b067de195d7d52dafa85b5f3df616d7d133a70de32559a308b0beb8000),
(192,3879,0xc25f4a8c46519d0ae59a3a1cb9ecca573b4cd630a4ba05ba54be78951a632212a5f39a558220d34955f4423d84b8afb8fa14d1b97d33bb00f0a6e0d2cd26000c4fef9cc2ae286bead128181950f785b97fe0561ef0140656954c495151ce6ce8a23b76dd9fedf519bbde11ec36fb320bb2d760c1aed712a139491b83013d0acb5c7d274fd3f4bd3f49d374dd474dd2751d374dd374bd4f49d417fa7a8e93a6e9fa5ea3a42be7d3f4bd274fd474a737cd2c369675ce879ce3f1f91c8e3f3bce71b8fcef37c8e403fa83ec1aa8898071611175f34b95f4ae9a97258c25ba93dc0578721a9b901599d2ed8c62db25c313c0aa64752debed6180842775cacc5c06e12ee76a21708ed08f671f4dd20ba474fd20ae9ccba415d0222b81141618bdc753d2814811743a8e98b3b2ba0e4737c8e7391cdf3bce737c8e39d30e064bcc1ef51830287a191cf7239be7391ce739c8e3f39c7e739de37381bff83ece1641ca1607314a12ffcd4281822840a9b83c2c381f2eceac299c303c149d97c98106a610302a251846ad368af7320a30e05c5f3a88e4b7481f1897a5e77316ee2e315f6dcbb771b0eee362dc3b4e436d7652e62e414ca771638b1aee1e35dba5a39ef064e2e62dfbbd767b22d1cd0837fa0652e0030d7c70c32f1a44be7ee1131aecc0b942250b8770000),
(192,3405,0xd4b80f47864cbec97ecbb256d0b816bdcc370fbc3e1635282c6bc848c2c3fb81792f78de6ec8935cc70c49a5a88cc914a647d73ae063db502306bd50c58816dc9d177aa411aa5d3897ce21faeffc6757cd2f692bd50c40818b9040d525c3bb111d4afe357030b8cbc43e04ba8521588798d529b09cfc6e0c6dfa1c1019e1c0e92d1ced466eb7ba24bd1b1d7015b0ab8e4bd081b5cd53abf0a71da83de94e4fdb50e64b7e9cd43492e592e92c066a9c76a6c7f7f393f65439007e1d0d050f3dc1c643a327d5a712d933a173093bde5a9c32be5d31283e697212d25ced4a309df39694f181fbfcd97e0e82a3f74067b9cba754920bf2732f5ebd29ca3918fdd4e3c4ab0da61c39a84036f218bd3dba66ef3bce1b754f3dc6e40d9cad0139a589a00bf752c9f839b7d8b9741f88952fc1cd546d27af220cc88d8d4372d9c4f9160eacf961c3d3a50add2161af3c621bce973e386d3cef238dcf71f8fce117d00fe4d57b7666c551568fe4f57b7666c44559e5e24c71588fd86fa28cae79efd77bf8678e462d9fa8558bd99afd361fd76a49c4d686c3013e4dbf7fb3315ddbfad6daa9e0583a54f0921a8718000),
(192,3667,0x3d7edec48607a98e7f9c36f97c435738e7a9019fa8d437d99bad4833e3f7e37666126f47a98236ff27bbde6a6feb5dd59e3c399cdb8a54897d3dc56323a02456f79d2e706feb8c7806752805e98d27baae5cef1f8dce73a78a11405b71b9d0cea54c7aa63befd534766757d9a9b713a643f52a87bb336ead6346f7746b1972ef58d1b0d775758f0e3f0285cba87ac6cf8fcef238bcf737ab58c8fe5f53f766789013d9547daa6bbf9ea90c9e75784ca663c870fc897cde474e97850645a37f50e9d92e5aeecbabafa9471f9a396dd21595e96b3eb5f6b19efbd7afa5ce0ed8e1229bfa8d5abd9a07d4ef7e4f534f6680ae77a984ef711ed1a7aeeac7b91ede0ceec8f68e739079e01fa2d8e100787b7ea1564f6678687ea554676679a384b4475d6fc93f8de94b96bb8c37a50e3249c8394d91a45d4393d96d9b191cd8e448cf37135ce9b67404fd4eaf9e69ead463fc9eaf9eccf2ea31cf10cc463ad21bd1e21978bc82906f09e755a08e1ebf6bc2365ed7c4619340268e3773ccfdfa8d5f3d99cc9e67e878e7f56bf6761ec8b47003fd4f815f34f1ab81bb76388ec5829d911d897c51d90e1cd1a9d9e554b16763f1eb94feb9436dcdf3dc51fae55ddcd3cb80cfd42aeeeccf43778608000),
(173,3146,0xb6b51f67860f9a3f0bb809faf556744a29f0e3f0376d5d33f6dc9bb3bddc31eeafca24b75d66c1487ebb5796278f8f0c0d4df8f0c0eac64c38787b5901a3f5f96af76921fa8d571d99e750c54bebe8d61203145a248d31ef83809f27abcfb33cdae3edecfde8ab5d8f0e75a8fc39d68bf0e79244e6d76403fd7eae8c6c0b00ff51ab8fb33c2a8f1a686b6976863441a1f3c78c067c6d537ece7855df1387985af3be247984be279880cf935587d99ce53cbfea3531f66689bbdc868fd8ef70592fd8cf246b5c1b10fd42a72eccd161c7ebf7670267c545738e7c58f797403f91d49be0ccd61c7e06e7a2f23953ccf8394bfb9221c3d7ed0e1a4116bd565abd9d700ff51ab13b33b1afbfdbeda5b9aa62dd9aa93e0a70f8f74a4067cbea6ceccdc31c4f16d2f3f627ee4fdb7ec96e7f093f50a8d3b339fc7c9d7e0fc9cf8dec67cd495e507c6d0ab42e1726efda161ccf06738ea97af6006af707c04f93d519d99f3d77c27af9cc0b51df095ca45abda6887da4cf7e37e58e8733c09cc9cd539b26b7abdbc287ea555a8000),
(167,3169,0xeccecea6c3f2faa43b33aec7ce038f8ecf12ad7e25446f734ab50f93d533d99e4eef2dc9e5b886e85d4d4e3cb70a1abcb71013f51aae7b33c9d5e4cfbaa871466aa0a7f0b62870f029ceaf1daae5c7d5ef8b809faf55ac7be2f1ea3ec7a8bf77e373ecfbb42739ccf5f458253206f5ca1babdd5900ff5ee007abcbb287afa2c012936d5d1d721feaf6ea21fa95589d99e054dbbf79d58944fabe14c8d3de1f0a64373dfc2984a338653100ff5eab6356cd28ff58aabbb3394d5c5411fc9ea27eccce2a7f343d96eee3d81ee0f6df3fa871f83bd9d7486be97495ec43d5effd80cfd7ea4ac4fea1c7e06cbf5e3d8ba2ae4bad5ef2f871fafa0202b3d06afe0b53406d3e97f51aa0bb3371aa08f8140f5d3509d5ebe4d5cbed00ff5eaaff57abb7e515477666ffabe3988d3dd56b2d60e1a01e4566019fa85517d99d363c81fe0fdf92aebdf1af84e6e087a52ce841f88aa03e067db7f26ec69f33754bc4e5664733c09cd11a87c72cba2a957eaf73421f28a9d3b33eaa9377af9cd842e4dcfd4df5e98e735e47fa8d4e5d99d80000),
(170,3276,0x135e80bf2ca9cbb336ed5ca0e87e22a58f819bf403fdf352e86fbefb2a908adce24238972e3f83f49721e494807d69436a9547c554f38fe5efd5e54fbcb7e33b5dcd2e05192e0f5fbd5afe0f15caf98f6aec03fd4ea6fe6992d54f7ebf7a56afe11a8c4e8ca90a9667ed5cc45e25fd42a3aeccce69794cf0363e091ec815eb93c7b5a10fd42a39eccdc201f6657ffaa7f32057a068936ea8dff349b90fd4aa4eecce5f1e7e9577c1fd9427e7e843c0a5fb0fd052fcb9cd9efd7b447896dfac32bcb4b897693a772ee92726cfd7313138fd7cbb486125deba0ae4ced5ecaf80bfaf559fab7e7a3f4e5deff9e97cd2f08b9d157a92b57b2ce01fc9eaaeecd0a45aa027eb3539f667d396a999b07f54f7093ec3f70f8f9bcd0ecd567faaff38763ce18b73aa377579c1374bba033f5fab5c58f7790416e1f904160baa1c7fb80d2f71f81b7d988e5a84b4d739b3de9500ff51e063d9a24d7af5ff57e01d89b5ea991c2f4becffa409189d1572b7eaf6be14758aea28eb0e1ebe8a43b8bf9eac9b16af654a1f28e075d99d8d39bfd46af5ecceef1de01aa393d393a8000),
(192,4308,0x1eb84f65fd2dd8bbd11fd2dd3fa5b9a3db0c87ea1c07bb33d6878f03df07abfa1eb3ad7afaff413d67cdfa18f3ac2dbbf3ac1e757f34c765ce1e0cc6d74af7c5d7af2f5727ec03fde7c380eec7b5d3f50e171d9a0f6ef2852e6353839254df0f65dfd3b9d37f49dfdfd43bff3a353e16b439e3500307b8f3ae08ef69ba3abc6c71b800e38bf451a80e9b31eba98ff66fc03655e4ec7b0ebfaeec3b2ec7b1eb3b0ecbb028445c5bafebfafec4ebb75dd7f63d8971f31c79fa39f8347067e793e503b2ec7adec3b0ebf95d8f5bd75cab959d8765d6f63d8761d8f61d7763d8f5ecab4b33f433f3f3f3b0551d87282ad3caecbacebbb2ecf92f1768cfd1d76bf5d9da19c62d9c98344b739f9fa0f24986951d67641dadd6f2b95d6992e2d415da23b2e1aed7b33ad0a33a31056eb795d87646ab72493c2b6121a0b763d7f5bcaa52972981727884d3d7fa27402c6a0b92643b1e5759d799b15ea4aa020658e4f6829cbb1216e4a0dd19083ec033175c1da7249edec7afec1c1ead015806cbd672bb17a310cbb2a2e48ebfb102f04d8ec3b1112a13cc90ab5651385c5ac539fafd70b8d1c4ce5baeeb7b2ec2e508026011c68e0a134089afb975bd8f65d9759b822481082aad1a08928bfebe4f67d975dd6765caec1b41879bff4ad8b5a818b8cac030f024b1d7760dad6e11d18725d81ab4f63caebeb4100c0b05341822e45c6a12c539b505d8856bae79095e4f6431ae0ec793d87644d4283c55d678000),
(192,3543,0x1aaedabe7007c9e575e06e612ebaf8e9018f43d568bc7e071e7686bb5f9d9da1a0758b36bec7ace5767d6f59caec0637462ac50c75926b4ac009d634278c7b8b95d8f27b1ed3afe4f63caecb92ca3a1a876f088e90cecbb0e4f2b95d7f27940f177f67b212b76510982e46a0b9221a9878ee5924099899309e3dc49c07caec3aced3b1ebbacec7943c1e01c3501f8ae01cd7b0ebfafecbb200a39f60180ca7c301c3e1aec4b8a4ca34b5a3f35054d188ecbb00498ecfb16661fcc85c924405987b4b37585bb5a2a1b08f56a8c035b16bc4010ff32065084628d5ab1478ba880a60edd00d7976152176cd304d00dc6a5bb3ec393d8891116d2f094f6e23377b74fd190480c621dc5723b2ec88774fa8f05d7814e5d675dd8f69d66ec811bb3d7f59cac46e9901cf4ebf5ba40269cf4b33b41eb2a85051de0197626a31d7f2ab556b82c026b7c6a1f13afd7680540f8234c4507473d7f69d8d64c587562d470113d9f2baceb7b3e57594e908261d244f06e911ddd2694e5727b2ebb95d78865d8d3dd64d79cb384f8254340ef9e4f63d781084577868b558f0de4c5c2dc3bcdb87e1a1c1c810b081620e27344c8e2400b04d132fe2cf3462bfd837000000),
(192,4322,0x103e84c327a541db706bccf90eb71b40c30985b838e27d57b49e5fadc6ad01cd3abf4c0742b6b7617caee770d14df0420f5754c0c5c4ab1312cd78b6f0b0f0abc2c3af0ebb78659cad62576eb7fdafd2df061dac5c2ae9b98b5613fed895b0edd7863bfcf0ad5cb7878411dade257895f827be625cab0b16de2172efb75d5878d55b2ddad785895e105f9c2b9506758a6624baa69a4dabaae61062f2625ac32ea16dd57708b9f5b96c31462da6678c3b2d15b556ee5666782e5589561e1d58b876cca2b61e834656abbb6ad347ceb5862416af16ac3399a0b3c3b772d5ab85bf42cdcb65e1171708bc404b78b6aabb8766d6199555866f985e3cfbc66e0da43be57451c92be58e48a489e0eeca37c4f8cb394513e2886fa7772161ff540cc4c4b78b85534985b1aea23ab09a1816a858a0df5d58b729af0b16d357017da825b12656c226c8c156d8b5d9c41619c5c3a864cd91e7670eed56b1457156e25f2d825bb964151a9034d2d8bf1ccab0d835c56cdcbb2b56aed768c01118b7883536be8658aae36ede3b96ea2ea92ce197ab096b144a22ddca4ae30ae8d527d5056e4e30f09b530097480511629686acd0da6bc4c2acbe201acc63618de2c5f2c3c14579a1f0a2396bff166c471b0f01280f285204a241d113a84ae0731f2c2383e120463060930c642351ba98f2c3fec815bc6f59e1aef7e33ea78aa7c6f33c66568b252be378e584077fa078f58a32ff3442665ea036bc46c2354408cf920000),
(192,3875,0x344408c497966c4a2101eee211e0484ebbda494a9b98c66587ffc807c5bc6b6c1ccf1ae0e1617ae78ea84ec3c790ad259abc311b25d3a6a88c01fcd11649264b977027dbcab02730c3a1d3bc62379963169e63e4831f134ae6191ec669552b5285969649232b734a97545183bb83f9a451b5e8f469cd28d69536dbcb283a6bbdb19cde93ba33dbd77c806874a120654939e1220bc71b52db14b60b516389fb4c48807e07207e9e07d9797571c6464a81407d52d4e68d2b161ff44c68e01fbdbc9d4030cbc8f2f5cf28ad0a7fbd6e3ec45ef6e3f4f85019fc5c697da4c6e97f7bcfb321e7d433ee5c6b1ddf2571df750055485401f86e3bb3bd03b2e431b36765c87c2ef3aa5ff27f95331a3ff8145295ba06533d8569586c432b4885aa20e0619394c168fe12fce0f5e3f40a3f7fff8b0bea78f07e07dc90ddf781f6db07d1336881d07910bc731549085107d31ccd816f91f1cd08e6a1b3505597168e983ccd1e2ff9aa15d58c15328e053a93f8d702e81605bd40b21807786832852da5a73c97010359dc2c018f8205d3216c9268526675f3c943cb9658ccdd89c93075b52579ccda75a783b597f22f6412812192e221a8e98e97946b0349942cf0c3114c1546e14c1b4c56119439b747dc17a76cd8ba6108853c2426f07541610b2187a4a249211bddf0000),
(192,3642,0x64a2788c9e657d0a8475343b6a36aec568c86ca5c6757467750b7eb29841013b3e22b0a57de5c642d42e76b4bb9f0aff7323194d809dcf65af8d5d7c67b4c107d36eed43af20387678daa15b2f81a4ae3b98b94d41758b21310a40675ab591116acb390c30dcb10bf6f09256d0ca09f2b778e9114c1983b4db2e94ec8a710b81f2622ac7bee5289b55cc42d72e262daac6201ade864bfc90a8e636e9c32fc82df1a01f402b2244d3639d511409a349094390d6ab720358c74c730a6b2d52e5f1172b25f125c141a57abf805bae9aadd3895544f4aade15aaaab755350a3cd745623763528c90e8451858572230d525dce259b433154846d8e6dd54a30ebb36eab661db8cb5d21662e581a3fd65ab35d54dbc4a0afb8bb9f26371edf1da43c034462b184a88522a3b5241054395ee2c8fcc10bc91a11deff377900ef659fc34e97371365f5c6d4b10038108b9546f0178ca5c84c6ba4cddcb027129b95b05b990b600100b745db64d08e933ae47c38d722ea75c31256c66eb012a10afc75dda8ba24b9894975895d43b71815ae2d56c8615703606456cb0f8b58564ba5618c626edca6a506c7bc971d46ee4e932ebd0b58824962de25bad81ad68b5a81e0daa41e51858452a2dae0000),
(192,3221,0x5554c064ada92e6569ceb270ec5c0f125f04077736ed7f845bc3b1876681a4461d81ab5b129b569b7b8b76c6914e1b2b76b0aab6771d335624c6fc01bb1876aec5ba8c38c3a4913e54d65b646ddc2d4e14f885a3bd5e2d597958c3b067a2e503a4b5555751dc2fd99773e58387537828d4ec587f696b14c3f3550b2587f6c6d0298ab364da6401d8a3354ee55450e1b438b9846d5916719ed583f20243d971628abc5db78dab0798c6d580a46d5915e19b56140836ac8c7466e6e243d833e316c315c9cecd58d59b34b86539896718b4304b00cc92f160ce2ade906d660946540593fa285674aadedb04408dcc78421f1b758c3adb7522f73bb6cb994b75ad5955ac34b6c81a60b08c6299112badad1ade3755f886ea32f8a6b364e9b1556361d34e159c2a6d5434fbb381b392369c2b18410c516c8d2d74e1d56ad535db321155638d1f4a12936918aa90a47779d7668b8574d772a89b1c5ac21bb4dac6a5b76062ce1555f0b76e6f199a6bedbb4047b278913db36b7cc09c6adf314db756f98033adf3125711c31d6e915e32be2dd24f72a0000),
(192,3212,0x38452013234c42bc75cd76ed6374736f68c2c4180cdb2ec2a9c61b09b883dd2c2c56e9632f374b1a9bdd2d54442a692be236e2e5aaa728441c2c03fd5c338130dca4b6897e34d15619c69889f090e0513ff817b3ba3d4452b4e0e6a1c0b136edd91b169c2b566d5bb7688898b584582dcd9aed18cdb2ba35e5536d59c23982922215040bcd566d13766e75623c21b50de067ca8131d34d92836d5a735fd3845dcf9700dd4041dfa95010c77effcee69bcd50124701b25d0a6af1208ab1b7f9490a2c79aa030855bf4ea02059d55011a0f07c462a0fd620fecacb0a460e1678a8aad5766d59b76f0acd3241a49ce4ae061a49d8635255282b17a09a11ac26d746363083278973536392a50362a4d372a0a0b50663086a632e870a9577a7e7ca288768bfeeeb787c470d86a19f90857aaab39a08fd879fb8691cd5570c73d3f2cd8c63b3557050555d1e6074aaaf23afed7cfd525b25d1c299b5ee6f3f4542c678766cd7630ea8b049c4858568a4bc630e0b0a153a39ce1d384344540fb44ad0c51c21b86b95299b5682120f08d66e256408a8000),
(192,3538,0x59252d76f534d38c3717307c8a64b5864c215b6db6bc5367e79ad524dc748f5526a52699b4b23c10cd5491cf94110dd31e37488f1c5d2d26782ae37b10753d12962c3fb2b83edce6995d1a8ede2a64f2fb80bf202ed388f84cecc61fb9fa2c08ccfd4bd15f51ff957630aab079d25b9b01c3862963b53876ad1736b35dbb26ca2b0eb59116311c7a11e64d2cb83235254359462c518a619998b3843d010d86245748358b4487628b86bf952de1a29b42a6e73af643902becfad2bf5ef47e767d697dff26ad70ae8c3c2031292974473a00e068d16ec91525bbf0bf37d6bd8f62c564cb4ee6c7aa66032b54830420bb5c56c8e18aab293e3bc80d6b36d61b8cc2b00bef58c3491a8bda3956d9edfc9c33fc1414f776603ff7b7a5f1b41fb5f4bdd4c50df7516b08ddc5d175b33191461506fa78c2b2304a975cdb4a4df92359b6158b76cf10aad89825367305c09aa6043428553162ce11b141ce63ab449de69a70cef35a744ad3e17e641cc57a3453f636d17838aef51b0dc7e5c51f4fc700352f2ff15067fc3761b11ee038c15ebdc7f932484b21ee8152d7ba0f89f6258e59a1215085ff2cf33e69278e79a42b287df68a47eecb99e481f75d8000),
(192,3311,0x36c65a6934d24a4791e6d1cd14e5d653c709a20c219f2b11c24a0f19856036a8cce19853bca96e652de9e3387bc5ad6268e30af39a59268e732e164bd1eab28ec4f1c8670f6ab29c0fc458c5d33c934f24730937a85de049a49297d308e62daa17c61f7c0330d80e229c2a0d0a70f41c4d38e7d744b1511cf24a75da72cc41359be939a4194098f2966709278a4985f66396216d1041e432e4f9a62e085794725134ac39c25ca5329108c5fc4db5c535975984728af020012604899a3a0ba89e009cd3992ee50ed92ea51f93e14e67c059e5299b124cc24144f9bf88447310f5ec7045445562a3588c6a16ce16128560a5b8a5b54cf18a6df22c952983647f13c672408523004824b4cd44a83f674452d124c759ce36098a79d89a048058dafa885266c4206388bb12185794f3168a1683234ad40520b712c63aed0db85345b41262380118c2c08cf2e436341e4600caf825966a248e590bfe01e10f9d91290ce673c52c761e32c5105434211689a5b84c928269dc04d9b9baf4a7ade130977c1adfbade8d80c58045b00b7a609609e0fe635f2ec7f37ab07c06890204130000),
(192,2658,0x35811f07d4c924c020139ab40e530ac59a9301927863528254588d8534f8262614e5137f35606042d51e2854070258fe61e83899dd5072a46cfcca0c554c68cce82c34c9e9e64087816db7de01822ee07b40f715432c74a888bf012603cf948d99952b5296309c0560a8a670085767013302d01b6ce59653525197ca40e1a6c169b682dcb5f838652176a9186ce0a26a2384702e2a0bee45d5a1461d83a8b4c53188fb832a88804f1d9b73219189f42901131405057e11fdb0dbe189c2d8a3d0b318100c6c4288084f465a21645354631104114e1171e7067833ba69804e150a256bcce62d290cd6534288e53ba9ffc79500425c02c61f1d623906b586236b935c5130b39c731b0e3a0d4f2a09c92116218d4c175cbd14ae49a39b0592438178c0a6262040f128fecbab1969ce26c2dabe96c8e44ae39125e3938e35ea3c5f611c29afd0b9969ff4371988630000),
(8,130,0x1591d8415a135afa35be467f3eb7a3f198000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part48 : PathN TraceStep 80253 s564.trace s576.trace :=
  path_of_check group48 _ _ _ (by decide +kernel)

def group49 := groupData s576 4 [
(192,3919,0x35945fd74dcc4539b9511558a8d6231a85bda56110ac351a74299e3665052c953ab32d3f3cae0c8de6125f31c64f4597d8657e6b4ac2969fa1501ce6ab9ee63dcb12b5ca57c9f131623a6ce56bce7f23dc5928d5695946ac485da532725988158530e432324f433d0f798a1f726c4d6bcd064e7b1cd3a7345734b8010866b248d70a3db8685b4321f491b22445b56b4bb24734b7085e30232252dfa35c5e14cb4b5cda45fc88f6b50a947c4913dce165d65c9716c91aaef03f42bc4776b0b64a5c742e64c5856b285207bb169a3a8b803b4c885e802b85cf81a5c96b4bce1a3da16626a807b17910ad18b3909e66e3c7180c8894041a9db86a5feed159fd412836ccb3d5a598f530303534b731cf9608202c5d3a230953183bc8e2eed9efcc1b6346b6256c06636a366ec3c18152cd0e78af89217e1f724448d292797a3c273a60b31e1b0be591bab4b69b59ee47b4f5b39a6e2a20eba58af2e2a3c2034848dd199e5189259e5a8861e5aa8e48da0cc213353192f1b62291185b646965a201e06ece56247139afe76b58fa05e5c216934b3d1ae6978909432a66442e53853032a91bc19d341c1d3c4f7a97c80913523a5e686d1aa37a492f527436d7ad0c1e797c10ad2a109a84e4891c5523c44f3523023df86e824bd71b4b8c45ce01ce65d5234bbe0e6162551c1d120000),
(192,3766,0xcaf4fed0a5f402532c1b20cf397dd1c46f691f80ae343ec94ac7da5a89b2152a1c489bc4518e6bcd1451e497417f206f725439289b441a5105ae109b68a0a6552370849acb91121738804336a231535bebd9c88d1668553254be28db9c5131ce94c90b216d44ce644dd30d1748e691bd85a446b822631e0b9211a71048768854d32c408a561a790bc98442ce457451a325bc6eb1cee379bef439e38e4846f448945951b59d6584811444b4d66b5c62c46793dbb24f1efb5aac45ca52ffc315be14239be1566655d1d48f539b6b1556b4d401271d2e356ca4885f0fbc9c408415f6fbb05fa0371917abc77666898d892e811b9c057483171c2c7c23727df408fe7ac737ddf9c22f959aef755b80fa1780e7d38aff44185708a48a114724523e11491c723c952283e43acc0e4272c724641a505323a4b4fdf4ce11974659e74c7f5f9be87b8981cb44d44d0a269a89e6a0e7fa325344b4427b10a63a27b134b3cb3d8a2696c4b39642cc13e99ac4f1cf66624c7c12cf4494cf08533191b4b0a273176d3096c4f2c299c694a7330a62f3d0a21416924f2cb6df6e596784d4154d304c8e544d3cf399789ec197da5dd04a0b7a9405dd309e99289e579c9b33c60214c666c6b3ce026d351627117531a2ce3a616278098c5320000),
(192,3317,0x68f88f692da2d12d50351b1736906595cf38cdf24b2d8b134935898af2510b01bb22624d40afa9c30cc945229112cc291c52977285db253342900622ca6337958a279e05d2a1ad76a639e616bca52f2a10edb17a208d169b11d258b49451287c56cd4b39acc0b8ca6307f0724179d2d417080d5be102770582fde1678599a71e9d96a2a900b4d3d52e7bec5656034280db329259ea999265342c4b602da98c86762726a4e1eedd7a4293121b31b094530346319c0b1134edc02b0dcc58ba54b035b6e96649e81c1ebb12d14179808640c7e29e99662d25b12d998d42d2968a0c5864028c14ed8cbd9238bde06b70f69cb60850486559ffb24f54f187ab17940816f22f1c8961b10896c8c64b802d92ad1815522473f3cd29904f864a6ece1bc61b8c9ab2b143ca3ec0326242cfb14c09b9a533ca86eed9b050d7b70b23dad2c0a96e0e3a8415a8a24094c6cecca5d125813e65a5d73da9612312062c497628505de9914ce1065397c462009b787558e99e196560be198d326ca6b258c942eb0f478b54bbe6af28c2715661a50882cae836a705b5646d8a66e4c0ded497db60000),
(192,3299,0xce050d7a70ed10b34b80ef5344cc77ad3ed3e2dcb54f2c806aa73530a8869ca0b2cd49970a664aa51c98cde1d438ab561b6e715794f02c552c8a7539a9e8d26075354f2815293349d4862654c762c4a3154ad90d8be99a02ab17223a5c50da884d48f159582faad406c58bbe62172f5d1698b8c8f596a521032a6892696ef9e20e498a3e84ff2628ddedde392c0681191ec649cb503e6be954e66b10a1b8468de7eca2f6aa00001c0fa70cc24912a844e199bd9b0bc94153a8049a904543429c5df643353c1f3c33b91df5a19ef23bf818698b1403e9b72edc352a0107af0d4a8264df2b86a26ea546d2b3cdfa486aaa337bc435c7885fb986b7440fb886b7478eec35f576fb78f1625288765234e6dbe9e256df305ee83313a218dcfc544eb6df249b9276f6f9b17883436f9b177ee5c6df162f14a9ed76f8b179d35fbedbdec5e01a7676f724c16f76a0f6432b679a2199ebc2a199bcd35b5eb837c343922f1c34380bebc34b91eb869723ee686972caa869a90371c353963f4a1a95009ce613dd86a543cab9583977fe761adcde2a1adcc1f64358cea2fafbbc348000),
(129,2692,0x5a82ff65f92c345a72fe86434a5efc34d6c35fbce1aba5b7dd8bd8a27acaa899378aaa292f4a876f83551e92fd2d52f4aea2e56df762f22d4f5fb7dd8bd5aa7afdbeec5f01cbdbdbebbb552b48ba95529263b77eae17ef3cfb7ef66b7b299c0c83c5d981ec4b16f573003c13660a1b237ad31313b91bce5b9d98de7321f4e37a9ed7c28df528fe9d98df72b21fcfd3f0432103446ffdef821776379f8217efb8de744ffc846f7dff82138dcff44f82112e7b7ac503d9c36aa1a37886f719ce1c1502db0e5f96f95cfb3e096e98ceef8257761bff4de091fd130e1f19e091edfcae9fc03c12092bdbe12b8f9a9e0f4f7846b2d3ffa99c723ddc28bbf98a2a43d77aca9e6332d3f81301c71d0e15fcd1d2fbecdeb63c08eabc951438e3b5c86b11dd16272531ed3cbeb5e19dd9f2faaa4ccfb3f2faf77c32fd9797d5ce1fc0f2fafe5bc327bbe921f7ff0c9a8eaff39f8650000),
(192,3947,0x3497ee738b153f13e18d52e380a09d50ace217ade5e2221450d515ad6f83f2f1e3591df85cf7df047f8ff2f35fc11b597e5349cadafbb42d3f046fda7e5e5f17823385cf97f82338fff92782358bfc3d3c3f046af341fd54547b5f48d1e27eb8777bde0700c00238c07a014d144f552016d54f452f75607ae54d1667b05b8a2a0271bca98497c9668aa8a66b14d8a29b30aa72e2d5589a923b152645bcb458b0172d6acd894cf459a0d6e071ca9aa8a2c1d516673b826344434cd53d9720e3a8bc5699ff2b345145932a46b45a9c79fcd4bbc1f5ee8ef0908a945d5401754090e0221183a6590ab6cf02b69926282965396b83594ad74329940ad2c0c8194ccb83ff960001c6a83655644f94e265253a0971a817d9553d8b13684615b13c6a50a897313d225075b0ca4b410b4d628aa9733d6a934c04ef3a67b166a9d8bd13d4683496625aa2d4c082ac0280b0f1525d22582ff442c75612ab02b93f66ecc2b829e0c8506b01d4500e96f27dc78208a197369a69273aa2847824430554132835d2c5ba499ac10f6524395926f8310bfe44cf12237564f2409bef0e28a3267e279f6e52442084f58898a5bae8f555cf27cf13c9caf28e32a1c4e713dbe623f2170fffa0f2fe70420d27ba89b5d658ff1a579d23068b362b562316ccf102638234c908eb5788e2ef6af94453b622c8000),
(192,3489,0x8690510aad0bd423dc024ba357cbe74af6503378aa9d4bf56af31c921abcf7e71f4801a16e7344d475c22c71794ec00e4ae3bff19c93970cb1ff4ca1966c4d45349b062b353f1a99cf250b627aa5b14da9e7b04d5ad666a26a990130f55130f5413368b360b24d2f22d9acf65d279a69aad50598b53adb582c34275a50809b9ba1b9b101b0fab64d58b8561ed56694e740ac3d48caa9ca39d4d96279aa80c4d9626813653a54c7d9a97ae248e7b11cf293482a9e5413805398ee6fc6c819454167a3ce19a273ba642e0fd0b0f0ce3b69a49bf8e2a269ea4cea0498e0fdfe8971a8bb1263cc9d1155117901bc7260ff94a43e4b05858455bcb1fea4a055412242a438a2972249b53597228aa80d5054064899eb155211ab2e46e751d85e4589defbf8b141bb599e3baaaa6b4b62cda0cee429a66a4b6a945267ad62ab33148ada1669a1c886d4d15505c0587567eda2cd45d8214c8f56aabce289f122d245854c19c76278e698d7d3a9ddda528ada83a9ed42a45ca42f8ed0b3a4aea511589c91a190a920cc288ea45a8dcae2f22d53befcc722d88e4edc8b7bbbe017a03c30d4b7defeb0b430f5ee9d3ff154e30fa416c94c44720000),
(192,3091,0x4356f00a433de00da94a93bd76f6be342e7394f39504ec17fd13e2b534c293495671c4306854df4e876df0415313c97c1b4f470251ca0ce46d3a38856455214a33a7e063951853d131937c1669a52b03b55536c2a73884550f1603241881c6f85d3e308a87e1be389541d83b189506f71f5ae8d986f74dc71c4354a5c78b8873f0d92cda72a97a7c535b78c82cf4c0a35c4b65b1335169b44f51d871316f371450230d5f566fb042b276d262a76f46349555f6347006d63e49f0e69e7a0a949e9a5be458b4d2a7b46cd885a3bf494e646c5d92514af605fbf148399ed8ad858b04fd8bb3e8e21aa02a9cdc43afde462919cd0289286afd71506b7be29f9172e93c0cd6d2e0f816009ecca2c2a15c6f4584581a6ca713636d57178a7c435387d010e391404c625a8246e25ee0aa737057b9dc4d8647229e9de359150d39d73592e3216ed4296b00ed5ba50bd8602ac0b61de646a02c2cfd4b08abf4f70a6ddf76e16129171dbdd464b83f3cdcbc48ca5b5ee5e66cef1521554442a9de2bd2854c778a8000),
(192,3993,0x719311affe38f100e9126286997db941cd523650a91b298b6e8236295282d9d9526f53120a7bb56aa45aa504aa37558b15148b453456ee2fd3c318543938941a24841a2a9150c916682728ac92fc48675f18872de53e25a55c64d5223ea7bd22789a9a9756e9b1096fe591f36e9fe9522c71222d6aa45aa4e70cb049cc3f127308fbbe589e3939ffcafe227d2214de1e255d0f8d2c54f8ef48e1e2fc9b407faaf2485883056f98f01911dba88fee36984b2409161096395c436944814df5ee3f1998e7a322cd44e2abf72dd12d2d22ea5a4e714ad26e02d76b8b9d814b2961c0a174b1f1cb98acb0f0cb4ab2aff961328f40b79d896109250582cdc5acca6fb772390166858ae259fb285b9c40cae5bf89a77c2b4aaa9587cb7ea62e54e5cf9279e6a0a75b1340b216798ec7ed583602fa30a272e592c164acc5ae4a63a4a269594b13cc592903a33b160b93faf4f535750d4d5dc0e203565f7b85ab4a137f61c04f4c9ace0266d254d4c5a26986d4365896c169582f9b6f92c84780a83ec78cd97ca57e83da6df3415e30e2894dd72d496dd071f948d2c76d7b64f9292de29727ff74e24aadb6cca61ae1f66d99cb16a4f0bee789b3fec86b1b09a223c300a16ea0b3492294df82e02dae7f50b7b692b364b594953fd256af08f344d337f972a052b847707f52c08b1312c05295ce770904278000),
(131,2424,0x1d4a7c4b34bf3ba65a2c05325888e1754c4b4e699a72127496f5a5d0b687095a1c4f0cab0719137e1dee27f61c1b70934c40e993c4d45e81ad9bab0760dc6f40ff15198a1d628c962d17d1a28c25153a7460b1727f269b3ba968eee60152c7bcb82f2ca5471cc8e4b3137cc883af4a6423b8731e92e4fead5b15286a77128b0e776ffb265e944d38600d0c632dbab65ed975e256f1ad76b2a86d464a45d11e46c0325b34e18ee92e021b06fa51d725c9fc3b1b0689af71efe55f5b9b80fe7965acd61735fd1f3717365719d51cfe2dfe4dc82b189a8181d4dfed9ca581269c715cdae3d65c9fd3a604f3f34633ccd1faa794ac73eb901d5c7ae107b83af8f781c97329ab5bf25c9f0703aa7edb6cea9e03d6a3d66718e4fda15359acef036c1bebb866ddbd760d6b875d762e4ffee98000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part49 : PathN TraceStep 255000 s576.trace s580.trace :=
  path_of_check group49 _ _ _ (by decide +kernel)

def prefix50 : List ℕ := [1000001,1733319,1733328,1000003,1733337,1000004,1000005,1733346]
def scalar50 := prefix50.foldl takeValue s580
def fixed50 : FixedBlock := ⟨1,1,6,824921,1999999⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part50 : PathN TraceStep 824929 s580.trace s581.trace := by
  have initialPath := replay_sound s580 prefix50 scalar50 (by decide +kernel)
  have fixed := fixed50.sound scalar50 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed50.finish scalar50).matches s581 = true)] at fixed
  exact path_append initialPath fixed

def group51 := groupData s581 1 [
(1,31,0x349918000000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part51 : PathN TraceStep 2 s581.trace s582.trace :=
  path_of_check group51 _ _ _ (by decide +kernel)

def prefix52 : List ℕ := [2000002,2000004,2000006,2000008,2000010,2000012,2000014]
def scalar52 := prefix52.foldl takeValue s582
def fixed52 : FixedBlock := ⟨2,2,6,499230,2999998⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part52 : PathN TraceStep 499237 s582.trace s583.trace := by
  have initialPath := replay_sound s582 prefix52 scalar52 (by decide +kernel)
  have fixed := fixed52.sound scalar52 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed52.finish scalar52).matches s583 = true)] at fixed
  exact path_append initialPath fixed

def group53 := groupData s583 5 [
(5,497,0xfaf6130c18060833d77bdbac4f53f52fb7f17d2a4c0361990f1dde46d02acf2998323f1bde4610d2f6bd420cf2febaa4246f90ef231e77e0dd619f93f4738000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part53 : PathN TraceStep 666672 s583.trace s588.trace :=
  path_of_check group53 _ _ _ (by decide +kernel)

def prefix54 : List ℕ := [3500008,3000015,3000021,3000027,3000033,3000039,3000045]
def scalar54 := prefix54.foldl takeValue s588
def fixed54 : FixedBlock := ⟨3,3,6,166659,3999999⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part54 : PathN TraceStep 166666 s588.trace s589.trace := by
  have initialPath := replay_sound s588 prefix54 scalar54 (by decide +kernel)
  have fixed := fixed54.sound scalar54 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed54.finish scalar54).matches s589 = true)] at fixed
  exact path_append initialPath fixed

def group55 := groupData s589 11 [
(58,3392,0x7d36bbc97e99186c0c011021a05423feff50303087f8f359b0343a20e5434523fedf502054ab5d154f2fff94a7bff9ce40863c5f9254c12727bee53087a4f05881531d93e8fc165cc33f73e825cc33ef79497bffee94953c77a39c7acfef2a0400d64f21ecdebec7ece119c7f2bfc52a6cf11e495bf0fe21990f9dd48485247f37a90744cecc20abec745824d45f162983c5e89a1a34da8684ff8fd4c6686f152beefa93f99d4b0cc87cdea590b8bfb3d31b3d27c20c361b5a3fefdcc8f4f4a76a4ae6f2838c2423fe1e98db1a3551923e6fecc982644408490ef3f5da0d08ad28fbffdf14fe3bf0cc843ee446c6133cd7f94e6843edc4c61becfdc323433324f15c40180ccc300287e2d1071cd1c20f8409ffabc320610ffed1d13001f4404ac709d91581c217cb3ec4b4afffb3ff0f0ca4b3fc2fb66cf9de64c791f33227e5fea61aaff89eae5db7c8f8a80d86bffbfd4d814da43d9fa608ac267ddd187f2f0cc321e6be880d6b63792798fa220345de48d6be3abbfaa630d88c4426f96fa2151a43fe7d3062a133ef68b030d1197c3fa11144bf0bbe8a1ecbd6307eaf7d04086cf9bff6aa02298000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part55 : PathN TraceStep 1018332 s589.trace s600.trace :=
  path_of_check group55 _ _ _ (by decide +kernel)

def group56 := groupData s600 12 [
(192,4820,0x7a2ea3baf20957b9fa72c003401270a1875205893332c7f6650f7990ac690f8b900edd34d54554d24ff8191518323ffbc846318a849f0f220010ffbc80810d647327fbfc80d2d55c3ec9536b2299cd2ba10ae89074e0e0c8b6a1b188a49f08cf2a306179ec147f835623c8fe26416bfd8fe8961f1b20c87dbd60f73f7933afe0c1998305f27f9caeee2e2dcc6c3c4bb8b7316ee261e35cc5c5c6c3bb89770f18abf51286d13856f25bf1f666fd12afd4cabebfe10b36aa267d9d64fe83c48556be9fa6cf4db374643ed6b1be93d4b11a47f6b589e53fda9a6cd449f63580e8e41e99d68d5d20533adaafcfa2d69e66829aacd2f3f2c11bb8c95966ab4d0301b854f3ce27f7b5e6d167a496525522ab35979a8dad1b98037d10130b52c0cb2b2eb35d244186d0862820197d7142c2838cc2c5eaea0f31a670ad5260bb4260c315acbd643a482797869b1534fd9d629dab353cfc30e98764a2d5565f742002fa04d90ecd58b6985d2aaada05d2b25b6cab0cae83ea40749297a5d95955aa39c298e41daca70d5576a996bb508c0f34708430f34844363cb355a8dfd2561aad150a671b1e75e556451374916a172c6aad62e61be6c0a701cec78ca322c7a2cf4800cc9876f878c6a27d3b9e27f8a55ef7ef087c0e08f7ff5e34faff09409e7a6049f12db3df7f2a68dd0f8b6dbf73de07b5ef24f876da6f3a5dbfa4bfbbf62c52472451937e0db4134b34b09a1293fe05b4397676e5efeda3218ee311e4b1daf259864f627968d1071d19d99a5591575beaf1cfeabe38363099f12da892afcbe66cc17f1a4e3b6e6cb4d44f3b36746a0c21fa69321f4d80e79e899de8000),
(192,3980,0x5a70c36687a5d1a5e97a586d423ffb340a5112c2d82db45e461797e865e8fa8ca9622fd675694fa2c0c8534806aae002d55fec2f15e6fa2f561a6be07dd09e63d518f79e01a9d5e1f72cfd1db28400d0e1eff0986ac0c53466dabece7f37b608d2f8c2c805a818591800cd37c791dd78b4bbe8ff3c4843cad0cc2393dd50da4e32f29405baf02c131725f6cd40e89e11a64193cce6fac793b990f1ec06363b27e8a1a35aae56b49fe3e86a235ded1404898c91793acc3b3539e3150ac5c744061a49890828bc9198578e0ee03b5182ca1e8181a6c9ac1d9792a158dbe82322e3d0525cc1b4580c0cb6a14bcb2990cbb4528efd0997077d0b656e7febe1c0f9bf7d80d7ec7513867f1ee5be07193ea7441818bea0e70a005629c3ccd4d3408618185c4f7bfe1977e1ee5a2d9ad9f0db39c708f8ed7003d8ecf67a7b1d96c76440070343363b2d9e96a696cf57615b4e9ecf67b127fbe12ee2c4b972e127c26b4ee1d38b674bb7206cb061b9816cb06166085611c78d3a2492ad48923ab520f6783e3c870232bc3c2c3aebc4af1abe0d75abc30c7b750c6ae69cf57d889e4a3171ae334c2034545ea2dc0d9e013408b1dcc6c56088abd13dab97fd86b0d546b850494eb469867a8b4698d1fc240fb250ebc240fb36c0290f88d6205a22b97c11678c6c500605909b2c27413bd3631718be68d0000),
(192,3900,0x611bdda290ba5848ae7967764acf32069e35635562a4491d1da0f63b0eebdee1a73005328000c4b04c775206a60eeced4dbeb2535037aac40f0045b1c2058124269e0f0c098632cd81ad9b30d02add34076e5062603cc28f85ae94783d2c015a8f868b8666ed50d72d6c603b0648c076393c06b4fa980d77b6fd815d3d1015ec67d219b3c2af4ab604bd8afe1a86c10f7baed8df703630a9b1b1219b1c2274d47fb998a64f9de840fd7f4cd043ede433f67360dbe67da80201a6c45f67ee00508b63dfe66dbd27871036183005f71df3fd01c01b08fd09b50ccd093be3ada467d1187b9b32141ee5b56a45566ad4ed806438c84310e88f427834aef8b534d74bb564360a42a336ca101930c8fd03ccd152364b4541fd957a3992ff8fa66cf8d6c7759e027a146fd059ff6ef4d16d40b77fbe530db89db4dd39c2eb55501369ba6ca53e5430ea906875653980d0e355ea799c9edf1158ac4267b5c4656e0b1edb11d0912bb8e20709e592109668cadae584249678429f0b5d7e8712af29298657019d22179da268db7a409607b7097a44159c64af692a31a1d22079ca31d50cab49e9103ce5693f55653f2fa6917ed760cef3c58531ecfe41ab144e6a618a158c3baed97b4172ef42540b8f9a6c04df2bf90e7332080133f8794043bdfac2b0e0d192c2a5f2298738000),
(11,520,0x7d8b0a352aff9f826d3334324eeff21c87ea7be36feef1ae5f5de02cff9fbd60fe5e35cd6d6e7dafca0daa9a4798bb839e655fb6f281acc61936f8ff0c0024f7d40000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part56 : PathN TraceStep 776732 s600.trace s612.trace :=
  path_of_check group56 _ _ _ (by decide +kernel)

def group57 := groupData s612 12 [
(192,5272,0x74636fcff72e0c6806d08c69a165f7745a1cd6b493f0f900a43ffaa699da9da3bbd4fe1543d8c6c6231886c613feef900647fbd92c394c843db577ea211ff0a8034506150c30d818c796ce352afe37a0b9f8cba7194b7dcf201b473cc106f8cffb2eacd878bfbe22723f7775488fce0c042e7ebf312631633bccfa0c3722072dc103001c2781008d39d895b86618a6c00fb855e5200024a05109ca4ee47d8f6888cb8c430efbd405a9fcbe2cb83fc7fcbcc87f7bb011471133faecb5c48cb75d7858b6f0b16b2d4625658d38b856f170abace7e0c3c2af0ed6257875e115e312d16561992fed8b47daddb34d5648d69b3514260bb3daec396d4da72fb1daecb96d4d9ed36ba7b5daed350989b1d4d9f2db3d4d8ed753684c42f7eb369b3d4e5b65b5d8f2fb4d4e5b61b5d9ecf972cb4daec36db5d86d797d2d4e58b41796d3da6d76661e7cb96d1797d23a636bb40d2b6458e2d4d9ed74b972e85797d872c74edda69f2c5b16ea6972e67bc9b6d86d4b649cbeccbbb1fa71837cd990151b5d8eacdd222b96d59e68dc72fb3e74fa4b628f32224245f709ddc18874b34c19ab37706eaceb062daf49776b075d78efa7803797f4633927b14d34d155160af24d69d7ea589ed957f8eedc0f711f7533487eaa39018c74c20deed3be39322d1f6d76ad435c1ad087e2784ef99e9e6b84b93286799b5f5dea85c3f12f53771c8faeda3bef55df6d9e127740de269bda47fdae866d7bb14acefdf5f3f0deba913c0fab404715496e00e9857df714245ef0e2291a846789fe3befb0df2d53a9f31cb9933af1f1df19fdf615e08cca5421c75ac7b544d5beb22fadd92a5af5b59957f5eea0f145477d7f6b92ab8573995c19f784f2aa0f692e7be2fbd76e31b111f9299f523ad8ee133e1e811df62b52f68466f58bbe190000),
(192,4045,0x61246159e3099435456a3fc9515fbe1552b7940e28a3bb2ffc95187bea35e8d2980ecf351b1d1a62035263f113cee15744c6df971ae1de0193aa01a119be18bbe3fd8f28b756f1e73238f7aff41a5c26843e3d177d0d4798b567c47a98c0fcb6c15df66e3095f9077785cfa92945f6f654efa2246106f62ddf0de82a029de15a8b51c6033a7266efc2d0bf7e2f7bddbf1e303fcb6d01dfa726de0e304fcb6c81df4fe911870073f4a46b62aff15daa5541d08f7c2ef7c7ab1d143778473a7555d86baf1aeadef4fdf3c8f7d3ed2ed3a8dce91647f0db3277d9cd4de2045f92d857be9d80db7e7c603f23b0677d3da0ebfb4793f91fdba44fb3e0adcf29f34201edfdb4a102b7fafd405a9ea7bd5afe2fe59d5aaa49f96487a6f4671c71c1f56943b3511a70bc15bec4806a503e366f62bb6fb1183def71df97b6f6fff8997adbc08c36b45f192f90159fda8ddecfd021253a92aa4ea6c35c9f264b81a43f3c9c806fa21073c8eadf5e44670ebe6df7a40940cf8e9a652c700eb33f1728ba04a690fba5e4cfcd2015a2f8e94a522bc5011c847ffb2566a6ba1eb9e0328c1f1f2a511f8fb319269d4f3b4f388fc41b7e89cf52350e321e7d3dc85780e1af5274d398733cc4e683c655fd292e1b487fec901026c19927e49033bf0d7f931e22d2bebb689c2a5c7dc9310160ec480c7f93f9f435fd58e07246464520000),
(158,3991,0x133be1dfe53ce496fad1b99c2ecfa5367cfe2c9038e4a4dd1f984aef8c802bf7fdb2a93a8b829f6a119c33f3b7dd91c3b1c7417cc7077c2576fb92065265f091c1df0870d3bd28f4b7d19202ed1a5a8f232532f4f4f0a94bedea22809df8ccfc96e9f4a9c0677e2c7f29b7ddc1e8fccbbfe79df6274c3a6e945fc957f42f4eb2ffd74eb6f74abed627254efb7e15becc819a80df15ba352bb007c74de293cb8311fc5cdb2938a04c34f11fff56567d77c94b9e5b7ec21fb6ec3df7ff91847fb2e8f11e5967b13c7342dc268cb7c52cf62144d44d3cf296b80ac2c2154f2c272e338524890087a259893d8966a210a69842c4b0a4adeacf3d3251216b1b4c25b058cda2696c4f442c060c8b0d279ccff4669e12cf540b84858cb2cf3cd405b82eddc33fcefbf8c9e7ff007b9a4cfd775be0768864109bfa2e85348e900da4deee045605a340472532ea08722f0893ca23d9fdec64373e91ce077bff9a228df0844d1ecdc248a38afd5101862699d54595227d2532771186ae77d19ded6f6975c84885bc4a6b225f6fc18d705dd449b12e898185d13dda929c46fdaea776a7ab5417a92f08de769d489a4d0e82409f769340dfc2d2fbe3164bc22ee6554f612e648378518debcefcf7518f6b899faaeb99145083e3779f54e273bc67b634f5df50385cfb5d237cbeaa98fb3f058c265dfe3c90600000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part57 : PathN TraceStep 504411 s612.trace s624.trace :=
  path_of_check group57 _ _ _ (by decide +kernel)

def group58 := groupData s624 12 [
(192,5740,0x7f8588a2ee87eefc66e34086e40aa1cad3713b6ddffab018ac5301038592b37bcfff3755f7ba10c0cba6a88b0014314d1440d91f4142b02032bde7fd9b3c01e33eb9d3c43d9c14e9a29a6aa4fb7d1a2a26294de96150563188c26faf822b6289d06c858f45f0287a980663e35cc6bb7322e645795898790757a976e94e98b9173171b172716edcbb8d8f76ed797597e7758b2130c2292c940815d3ede4c6c3bd5dcc82d5fcd2019172e864cb1f22e57782479466f8c5b8c95e4999f06358e69619c3dd18a8c3a6e6461e26557906abfdb16af8322b28b166c59aa82359ed14de9e0e58e29228444df98ae7bded7b9e4ffa6d80554267b286ab500fcc9cb441a2aae0ad71a77d9081aafb545362cd241f702c299d5325153b1994de72013d3565af5cead6f1024b293507fca5abf96440f745148d8161369b06b723e38a2841ae9a63589ee736974e0bcc4360630d8589506d1ad351a318c5a755017b4b2f86e9b32d5fc920671a8cae7e1ba8e22d5fc525d343208d29850dd1cbacd81d7f96a28d08d0a6f3f04373e36bdc44f2bb0ab281a2ad39e42b4c34befa7fce12496d539823ccb57eec817c2517b4e4e878a6118135514bb13493aa31b371c5146fbb87e589637b5ce27fd46c061538414b38b8c3dd75ba1c082d88e232b1f2d482d4e20b535e5bc6ab3d34da9e9b3629b545862824050d7e860a27aa8b4dfad4e585453f6404fb7839eab136fbb019f6b037d5618c43ff69e3971fc01e0d6bdefdb157b5d727bfe50f9ff90c3158057e439c87e9da83a8040d463bbbecae0818302eff3b8150ee1b8230238da6a2e31ad5305b4e08a3ba07479eaca9818154ef7eec744800159cd3597b4de3a8c310af17981e20d28ba8082e886604a8391003700cf003c4a2ae8840ad439bcc7d737f90fe399c808df79346dedf7b27491ac659f4560d815942afbe835cb1389beaa00032f6d52cf55a9e8a67705729628637732afe5d618e5c59cf359b53d4632a9e00000),
(113,2873,0xcec4f6e99acd62a56f099cd4573cf498ead95ed4d99ea1d03c5e0c068d23fbf5a1d4f3b44f6b94a1eb20e6bc99eb6100fed062a2a74fd7ade8ac695e18d051b318e33b25a6e3bbc655fa18231a64df59008cfd94f3d744ce88e3d4cd53d9beadacabf95583a683afc96accd3d1559b1666a6dcf62913755526322a9cc7b5aaa794b9346600b68b999f131f1b508fef5688d91cd83c15ed13611d6c1e9a0b441c69afd141ad7b58b1f4b90010fbf594dfd3ff9983f9ffb999a123887eebc9e8be104096236990e5fe37b91f86b043fbde4630ba4fbde587e3ff9673b32bb49ccabfc7781f99995da5562a4f3332bb4a78b0d4b82f95109c8d3245429df5499445dc54a617feab57391a3fe8753a3cdd797f2bd0ffeb9bbc39edfbaf3d87da518b5e00c8fcde18f7f0dfccabfc57845e6f0c6bf86f562a1e6f0c65398d589f48a6f7be50e1fe35a66c267a7b2ffe9ff0d546927a6b23f1fef49faba69a665ddd90cb5d5d36f8b02d0000),
(37,1527,0x3aba6bc4f1e0f17aa643d4d94fe9fd01a15934e7e469a11a943cdd980d00d3021ab40cf4fc41199bb3e20862f5fc410c596f87ec3ffc1cf105cd4ca543af5df7fb1b115ad24f4b662289fecfac8790cf781fdfe79888070b813e66ef18b1b53da7c4683560022e4787cb07dd034408860c31e783c0cc44818be40c0c71c03c21bcd6b1ba0195957ea87a4fd4757a4e6ee3123a26da6df17b278e41a321901a211e6e4c2d1fa0ee084fab9ca7ef4fd2ffc8440a8d08e08780d11a6a01b4c0698000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part58 : PathN TraceStep 199337 s624.trace s636.trace :=
  path_of_check group58 _ _ _ (by decide +kernel)

def group59 := groupData s636 12 [
(192,5104,0x7d1c22c2bfe33ff5ee4430ae30cbc2e069d4d01580ad370f01d96440a767911c703d816c2bf1bcb2341d10e908758be1f71ce13f1227aa00310c00a907716acd4c20b206561ba51b598e68907dcc9e2f9b416488d379ddfb87006d30d730bb2f8ded47a667b3f2c010fa400edfb5ecfb4edb95dbf6ddaf71d9767dc769daf6bd9f6a5cfd6f2bfcb95caee3b4edbb8ec3b5ee3b4ecfb5f0bd8f69db769daf6ddbf6bcaedbb72d052c44f0bcaed7b3edfb808fe7771d9f6bda76dd916238b57c8044e271389c0e27089bf3c050dfafb8ed7b0ee3b6ed3b8e5066a3769ed7b5ed3b8ecfb2ee0314f2bb6ed0b98edbb20df1d9f70cc1afb7ecfb5e57852d040c51caed4069a4e9ec7c296af951785220d82f629c980a3c052b891e0ad7ba15710f3c2e270290e99d94d6963ea26fc6bc343ca37854a2b513cb588e28899f4029dbc2b355a39b3b549352c9d1e3a8a2526295af7611381408607f2b4e8a299a8a6826251353495f328349aa59caefb90077423628f18494c1c4ef630612667f67354340c0439e254ab623b740e951856eab368e61395496b82dd56a829d098d699c03de1e315bb81ee1900d93431f011b043809cea3e161eca97a82e1e665dd976c1a5c1174213cb09a12cf085109612cd29daa62e0b6777050591ee054daa880ca14065a04f91396898b193e0577dd05ad593f48c6cb5e446f0385c4e370b81c7d5e27138dabc4c3b78721004b8c74536f4bbc335db7ddc37355b2565ac2b4de106927479d4dab56495292a52d15af781eae75bd56bdcb135cd69448e2a3e18bbf58cd1a673d90d08e73ab24328d0e75284d177db8a3e9d5e07138fc4d5e30a38a5c939a2a828796af1f89c0e3817393eb110e704c078aa1bece65221410b8550000),
(192,3484,0xb438218b56a8778922a6f058a963c8472defc01e6711d9d6e0bb7535b5996af9100fb22ff831f018ade4c386a71fe93af6e9a7019b9756553699a02f0a046a281d314d0067d0255234b6565282bbed85c6025cb50db2ac9ff3006fb4960311a9ddc261548cd5a2c362cd93b8f1ccad7c0013da4ad685fccb57ca007ed24b0d5e69772c0daf23fa21e1ed68f99944ae7b47dc70a96a3e20ee840946cd247ff810f547a8b71385c8de1d1970b81c8df718e827232a9c46f82def200f69265617b456033da497282eb891edb5a2d44ba29d9855f0478b4516a3ddb9eccb9993fe68e416debd35927cf089abc418bad518e8c6c656b8f52af35bc4abce86c9610c67b96af1f5791aa5d8d3d6a96171c2372c88e36faed2127b68b45dbe1a476560f09ed9eb0601ee007e06c23996af741c356bdbd390b49647b7d503995671451bd8e21106263178e371080ba632e02dc018cb89a738034cf6912ac41200dcd995579aac355d034dc35526e28e801013acbbdbb62c46fa4bc7a4fbf25abe304d3dac3587a69a4218f20b80debd6ab0f4e86f8f545f1f06e20c5630c362fb0fb648c526b7f85c41fe1be83db933e3713885069bc9520000),
(192,4174,0x76ae1531647eda30f4247019ed630c0f2b7ac42535b55c5131b559b553da80daaab6bb2b637e2fb48856b3bdf8b08f18701fea61d05005887ead4779c3cf59980093c02dfb58ae086b4948da3de744da4d6909d7921c04f6f191504b0e654597677e2de3261ed719301be9a925293188be13faba57610c60d8e30aaa6c1e9f6a23887da7c048dee8f7bcaa86496262d4f6ff8446fc0cae6df0b89a8321d3dbbe00fa6bef65fbbb31a36f2000f6919adfb88d1dca942dbadf53b49b213222b5ef5d5a8e58bbf8dfc05f6d148d7aa8a849ed2291ae78e01ef7830d2aca4c9da7500fda44935578f8c9c21927dc059007b487e6b433ac5f04b865588e5c3019ed21b9ac4cd94d87db77a03a51e112a4a18f08d7572aaab877d4b0249e85cd4b71cb45cb3391ea8d6bdad892223aad2151f15cfc58b142bc3838f5ecf7a7be0c90052ebedfbcadd22b0d4698937c12188904a4b18f0e26a17034a952bbec006fa420316bd2107d2defd6f1c1c7a94ff4d6f72b3ff091145e999f500f35eec27b0f1002def0510c311adf778a5d5fb96e7f77e8de641c89bcd5df1315a75515554d16e903adeaba8e4f57d7f53d562efcb4d5483eb7ade9793d6727abea307b263cd670fc123e38ccdf942759c9e97adeb7aae4f5573d4b51877a873917abe4f51d575bc9eab92ef1f6f4243921efb5778f2bc83abeb3abeafa9ebfa8e4bfc5495e088397879d70ba2b4de368000),
(192,3301,0xe14592089300802cb93d6753d5f5620730dea393d575a16b83acbcc4791b5c3505d271bda2b923779bed52cc399a060eb5f9b9309a79663c632ca709cca6db109c274fc9ea3af0db6eb01f5025ad788bbf040ae10cafe34bffb5515ad244abfae199d92620a246f354b22882e4069986759d4757c902311f9eaba9ebc5de1c30d3a791e75030232be1169444a45b4a06727a8eb39204d0ac6e2667b101834f4dd67562c398675bd2727af0187896c6df8464ed5fd49da7d803c5f0e108ae50f16e99786ab3d3757d80a10675d3d6621a6096374d3484eafacea3922470897c9cfaa1e55b5b41d7867542d626c17e37dbc0bed3acc8d3a970c3c8897c46fd093aeacaf08d1bdb062035c03385039356060b86ce05ebaf004287983ec3abe9bad1439acd6b270a634156059610f516eb07309d7f27a4eb4506437ab3382832a273c3e80bc4404f4504c98507db61fc7d75c92b4df34304af0147d55d6175010beba59764a058aa156b50f11548e7537c871e220a0199b5d409c9ac93c3bc82c80060cba7142871e223f4fa660041a357324263a9c1a51f007071d35e6198000),
(192,4363,0x13770d81cb89f0ce2379bec01550ce5fd8bc9f57709fcd83ff14301bb9372cf22ac55f27f342206af60005b8c0cef4fd2043011a1203cf95c2e184bda215597024d7dd0ffb306ac31e1b72fdf1458e027fac611ff7d60420d4ac91ae3c04a88ae26a13807c99222a314fce9191b4a3557359131e8f72b1cd56d691cf2e328cb57c1bf7f46706eb37d5eb5084b8233388f16ec50f78d7a79a71463b1948f6530142a9a118f6a88a54d0c146144a3181c1f50912460ab69a152f00c9f0167b8a442eb5084ae325af23a4a469964a6f31c16e0955acf3b73ae232cc685ae2602890adb8a56ec2cc54efff27cb0c8392452c28143cb4c0d2b62c8646f6084e7b0e9b041b201b0a1729a5ca69a098d923d8be52463a424f112c914b1d1d179296fe76afe1bedebbcb79565efbbc74fdfcf8f57fac5cf5bb81138e1ab54e2f17943554267d700ea9985d7e8a8f5726f4bb58ac2f27455e36e491a3df9fa2ad374a749221913297a46732d5f52cb86f9475f8d269b44ffc4c0954e3aec34549868c3319b0b3a381baeb2fbd8975f8e030646b7979c361d5a800d9be2f029fc2aa5f549bf91887938f937b2b2727232f1ef63dec9c9cabb9675e79395925042d659456d724e2d6b20c1b5ec9c7bc330f472b26f16b50b6d1e4e4e496da2bc584e2895f5c69204a6e4e6836f2171cbb9fde60daf74167b15f5b0192da2b17cef04699c2068a08f88c88ac5ec701022d25088ee3528ad7428cd376a288dda42cb709e4a9738740000),
(192,4278,0xb7e2640ced2d2ad324b58f3525ca89a6705965f7a0a5dcfcb37fe8c89e9b13d99a99e9a2c5160e8e2289b4533d8a4aba2ac724e5a6a4e42ae6aa52ef2a2a9e8b0fbeabd0c952d142ee7f81b8f12bb7895e1d75e1e11cfc1884f761d7896ebc439f5e256591f35904ae3a73e4cdda078a601c3717df710dda61c4f18cc045d3d416afa8638fd2d4291492b282fb99647c5601e0b46d50101eba700f996afa365e3a78f5337908b82efe3aeab64ffc6c0cfb95277c0ad425e557cdb0d73a9b21cf3988d53a4d651ae7c9e912b4b35543e65ad715998aa1e1623116b06af0846b73e8d994b5884f52eb222b364b99471773f6cdec9ec513d528e0dba2540eee6ccf3e1dbe55a5362806617334cf51ce3aa706cb41ba81243319168ad149cef3b14ccdf362941f226c59817b2da277d505b5a1ab019f74c7f7b62613c40f40fc163a1f88f9988dbaa2b09e9312f4de7c8abccb57d2b1c18f8c3c07a63f38be5310f2b232b2eee6e31d1d0c8cdc7bb99772ee65ddcbccb9775b8f74b56cbbb91965908b2ccb9917ee9243cb41332ee51224cf22ee5e55dcc180659057972c89b5906746cd3772f20c64f08e2e2870cf14aca97324695bf69b99d906b82492c8f8ee652dec47b9bbda3639ed670ad96f029d36a8aa8b555248233fc4c79d13834740d00748351c85e87dc5131745b2e8245618d4539862daac195074ce32525a1f19c98878fb16dd25b8f5e2a4a64a6996c166217ea51ee0a3b0000),
(192,3348,0x6963eb256516a93c5bc04301c5c1b2826d6a6ef7dbd05dbbe282f5ac5aa0bc014297b79de3384281804d9b16451e9424749f8a3dd42fb74c7d297faf4807b818eacb0f781bdd07a35099f98712ad0001835dc4ca2658fecae8fb8e0296416b8b2f132f2b2ef62ddbf91747c15923f41647fd9bd8b96e03322d63aee4041393772829588670928bcddaf64e5dc302312f8e26a139641b5fe45d425dcb3a9c242be73997d3945dcfff1836c13da4de9bec4386f851df471214d7cc18bb60fed26fd54972650d55394970deb0f7976f4834fbda4b659eb8bba1ee64690fd0c0df0124ec8ef66980ac15ed640f79b8c46fa9b8a6e89b8a0e6c9f7316e42ae8803adfbe998846ad65590f2f2879e6f58593a2d9393732ce71f3c7e35747ba3a07878ccc91f0cc61e838b24b350b1d726f5dca26d59665dd61689ac8b264e5631027373332dcda0b719578dfb595d2dc26598841b8680b6b20d88f4dd2ee7f51b87a6f0d87a2a9f9ca65e49f637bbc9ae53b718d964e0963b47c45a326f3bab161a5e136143b141b8eea168c947bd66398680070af25b7512a09965355ad9a596a142d608f8000),
(192,3698,0x125041530b4281c178b9769773f8cc1b6e1ed650b432d06d7fda4995980a4c34542d0e42d96aa794a9376992c48ef51394c1a6dea3838d88c8fc656de55c659ab54e5a2e27ffc5aaf2d1a4bb9fc4778ea25f1bcdb12b7d432c91d0de2a53f24a8dc2037440465e48c3165bb6d8ab1aa696eae48ae5181e455b72328e918445ccb1b6834369a148978ba871d661dba852ea8283780afad555676eaae9f96c150d3ed256f4d192366ded2528da34e0a4ea4568d823da4a06f27d41c9f08cfe3aae9068f7b49473aaea111f7ab3867ad6a105650a871c3817c6e150f9d2119b6c22ae921088fd23e138d702d63aad23a878e7d3af98e02adf925dcfd530ad69f6d2e07c4c2032954f6f2d07bb3d9e2c5062b847d9de89ca4e75055d92c96968ebc83ecfa8d6d05d321e38dc160bbb1316238ab33316d191ce22d2432040b7d7209ee7ed06fc5d7e3a6fbd3f7effc843731c70eda217b1112306584e1433d8175485cb8c634de2ee7ee1b99738e55d64f5f4eaf2b7c8601ccc82dc92b09f7528f7bc39d4a1552cbde1d0e1dce0e42c7018daafb49635e0ad1d415c38faa87d0c99cfce5595555faa9bd5fb1523f69ddfbe10d5be6144e73d1af299c4aaf262a9350a989e1e5b66b9a45c6765f116b51910000),
(192,3908,0x57ce6afaa6346befa28992e5bccbb9fbc618d8efb7933531d80bed7c522ec7732d5f4cc537559d5578c218bcca9d7d6f098469acc7ad736fd6f584e1aaa00cb59939193934f603d644ad1bfd6e563e3ce4e5e39ad0366ccf09724a247bab3205b362685a35df6c82b886d324002bc5db7f2cb550b5eae40d9773f98d03dc016557941f41dc920e281e6056df918f92e0d44187b95c7cb33e2441940418125b671ab1da034ec8b8af6f3cfa7696d9324ab425a5922057e9741656faf489b7cf85461ad705261c3a9afdbf9129ca3e5a8dc70b141c102ea7dbce0c70fc7e6f1bcfb6df9d80da4df81e31d6ea8b788d657e50184663ce4049c38da52cbd9e75822746f54e0e0a21a63de68dc10d75291d279d401c675a717b1b680d3cb6b24bd27e4bf390c4d7cf4a757e078f12e9efe621ecefea7c4e3f77d81761dd0f3b843dd7f834f95e1c06bbd274d0fed8a1503fd6ee6f799d9a30006f371f20d0dc75d97ceeab8b19d5f6b0f53f5f00efed1be7d30605e65cfbdc544b8a1431be46902e0b86e4460668fcc17014949206514035cdc343aa1eed077b5c620321645575642039ca5195201aec6f081216d30ede24bc778541103042666d346dc7a00a6ce0e01f55c79ac9540633efd417fafd2f683bd3f6361843de8a8dd13c988f748e6c44d47c435acdee7c6f68000),
(192,4327,0xe6b44e8a2361d4d2abbf4622cd6be28a26965238b5e9144e794a473a94740a22e4e25b9f35196bdb1068fedbb9dd83ee7c2785ff2ff3ee7b8f0be13fcbfd3c2771fe9fe5fe7e17b82a7d70418306b736feb6fe0c197add765e0c1997f06660c19b9b7c9a874ebcdcfd66b706b35b7c242f33c17f37375b7cadc182fe666ebb5b7f34adb242e4c526aab5c189669a3b5f2be8666c4f4c01467977f38b5ae35b8176759835ac1b0dff2603e5ee7c27f9785ee3fcffd3b5ff3ff4ee7b6ff460de0733171b16ee2dcc5ba59cee635cb97710e6d246b7312edc3bad8a591df0d195f014c08b007159a6ae6a8d3fa02b4b7601a28508cc9b035b37599d7e93295bf98086b3464d6c05bb46ba58acaeb45c848a35b7dae505c5af5ec4f157344b74f3207fa771e13b9056b785ee7b3ff412e182aff2696e9d48a1084b215f5c213473148ae8d7147a81cf4784f0a6517f91cebb7163dbdc785ee7b8ee4a9f5a3678615bdc040d8208c6a648278d52d48d2c468d528bb7316f946dcdcccfa6aea0d2bcc9c99badcd17e5805589ae8a0810350166e17f23ddd2c56ee778183b919580dcbb8ee7c2f71fe4d1460dd370ebaf16d62d45d916ce3034d1ebc01e17c20d65b5eb771dcff9f6a2debb3a29870e6697bdb4b6b31015ea4a7f9b217f931417703d5cf6ddcffa32ec771e16b4ad14f31af1398d56b4a84f0a2081347dd5fe6664d5d784653b38cc027256fc8059a9cfc141bdd6f0a18ccbbef5e030c08ccd70000),
(192,3222,0x3da692cb4be4a840b8425f850b32ecce4b3101c20af19b9a33d345815d5f6fca9710d1ba1e9a2f081c32b3b2bef2e34d2cd230cf046fdcec388a7b7a7e43008816ec407345cdb8c8608d7b4481a9a4598fe4f55483e0dd4e012afbdef7c1d329773b77c56aab2ea5f366e2a6356affc1dd1223ebb524c5afcc4a5e5ac14685cdace1536c8beafe1177bef38b31f5144968b975b266e6d97445d6d5a8af2d2584816235aa1aa0ae83bf2dcb8f1ae76631b7ba94311fdbb5a0dd49334573b23c197201e2233744f5e19a9db54332b9aaa95cc9fed806e2237744fbcacd4c692fe515e67688b2e65a9d53442e09a45af35b11da5e9d76cc6b5e4d05389ad136826be372b3ca28899824266105cd17772a0560d56d3489e616969773af7b2a6cfac4894d77d15ad5ba6919c4130606768d762ba2b881cd15d213461a8fbd95aa8b450c8c5541305549ad6753f461b4d13bf19ac6c10bcb504d53aa75a984234aa72754988ebdd1fad6bca068ab78a4c46f6e8f0d0cebb2e05b3a846125820e092fe448dcbc02816cfc9c19c41fe9cbd1bb834332f8000),
(192,3206,0xf339e70d7308b307c134994cecb717f9e75fcbcfbd7ca382c00644069742c67710379e8e5e7e6e5df2160249ccd0cb0cc4b3963b6263ea029b3f8f433a2e0225d91bd996479f170f448a69dca189236e92c37730a6d5102d879b8416d675d56ec5aae8c2b43611a9aa5b546d4559152a8755845f5dc2c6723b33496bc885233cb99d44a884a3db1a42c8d776944a5cd36c5748e29c442e96ae5235b85f73a4bb9d82a0a2bd5e2e3314e2ddfa13312c7dd2d96fd1aaa01206a01efdc39ba8baa518b8b73540aef0798356fdabdc585e6a7a26a4c9795a6f691f7e159878b90cb90864b5673b2f2dc9ec731397a190581ac4646836f53999f923911d00d629cd98543159412e23b69bb8b812b45963ef3f5302cc3886ebd7e4dfd7eb0b1901da3c1ab543389b40e9eddcee826fdab00aaefb2983aaecbedb76f019bf6b870737a06d0b2e81a0dbd9519836d1efd971c381968f582fc18d7bc0d5bf64f70e0cd50137ec44de6ea2890d114499bf6156e348a26d670d69b59c9133ef6793bd7122d81db389a8752ca372e27b4e24a32ef8208000),
(192,2924,0x3c31824e6e0c9300674d89acb6cea112a8786f5027ea12acb1b06c672ba43146c9543aa8bf0d79e59773bd07bf6196b0b46e5e2d3848a821210f5dbb15daa0ac21d2aa72a3aa13aa5caa229a4954549b23395f400fb52533487108dc3a108cad1c4515477d50933cf4962a18078a3aa5801337cfd9bebb00401be7a4f029184c719b40068c0048b562924361168ce455b70acdf660116017152b511591177a5a578ef589a6dd254ad365a2ce68219ad4e116411dc4d48a7ba1c1bcaf5e4bc4bf9c96f10e8e4b708d20a5b1b39c6d7197a04af16653882602f4e8cac05092d80aa40996000212c60ca261c050af9228ad01704399cce43d1c242e9cc924b985095c4eb246a24773cb9bd255ced423d422a3dfb32b84c708b928c5c6b8df6a1c6f35d75a2b6e048f3bbf7fe1b703e308e15d96d6277816bceb9b1c6362b9b1c542fc626fb7466b136473ce9889c2bf5b61ac67b63c362242c719536be86a12293060985a8846f8d812215105d38e30000),
(192,3026,0x11088be707f95a588b29cda3371773a21bbf65171b34f2a8f7cff1c795c3013b61842b04e6f40956c1a44015e7f441b53cfd42937c0bc2c0466f2e7b97d7f3ab940b1eccb892c94a865adcd42470dce120d09b238fcab9a6f4da721a5a2a523976421d4ce235f935356598c6bace15571d8f7f58365cd95601e8827737e1fad6581f31e83cc0bc54dea33725f7b82c824541e60b32b6ae9254a9bc937610cea92b3997317b2eddbb58533aae1884ec318037ec12d81d3134bbe8fae492d89ecf7c0af71c7c6ccf09d1c0a760621c621f84e270eca52473758dd4cd08f7e134114c4d79e10c9c783fb226302d115952e4776a418583dad79a59476cf34af1dcc23417c6065288c5461eac03c682a679f9b9baccfcc7dfc85e552aa3241a1d31d266ab24652ee6188f0cd614e02e293811845e33f2cfcb2d7c4d828cdaf3563828404dfb65b962ddea37ec70e58adea2cd46bdedb30d3bd9844af127387fd78300056e80ea7e24babc535f11e6eea32f5c2a8759bfb1f1263c47d658000),
(192,4693,0x286468c755b3c31831daf163a84d1043b9ae871e85ac0840bdc36cecd2f89d6fe028fbe67b5ac792ba86db36f3800dfb6ab92d52e299bf6bb788d717262ecbd71262646ef3bbaa2f3649cd31c9cf9b7eb25dfb8abd7a1bf59d37cb22fad54032e200cd7a6fa80dc01c21d340bf7ed3139edc2fc50db3c6c649d7bf0127e04f19d965958e5392fc5ae306b49532c0d8c84e32fbf8c258b21335b727e0c11cb263c1220b8ecb4de524ab574efa6efa44860f54efff7d1947a9dd523d67ae17bea549efb970973c4658302bfd2e0b0de7a8fb02e2a077c6d6a303007fe1c65f63add4621b8c315fbf8664741cc9328bcd31c3b7fad18b992c8fec66edc3e6b81be2b72f35c3ddf0781abc1e6b57575783bf3afa3c3df7137fababcd7039adfefb83c1e0707577bc13032e16eb83bfe2108b3cd6aefcc9717075779cd70f575785c0def0423338b80f40757a3bde070b575787cd6f0b2d77fabcd15c4e26ff83bae132c5b7babc1e0042b7e1bf2d5d5dff137c1fe39adf981ea166a70383bb2eec7943abf7c8d6b5e8d208584f3ad475d5f545538a752975e5abf24f502b51ad572b49fe698ac89d24721ced7db799654666939e29df730c8d9a33694ae898ccafab8b250a5c42d052cd7befc1cb57e5185e64516a8b088afc2081917609ababe61000ad7931ae80332fe00bff0e9488adbc8984e7c6a2d2dffe492c92e526f4ae87afd3bc1e847e7d88cc5cac8bb7322e645dcabb899576eddcbba41321f391cb195885f189372ee40663bfebc9a3f9cde96289e7a6c533cf415e0a53b8b9562bef1fce7246d8a0c5310e9540000),
(192,3467,0x253399122d8a5edf63f2e5abe01dc079eff38e107c20df3241f07f02183df453c3c474f14d1fe8d29a44f26fae8d0db56c9bdeb00f8a9406f4d69e4396e1cf08e481279c65c68e6ed21279d1ccfc5c8777a7b493c3d83f48fac40110033414af809b808d7494ad244a4c4c3f8ee80654bbbc3fea1d90f7f3cb5d2a90e677ff67d6dfdcd07afd725e4219968fe830bf1b2b3debfd423c3cc6c43712bb6c038153e1c68e0928de0b9bb8182af45a835255108e6dfb2789ec50ee2f992be0c2a8be842f54acbd32fe45abf2cef3deb96ef988debb091941e11389ad16e6e9659c712de0986765ce6f6524647c3b28189dbc91b877bf62b0780803e3261fbd5063344e7b9fa666939cf90c001b94e405f8f999ef56451bc7e3cfba1fa5eac21e79813e2e65bbd37a647a5448e8a48ce7ca290a2f30e0dea0c5659249ee41955263019e91d7f46b48a9dbba343eea7aae89f96346b6dc806347f0927d54550e3548e15830d583a8a1b5e47e772a1ef067f26a2476b8648e665f08e383fd9f07487181ae0fc6c295b0156c34a8aa3a444b5bd8f41ad590f61af51d20b97c1ac3a19866b80cf8c9d36f67578dd47dffd8503bd5118000),
(102,1838,0x1f1730ddea7d271cb78da43cfb2e092108ea46e99f192f5de9c380324690697919a1e913fe8933c7041eceb5bf3d378ad9974c3f6b4c18ae08671764cde51f17553d7176846ee946b94dec9476fdf6989472ffd74e6b94739485e5265724f1105d1239310c3723a319e6312a1b16636c5559a8fe3a45fbc3a0285e409b2df7c95d4ea9b36858f0ac458a31be9b7ac50594f129584df8c9276f5baa3c200f8b91f6f4a2fc1350bec79a990b1f8d9a61938cc067ad8ef1b31d8c9e1c7dbff92a2f3e2b5c649196c9a44227ae81cbc23ba4f61ccd461f4d0399647f530be92cdfa2665917763c998000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part59 : PathN TraceStep 152936 s636.trace s648.trace :=
  path_of_check group59 _ _ _ (by decide +kernel)

def group60 := groupData s648 12 [
(192,4864,0x7d71739fc7dea7200300932487ce683e97a0e97a4e7fa3e87a5e7fa5e83a4e83a4e8ba5e8fa2e78ae7dadd2f49cef4e5a5d0d75ebe93a5e7fa0e90b294e8f9fd3f45d1f4bcf74dcff4fcef4bd1749cef4a5b14e7ba3e87a6e7ba6e87a3e7ba3e94275ce85be2e77a7e7fa62e693a7e839fe9435878928919763a3e84af6e9f9de93a53a8c75d11a0f54b2939fe97a1e8f9fe90bbb1f857ba06c21fb9a070989a21da31b444aeba2120b993ccaa496fd3ee95392e91046797ef2a8810492108a72bda108e62b6d28d6788ab581dd7c6e8965fc86a1e565e465e5e5937f4b42f6988b47853f7eacd2ff70627c2134176801c51edf7d51046d65611c4cf6ec5dab5f7ac638557a473e7e79990fdad78aacd54d9aacd3559235287e1681f862cb49befc5ae11fe25197e05b873b4a2030d2bd214e903f0a2af32a4239e7fdb573269e7a093f53600d864cfd625142833d7e7451e158ac5e38252c424f6fb2b705d8225f8b15b8557a7392ac91eb3147dad78692cbf92d79d9f13f45bf03433dc58db523858e7ddcb4294de246e45fbb91977c9bfa1c4c732636fbed560aea9cafd95d64b2fe5d2dd2469c3a1b7de684e16dff19449170d7f755c734d3d8707d00ff32cf7b4ac534a9bc6d7061aa479f1225f0ab348e5bba01948b21f23dbd454aa82700f8438f8da0108967f716018779ab24c1959bbe236bc5d3b9ac30408f707da543cbcbbb979599a35e3246bc3af1b7dd685f8a609bd71a8f397b29d493e650f05a19f2adb4edf8140fc86d77c2a6f736bd8fbca4e3750a6c52cdc72cf352e5ed1719525f946e5031a3332d8c6cdc279a89ea62697f4cc2fb53b7b7d4553aa360000),
(192,4884,0x4421e96c1da4b11232cbf9ad4b99e89a94b49c2d1be2e7d143975d48d7b636b5b32e0d489b111fec6ab3c5b6573ab79965fce6d4666d3ef9d80cf91ed9ab9fbaa9019f9962fda52ee0f47de0c174a6a1ef018f6a5a55372b5e623dbac8469378a8b3a9bd6a8e171c16b829832380cf8fdb6eebd625b3f24db6af368cda86412b9e49bf90133b7b6e5693f99db7adf7d6e2d4d7b471bd4cfd20a1daa0f2faae83dc2f7d6fc6d07f17b66f0acb4ea727325a66ad84f4a25dcbcbcccaa87580dfcdedc7da58afb74266ede7a6dd06b5f75c0c666f06d6ddfa4eedfc8bf97914a2a1da63dfa2ef19d7f655c26b13cd5de3297e336b4e1573577db4d13cefbedbfb782f8bfee79ff9657ff3f1607c6fd4973e675c11df33ae4f07f5871dc00d7e5f19e1588a8c56b518f634a343b788a9f41c2b86c0c3056e027fa4ba647e374017064930c0b28342be415a18f21b58656d0d0e22ef962342aa460696054089e35958574c73a83ac6d51e536b4ae2197388d2c7abb2442470346982e6118a1a5d6b58c0f766154a2b31e8b825d895a6892a41261250c29e2556f3bc27b049618048d2807faf87a5e16a16a2fbbfc06ffa3e3028b9fd3fe0783f680657fce20391fe1a8618f30ec17bcb70f2fd47d795c11023847a558f3172ee87c6ca062e96f77405b8c04d48142309b89a03cdecbdeef5a82f69cef20f90632ee995429b5c1e06d2e07f4dbc5f6fdfdb3175c90ccc9a5d2e46ded29df564651223576113d8dcfd89d618847d8866af1f89c4e470787c5e37178dcdf079be173854749719247081275e071b8262f170b87cdf1787c5e6f89c4e273662c5e03aae226760899982fe65fc0730000),
(192,3528,0x7ab917f3afe465e55dc8ba49d08671383ce70b9be1f0b91c479b9e2737c53319a1dfcecbbef293832b01969bb919464f4f44f13cf62868195e0f103c87d5c3a43d01ed5846348e47078d5aa004a372e2187d171cf2c2684b3c21442584b34a76a98b82d9dca813fcb23848dc021a923d7979d7f2f32ee5643d361ccd449e99734964706e1c725c2593e3ea8a84f079be3022470f837d5fcf5491d07c5146f8ca2eade73d13d832694cc5a2749115cbe9b8203096c22538dcd1a2147cb8bc4e3713847485ada178babc6e3f1b578ace0b84d9fee5cc6725c2e69deae11965c5787af900c87648832c1841cd4ac4645da61500e9bf6e71c657278b13cf4c7d0a603b9c750029af6e6dcf2d0740d4de59369a3ee6ae65a6e1c00d40d232ccfb6291a9eadc3859f74d8cd34c12d8cccbc0c7061030c185005392dce8a9cef61cc51c473b0194d33735c6d5f4892391d144571ab8bf8d605fc5540a4556ddd0360c1201d345dcd5585e994d17735502f4dd4b34f5805349dcd64c71d18e907460740760750194cfb734ebb4918bd62d33edcd3a96f6ac76a0447d1b23efe58c0b4409c65dd203e9dcd37bdce2dbb9864e2f54bca9c5e85e72bcc5620000),
(192,3924,0x547bd478e878459647ad3474ca747b9d9d347ec393a7674d1e950dce19e7525117686b4964702f02500537edce382cdfce084a869af6e6dda4a8e8d55d21173b6289f028baa43a92b6879e8cbca1e69ca211d383dce4ccec225483343088cbc81823c9a4a71fb9cf993fec0b9afd163ba1f0ccc11e30f69bad5deeaf037bb926e1afea7362735af6b9e913ca1653d962e465659f631758670375cd6aef77474ca1e5ba621643bdd2babbbe06fb7bbc2f662f78667ec8f469cd08d3456879aa11ec6fc0846ad42853118010c35a639d05ccdcf8310c3cac333dafc20cdf6aeaef37cccb6bdecd8e007c0cb81379ababbddeef9a409822c9a23ad2451347ec99777300e4c3cdfea259a7942b84693b3ba6515ff46b2404693e93df6f7577bbfde893e4dfee1ed6bd599abbddf5eea5de424ee3949b826c24f993edb990ed6b2367b67a2b7bf299eb2662de639f1166006b046f77a6142814448296d5251015e40f57577c2faf349829a66a6e3218d3cd3b3c066431b67b57a2b68caa08c106dc0ddeaef1883b6b0bcd6eb81badeea9d32e12f6a2f5afd6d5dcef780d0a4ba1a16753e87fa305c2b9b61065a574a6495121308ed43865578fd946d6edc318b05b7bc0dceab583485df6aef799e0d748e1277dbad568bdaf07b98523c20228f08c44d4b6870675cc9123269a98000),
(192,4442,0x1b650cde6aeaee3579a65cd2cdeeff7dbfdcf05af28e9791ca974b78cdd170eb38238d265216140d08dd86ead2d1bb1a35be19e2dfee5c7581bfdef0773bfdf313e0e8ed6b6e11b497366e0b51bce6845293a1022746ee43631d3d8e273c74f0883649cccbcab948a12dd51efb9baf0306dbedef0799628f7774db723ea800cd90ddeb70cdc29419f9973cab1de4d89eb9eff52cbdfb80f9142fd400c34c3e5fea3e8f787836e8d876c10bbf500621e11617f1678eebd11ec061811c5e4dc3feafad2d5d792e0088997fdc45eec218abbd788589df9fa4f360cd05100177ad1c2e0b86820e73cc177ca8d0bfd40cb371a218c5e250e7c180b06afd6fd4bdd0d1600d2dfa402dc605f0ad44648bce06b877e67dd03479610b403b0b8ccb3a8313b107106cb6a9b98d254ec54c3ad5e6d26edbbf0e3494712a259c2efbc8aee3e9fd432b0f605328a18203a1d7236cd6a7455f95ac3b5b96818f0c65513bc8df3d702dbaeaaf0eac3c2aeb3a392dd75e25654f95b8e0d72bab2a931cba8eb3a8872847160870ca952c8fee3bee29a89a88133cfdc71f549b05bda591e22e21d30a0785d3df5c79b1880098062f1d32c4740df3995dab35e2d3895d76ebc4b587856ae61306b0fd89176d6958a9251a85cb12a07cfb4a842cbfe78ae3d1a8c237727f2532d22cc09e7065bc2b376ab76b16d5785875e15bc2c5a5c0740564c608e83fc3191fbfa08349f9043db4752915e886bda70add576d5768474136d6b16ac3acf2db71cff6d8666c63ad18000),
(39,900,0x15cbae8948a0aa42950a3695942b95c308bb4dff9955dc061bde0df6eb08aa94df74f7c156f7c90b68df299d9c2b75e2e13c45846f977be525129aaa67a3df5c03129c5aecdaaf0ae5ac2c3b5897cedbca5c46955e555771aa1fdb1e2876ef2e033807c57504eea873a74d75e1153e52e0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part60 : PathN TraceStep 216109 s648.trace s660.trace :=
  path_of_check group60 _ _ _ (by decide +kernel)

def group61 := groupData s660 12 [
(192,4931,0x3cfca2ca0889aa618f0ac700b79f5729f803f05e501977bd901d1671dd30824ef30bc39be6b86036a5d3562983081692a753f2d380eaee58017a6467f8b3845c2144c9acc1f5f810b0fdbeba9f81fced1a21a19b4c9150a742721944885529227c9ee5af36691fd8144fab9e9a27b144f54f4589e8a4a474d4d33d13d34cc532d82cbf7614562df21252379c97d42cbf6e01d7975ddbb8f8d76e5dc5c9c5c6c5b9907345cba7db5e35cc8c3c4caaf20d5f831ae6363e45caef61e33c092ca409020586c94ccbbb8d5ef06239e1deaee6463852ae85bd3915e56261e45c7960b56c5c8b98af261fed8d8f76ed69af4992c8466d92c94082b4ea3120f51608dfa9346f9f53f128218b6280cc8b52860e641a4ffa00ebf2210fb02ea35e47f5c2b1858a8d824821ec1224b2fdd0435d3e91332180cf495b69934dd5c17cd0aef684292d5f32197b4aef86d7e8c88fb5aaf86d82e8cf85aa7ae6c01b33f243f8b00a6a08f0d411d325e380df13315ed5b75b514cf63a991b161bac0d57541f190707c93cc4e1897b6154d41230cfc37e6d4c2b88b6a991596af9a007db3f2f5184d18d33b4f09e1b86664c419fa0f27e0fe0dbbddc17d0dc560f7ba600615be610f0dec7ea3058f71ed19d17daf7e8a73c2114211cc56b146b39d59c902091be752187a4b2fd661aa40be3af98a24ab5307193d2597e9f0d4e1aae3d22b09fc7ea70c1d36e7b14d1551552dccfd1b56669e8aacd8b33157f1eccb2cd44d24f3598427a669600d1d32ce5524282ff39a68511cc39be58e79679e144b44f34d29d3162730f4cf3d108589cd0f1512cf09a984d0a662ed4e5e6b2e83f209612c02688e0183292592c46198c80000),
(192,3490,0x1942826216732c8ee981a22d9d8a2a2346f996b554f2b499523c37157f1acd88ec4f2c935216d4f49404db604ab44d3c272f05374c212cd351389bf1533494494cf3cd4404b22c40b911d301a50a023229e29d48ca81a0560448bb05168b15a0bd607511a89e5a4650a4615002c446d2cf55a7062aa602d255fc5b344b288d17e0203b44b603a9a8653cb621388d0743015434c01423aac18227f4292a284a2b88d2948a712e8a27a67984766684c146b8e42f66691d0d1bb4c4897170c3d33164792660300fea9fad7b0186137d28047fc67a7c8ab4cccaf921a21f9b670ff9bddcf8cceea235099f230d443570fff4b86166597eab0d54ea77bd42992c4431993ed0b453627b74cc70d68aa83866ab4fbe91d572f871a9ce1c75c0062149c0062143e0497e18c54a505742e5aa9a781c286b8152b060570fd381e44f398070935215769552954644d49715c3bdd5591f8c0702aacd32c249a166438931550f01787349a6909e98e1c9c4c9e9b33d54cf6a8a5f8f6dab9e7a447a6dcf53e1c8a60d8ac08ed714b52bd44c63865298b97c07839a80a5c473304850d1992556a04599cbd8a6611c389488e570e28a6026a5b68e3070000),
(192,4123,0x2e698e4b309a480930637c67c498e1f6a612192c8f20f87544f6708888cda7ae899f1819b53d2d1fae13d124c096709eae3ed7e198a60250c62657ef217ab5710439c13558d026281dedd9485524a1654e16b1de4f5de402b6a53bd85b329923983605ba178b3915c42411fe0f1cc7043330c2bbf055ce4500cce89400b9c8b23d7e1f863ba079a3bb8099e754879ea2e9e1e9cf09be5bbf03fd17ef7ac3531f07d5b2bcfd1d1f17a34fdae04987ff5f8cfb9f41f758ac50621f6cdc6d4ac5fcf98ac76bce11e52cbeea60755ab35554d56e9b6588aac9df7b9576a9aac16e6c962b834e2a6dd155baa8b6592d3b07a9cec554daae77db96e7f2ca0ccb6566ab54da1a44dab34bc8c6150776ba88258c2b1854625602c9736b4b6e9087cfa8a0966c555d05a89516e7f34ae0c6172615d1d061b84c33007d9f773065ab218c34ab0ce59536aaa309a32a9128143568b80036a2baac529f1555a904a9354fb3b168b73fa65ac44f8a289cf8df1c51143cfc8e6aab9ad26f886772158c6231404664cf4f329fa5e6f9d82fdbc6ccacaecf4b232597e4990f6fce479791980b74cea4915a99763fb9abc963b70d524b290be09f0d51aa9010263edbd8d7b26ab25b9fc8388ea0ade13331c469fcf2d671bdc3216c96237b64166b956ec7e2b60ce220d19f4c1b26867856787174dbb9461ef4937d44ca2c757cdcf9161b6c4f815978c18c8000),
(192,4586,0xac76bcdd2d9e8b6aa9a59c62aea65bc3019c6ca698ba1da804ed329c163a624784c9596b379830c39c85ad246a50f453100731360d92da46c1ce00db044ebc0141a10059ab10d87c700408c40125ea089f61e36688a2ee7e5e4afd6fca1514c7f0f3a6100aff27856b6b2afa2f1bb0562800bccd9a9fd035086947570231c0efed8949ddffbc9cf4d1c8c49ce3d35ec3f0fab93d50fe5334db97cc3887c7b05f26c2127d01d57241b06c708def28bc107564e5489c0e32beb7b51e8d7bcb1eac48e52c5f574ab31f2eedec7c8cac8c7bd938f939274f9f9254fdcb78b8d7099f8461576f0abc2b76ce89293e78bd5aee5e3e4bc9193c66594ebb98d8a4cfc0311e4e2bc22bc5bb74548519f8cf2caa31ae5152c50dba8f1d0293e7300bf8333375b9b9baccdbfad2cfceccccc1977c8266dfd66667debf7f30b23bcb80efeb6feb193c665f3ede3d666e660cc28d6fe65fcbcebc67f04614ad6984b5814679b9badbd9d96100628cccc33ab5862e92c8f3371ad83a51deef0e8de5311ae62a3d35cd5feaad9d23a68280eaacd50437992c28822477a6ad1de9bd43fe8f5736ba91bce1d0a058ce328bf1c51df872a6bf173d6d7395c8d71c3b781c54a962faaa5595c2178f861e92a7eddbc7c6c538769c2fce16f8e1857e17e8eb85971f0c4656fefe6656b15f0b8c70c365670a93836ad61c1bce0f2706fd37ef67e66b2fe6be0ef3978330e1635c26cea57eb84184c625afe5e7e59633d65fd76b2feb0258bf8192f038daaa4c47a0a4a43a9a98573c3b45325ed57c2fe0186238688000),
(192,3678,0x67235d7d9a0311628e07118c18b3ac23150ad9358c7182af031158d6b09ca604b98c0c9957e5ee7722bbf575fd7ac87d462b283ce313a9798c5b94bcac3041c0994bcc28a28de27692a7ed5bbb8b8d7634f27813698d2651af8cfad8d2bb8ef4a5861c351eefde37d3ef10e1ef2fccb23cd5c0cc7788df8f663bc4b47798415bc0add4ef12d9de63715411301fa40524d1819d20a9a985d0adf50d3851083edbe04f4a5f493d4a8f4973a23436999a20cc63f2455e67c107ad0034080f33e2231efe103e2f021c3ea2b98f025587b3c08f0fa9c7003a9f515dc402514605c2010d3fa6f93b9fa29f510ea3e4ee7e9a2549d47a4dcf88c96350df8caedf6b71a934210a2bc1848efca98151ea07a58618f4abeb61e97c513987a5575c4fd295b3c484187a9e9772ffc6faa2e5ab5818f14fea0e9d8f11719c3c46074f53c56b4122bf81d3e978ad8645e5c8f7f1476d47fa7e359962995ac96293e1fc1ebff37ff85d3f6b5c95506574e3836bc58abdaa0fc586fe2a8ca9fb570f0a27e2e69af8e64679e8f7b4dbd8dc53f178081d070add5e025b3c0415bc78212c9f1783a71f808f1f807d71d63edb38e6753c5d732c8f2d700ddc73fa9e2f2fc0e21c3a9c2b3470c9645013771f2ea78bb8000),
(192,4134,0xc97ce2c1ea79eee7c9732643c69afcbfdadaaab256afbdb33293fa0532d176ad3be771ac78afb6fbb958d90ff229fd1c6c7c7bb918f918d8f8d76ee55dbb771f26e645dc8b9938b97898f918e5bf38ad2e35ec5ba59099176ee45db99191702909fe8e3e3e363dccab856d31f18b5edbd8654263e39751ea004bb8e1d4c8abaf2f46f8c5bc6603d0750df389978b83f8769bb77182a58e6030733b2ca3a4c4e5cac3bd7320b4931b1cb808208d20d3a8f28fa80b6852dd26f807fac59e4b49bb164103acba8f4a1dfa7d081ae1cdd8f286e7f8453fbb8e8fbd591dfbd4e1c9fc0fbd7380db77e67cd0d44513bc9be1cd4f53c045555de0b53c062e10d58eacd5c403ea37ea75a5eaba34cc37fd436c1f3c6368784ea8d7ccba8f4e00f717e3ea0d3676871f7bc50b3fc01be47f79dfeeb67f75fdfc8c5aca8fde2bf61ffe6d79bbce6d24ffec2eb106140e16c290d42baa70c2b50af81650f6b0bfd763f05b9a80d809ef50c1b99011980b7d9963275434403f721a1d40a07013e98574cce558a341d7fdc7720c878c19e3675865d4cf133533a56af708f563ab58807e3799a0a5af2c34fb979c1311a2530ec40423dee82969fc3744c5092e0a803ccba8f4800c39e6ebbd739fb639692f6e20a4b8c8c7c51e73f462b362620b46572d383f4475fd10e7a252bd11ba7f58ba111a12542223d4cd3648fb0cd3123e4c34e16eea0d2f71a1f0000),
(17,393,0xa0e527ae71bd4860ea390e385fbb3bf58e39a83e038fe35a1b3af1ea78180c11f8b36a4d1ccfd1d395309a10bfc68d1fbc0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part61 : PathN TraceStep 304032 s660.trace s672.trace :=
  path_of_check group61 _ _ _ (by decide +kernel)

def group62 := groupData s672 12 [
(192,3999,0x36b89ca6a01badea3922fb9ea41c7eb7f832f79ec3bc1435ed469f6cd1aae552d6b7a23dad2b05c648e57a19648617223d0b3bf5e929b5ce3a8ca32b4ea22b3c9ea11496120550e6976192e5522240a8ec4acf5a8ec9b457361a86ac660eba2a8003fcb11816a186119d3d04442995ed52950d11aa6269638d1a88634aa296d180c4a61a334192b151864f6b58a5ad42e5905520b483b7273aa5c752ea3d9e906200f9373191c3519b4b9c9af36383699e4c32c69705206b2e582332cc42da21a9857253a07d97a187d355014c0c5d87edae2ea3dc69382398794b8423de8a588f0d2d7508a323fb045aafe892f838cd6d2a54b23fae938f9f0650a9e333e6591ffda57800d4c6a272310ca4f536c93f2e2de3ba0d860232fa4a4f505e7cffcd8b9e59eef83e74ef7def3e2f1afd5f426a63f07d70d400589c5da717269a8ddcebc060600197bd40afe38bdbd613c305639145e30b6801301c4778cf5114005ef06d0b69b8f7dc2bc1c28947a080c0c09430201d83017927e18c3d598a77af9b39b6c4dbc7b83565e7d6f542ba70590846708016340d16d23ae6a699748b6959f31f48fc01f6e4335a586c26fa240b3e8933e9ca0df2596d991f08a12cd1c2688b1c934238e584f084d1c657f9944714b25825484258e59e28491cf2c924d21cfd196108490960f96684b216dd632ea66840bf510000),
(192,3473,0xbd69e48e61e875c228a144d2c86794a63a90c00c4a061e7ad49611ca6a59c45d0a423329ae0f98b80858e216288cb939e26786a0085c5a39a2b05ecc93c2926500b794d19411991440226c41e5ea95a25e48a726a179309317faac24138d72173e9196d90cf4cb14c1738a57ca5ebc217c30d0ce20c531442b67405b89a022bafd684927889ad270e71625087a3317f9a1709662f241205049e4356560beb6f925884b850a2118959cf6817d7308e3608287124e5d4cb3c61635ca5e5cd252e4b59c652a312134ddb1492cd417c234357a4614627d0e853195c00e4d8d44af15a120ca05e79883435202b8b50d6064f1146db32a00e60bfab46a3c5300e06a913405c4743acbbb4fd52a8836ec2674e76612486a4f132b7f96c03d0b118a08d4c78649c2b2b11b9d6663afa4b3374a20ed2963a8b308314ad0b431a8d686d21bdc032fd25a9bd3f5d6a5195d41bc7f1ad5da81692cf5f5f02962f38138e0524bac4c409d8be584d502705ed6edb126204ec5fdc27de409d8bc6313eea04ec5e50d3cd02762f74c4e381306a26ea811d4346c4124a1a4dd744528348eb2f3695bfc362237a34e6495b0e6b7943f6d85648628000),
(192,3804,0x867acf1c319a140a7820a4270a6b637cca1fbac28354600320ce0a14d242bf295bfc963708666849fd6c2981a019df5aa145f2ca366cd6e34436a21d108d7b03648a8c42c3d888e92cc139ec412a57c322436ab5f2b51a2fa7868a80ac1a1032c7319497234e832e5c24adb59252021a4cef91bcb58d674ccb3be35803d2963b1b5a2590de2343b51c81075ee52c9734fed4b247d7bc13497093de6595dad71f6a5955ae1ed4b2bb5adfed4b2b7eb7c83b4ded6b76c5ee189ddd6e87b858f76b7485b8fd129b9f69635a8a8a73f41850f80f6230d109bec2203a72c763269687340f496962d7ef39657c3ee3dda96576b71e72caf7adc718e5ebee380cfe5fd32e046b2262a3550e7f2943dfbd10d88c26fb18833d38f7a91652c8741aa30f3a91f6a3ea2d17794f32d568cb7eb8dc898aea1d75afb5b90fc2c7ef6a04bb51fbda810ed47efdbee36f6a9fb4dc6e868d8acfc7fac705c8fd3895c14b83ee021dfd03f27d21b2101e7eb29e08deed4f67ae373b53d9ff280dbd7fce55f3df3049014ae7e0e5915bf6a2435d407793fe65019412d3b4f7b9fb36afcf3f6ed77cafc5cfdbf9f77ca839edfde5515c1c79b84331c91148d61639262f1bd86fe10f6f2f4aa57077e6e1197cd8dd3327fcda223ddc23ef99838309b9b84a8000),
(192,4361,0x3351ed00138fbcf37addf439a56abd4cc5fcac56735230b77d5ecd6b94b311218125750b5b626a948ae488be2ee7315b496da346b8238553ac32665d07fdd850f4d51f3f0eead5e919ad5d00bd481ea183d346e4b4d7b28cc9741f12b570fbcfc476fabb888ad5d3351799eb797fd7a3525af5de8c35f600e79d97bff8ba68805ed78ba3807ff2178b96beed3c9cd83d67012b89d70137cc5823f1601f0f9c9594f6a721daf05dfc9f9c9ff45e0bbda9c97f0bf05d5fc8f05dd1c4f5797069af18c69b90276a3dbf907831b8fbff18f0630657f69e3a62b3f1bf1cf83f6f2e6c23f7dd88f8bf54516689a9970a8a6144f668a67b1668b13d155154f359a2ccb62a31a679e909bcb3d5458b14d1414e94cd451505464ad4d34544334aa527578e7968b36a79cb02cd4d338516a69a660b5d09e6a6d42c5335362ccd44d6a8b458d764a8585aa661093626a42f416f59bf8a9b16289e7b56689672e2d355452ce819268a2c801e02e99672f2a12c58001ae82f78127a660b2a512c5318e20e6c516405053ae88534614b4cc27705e5cc808fc55619495d4e00836497f9a86db4b627b027d6aa69aa14234ad25f282164204305cc0f219cf6aa9e59c438580b9e59ea2ea90baf49eab33179109460d3df1a545db23025a160be29d821c0708701e0522319c29b74c2c05e16505cd331642971d1a7da605e2d8d2fe269b1d4b9b2a03de0ff652ea50b8ea5e2c3ca9c50325b53cd419d3ad7145d6c5e74d03c294b641a8000),
(192,3262,0x13397d2034528d51523706d2c64ea73a60bcf17f49ac96d1039031a3f77386bac6706329c068d735ca4e4299203a3262516652e9503949b6b404d12d928182f82725cab0310b94849c10a26aa62914b186c2d94e53589e698e9004a60ca06f970526a660c79f448469383105ae30959cd4c22125cf20702d0a329806a984c4e9114b505ed80459fc01fce8c030fdc86e1b8de7b9c6eb5e94e2f53416019fb5b6274f583762c523f8f38db54b7cde98dd708decc6eb86ad4376a24bd98ddbc667e446fea9060a26a905ed2ee83652f8e1462ce40ece5e6903b478903926edd20621253beda406e2f87e78fdbce53da0d400f6d2979ae40a2c4cbeb9ed8565514f6f6a4a243abd8bdc542c07807007b0c762eff9d4e94309034ca7543153f5f17803f2d2087bfec43072dd21b8dee9b3d6379bf0ea1bcdf23f0c6f81aaa3c31bee22ee37dc0cd4117ba8df70c1da1bfdaa1378438b7d09ac5de9a017d509a0bde1d4bc80bb87ad75178d6214e8e72712d926ce97a7206b17a26271d092c5fc8d39a84962f7668ea10e95092a6adeb9ef1de0466a0dfb7d6bdf0000),
(17,664,0x479ee7bb4f7dec2742c33c4e84e90cc3f9edfdf42ff4f8024844fcc507989f8be34d14914713e37c65afa87be48a0e88a9f5f07be2792fe2a1d139c48af739e48e763cf34793d1c575a488f7154d7bbff76a600000),
(192,3979,0x3250b44f5cba5ab95355258f0b95395457e1e54eed7def7996821604ed7def362ee526f77e551fcf7def1dae5537f7bc645fdcd677db3f14d7f49f7bb3fe0bd5ce7afe5a98d727bf7de92f969fd9fde9272e9e9fe1428849257e1d57cba2a33ed0f795d46f9762d147238b8d654fac844f89f5cba90f7d72ea1068a2397524a542e208cb7c91a9235c595e736e0f67c3c34f9ff6ef5550d3ebfe1e42e6302f6befc3f6df0f0fedafbf0ebdda1c30075063f9bf883fb515bc7f15c57def7653846419a91c19dbe2cce9082887c441a541dd41869f6107c6e7c4e0c25cf7104458c41974e7eb5069bde99ba71e9bdcfe22ced7c01e3d57e77e00efe11f11771fc82bf79f00610653fbf9c986f43f454178dce7bae813adf12e692fb1c84235e780454045e1fc4b8bf376be25ce38afb17a50ddf15f7837948e3d1f5a8906f942291ef7f7e19f7e1289fdf86e0de2288817b2fe3a1d89eb93d8484f6374fbc7e420fb54fbf6f94dbbbf7f6ad5729cdf73f54676beb25d65d077579549869b3ed2f21909efaf3767ecba4fd5bc8616b2c8f61be5108b1f5d58ac9ac7523545ab273288acfe097b44f744fe0974fbec869376b07b1ada15f47d4fc8ced70ecfe468ed2efe52e83cc5e42f4179a5f76f35a5fbceb8ff9bdbbf689d7b36a90a88db146db60a1e14c2d8aea8e9535eb9aa6a3ddf0b58000),
(5,110,0xe54dbf710bfc2d7a9bbfffb7f5f0000),
(179,4246,0x5da1cfe997f72fde53e52e83cade2eeef217cbbc887a75926af4e6c7c4bc18b32c8f6dbe07d3e5907cb615cbc3e2e593c72f81d65d4553e397c1f2f157b04f8fe05eed7f2d676be05ded7f2d67c4fc0b5dafe5acd5f02d3e5a0f0be05aed7f2d776be05ab1778c4eafc0b5917b16251bfe05ab17be6271fc0b57fe5f48b1019d491a8d13ee3f97717c9fc77f2ee6ef7b7497ac07bdba167bfb0bfeb9e4f5f27f99a3d57d595400a6ef5df9114c08ca3bfe2bde806f6352f967a37cc31e6e6321f0fbe5bde8774017b9a3e38dcfafe620d2e92273e0f3af391b1c513caf93a28db1985935ee9232d6973a32d1f6db40d32c63b47fca932c6911d490adb4abf97b4c1e8fc898356f9c49f7768a18410d0cd86513d88652230cea8c742e87f3e02d92145115b461db3b7f27b412d519a51a83f7f71aaa900708a59d148e00e75c3a3695439e03be748e7b637968fb5da5f3462b18c26fdada0459220a2f9f1440cacb5738065675d723dae8a659054a1f232ca7b51e9444c39a5ad60a986bd2e2afe56d1c629f930199960e81b24206b18a7c5a43ba323e135a8578010b50afb3352efc055a9457185b29057ede7b6803626323a63148b0c8ceca66a2682352b23c57b5c8b344e6be4a5790115c2bdeac4515ff47f080f31e0b1fe43f7077caebd7bcf36001ce8926db8573c37baf2814cb8763338bc6fc00ac62163253d5f0ecaeb8570409e65d3cc0b7803febb16ac66e30c718000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part62 : PathN TraceStep 497333 s672.trace s684.trace :=
  path_of_check group62 _ _ _ (by decide +kernel)

def group63 := groupData s684 12 [
(192,4423,0x3e94e53f7e7dee2a80774c235a0d4de77d80ef8707cde7f00b81de9fd9cb060745e798a712280af5888d43d8f3ab2be6f6033b3a86eacddaf7ceb510640d08c240996a848cdda430078785595f3ef4c3ed4e7582466fd349b4da82e6f2f55e667331c1a8303032e8be1fda158cdc69a1dbea0ad77bf2867fc3f181a843eb44a1cd6b955cad2446ab5e751d1040ba947b457f22ad0b585e4166b268793c5e0c352d639e8d7a3294e08ecd2c94659f1973dfc5ef6315cc63550ac987359ad61066f3cabf87106515589a9a69a29b13d34cc747a16289e7b5668967a67b14cd5514d04a87569a28b33d54501444f3977c5816a9e8b3414e9305aca5b345998c68aa8320ac8620a35d10a68c296998258b1485769eab149932bda7b53501a64bfcd4355a5b13d8354d354d3554cf2b43ab0154642043c45cc25134f6aa9e59c422a4e7353f2545d52175e93d56662f22119835cf668a2a2ed9180a6162a1235509180c10603457045b38536e98580bc2c615e731642971e93cb42a9e613fd25fc421752e12e3b788bfd94ba942e3a978b0f7b672f2e16d4f35067cebd7c549e92f3a681e94a5bf1fcb09397d209625aa7b349aa8a71d116a73a60bcf17f49be45b44a2c9739cb854530a05114e01807f8eaa0bba0d94be3852c086a8aa672543632d3e553571b5ba4786ebb79293cb459b53ce312ca62f8a6e1bb0b9e53cd4da80c805714c6a6a81910a2f428585aa669e82eed3e4aa9b5b81c70d6b7a307f55986b8b10586628f36deb128000),
(192,3660,0x37c497b56ef4ba4b58f7161a0f7e73496944deb7d42e7bf83de68ad631cac46b1518c6919a845a798430e25bc28d8d5058e938b639d898dc6b78ed4e358f5fc371ca81fefc371ce0deee39be453e8feb0e3b11e705bd66bb17ca09e28f2b177a6805b51e505ef0ea9f2012a3cac5e358847907fd292d92f16c5e9c78d8bd131010520cd2f1e762fe469cd1e705eec374fc234a8f31e7a7e42c5779ea9438f11a61f3a2be1580d6e46137e945a860d81858cc9ff4220dbba81ccb3e3183436753546e5bc26aac71775aadc6a652d82d04c3576fbbe66ae3dd58bb949b7b57c402fe0b5a2e39e699acba659cbca84165269905ef02854fac9a6e1adf3cd3fa6d6c9a7b0271cd3ec5fdcd5c6103152f9a69b62f62c4dd34d63aac5ef989e1cd347964deecd2c1e1a7dbaa9b95b8d95cfb1d49baa5369d5b42c9468765e526de5893ea8c946c3c8bc9dba3df665cf7f77f7a6de5723fab104d4e0e9939d587094eafef9c337c6edb86eeed23dd707ddda4db83fd95b49d6ca10076991b593a6c8ea9e7fc3a5e5ba8eed2f3f03b15776979fe4fb150ee2df015439155f80d9f6846ba668e8d2415e855bc3924472444e0b50d75f811c692b91d9d51968e4b3ac9a852a161be09f9973dfbde00000),
(192,4250,0x1ebdbdba6dbc4df314e2ddc003c31b2e0abf4f65b1c2fbd6cb4dc2fc6ecb1d670fab6586e23bbb2c776974f59b2c58bbc627da6cb03c95be22c46de0e11f4f1da50a1f362cf4aef93cefb18ac606cc9bf46207b1a7b1a3b9a8375ff694b674f628051fc5ec4ddda5b7e1f629e9b5565f9ef8d37b55eec6377696ef78d8981b5e87c552b5e07b6677a7f2260647f92a1e9fd20fb5a297de7780ff91e8add7ef010615bebd0181afc29fc7778eaff239fd74e4cbfae4febd7c480307e678142ff3d47b627b9c4c46bc9a8e73a26b4b8c9f135d116bcad8da58a84c523489b138bab3def696fd57169a1468f2891c58cf2e5dcf7445a8a1a390aa427234aeb8b970dd1ca716611a66cc81dcbb1683b31ad8ccbd6a91ca4b99562861f422589a5ca52e5d5e55a96a2465538ec33f978908d88d58ca26b34e656d0b190442c5b1520490488a50c1b6cd0afb2c0a288b3cb1947e5f514b5b17a9c4a81e61ed2fe7d8069a907f14432a77559b465b05c2e6246688497aab58d2d2fad5af497d43fd3405d5b62108f5b777ea5b636564bbd0bf9eefeffdefb6378743022972fa1445f6351ef7ed1be2bc850fb7567feacc321f96abfe2b29ef861eab36fe1a80a79fd5254de3f0fd529dddd27f3be305dddd17bbe305fcc774507be5ee285635ce713dce53137aa9ca12892c125649ba6d2a20942073bd92893865076691af0cdb89de92aa4efe5936dcbdad8536983815145b026012d868000),
(192,4320,0x5c2a2dd210c686a1715b399a4f305ca2ae84fc6d3ffc002fd7fcac3fe2606353a9ed36ccabf9d504f79e168ea56f4f5df154e75269aeffb7f223fb7d783f223f775e1f96f223f87c2e3f115251263b7fe50a2b7e8922539f28dc52a542f3931542e987b2a132f4e7f5f068e2d0b70d77341b0752263860de1cf704fef706be1d4be42de9f1d4bc2a2f4fdbf19957f3ea07ebdf3bbbe546f88e5b37121f11cb67fbefca8a42c69fa544488d4d5edfbda50fb555f0c630f6fded26fe0ab53d0d2631edfc927fdd0717ac6a5fe80f82541b4bead4ccdef9672ccadeef8dea931abef329bcbf8b57dddaf35e8295efaefd34bfbbbe2bd62ee8d7f84efeffabf5946351e5bcc31fe63a31e2bec1afceef43cc08be0ffadffdfaaf0f628becbfc9d721356be4ebcd47827e8fe01da819035cdacd4fc130a023f54e67c2684714b0a238e68ac4708e49e13465ded84239a68ca085deb9a29212d883cbd5296fcf84539352114d09a4961242124b3843996f90b6c8682658a60bd94af96790cf294b9ccb8491c7419098a7959585e3413142068a2788324cb08c3b4589421ce62ff342e10f8f6f241206ae1732847622983b4cb14625c9e23a25ca0cd02579c0b60933c2f97532cf1858996129d240ac163870ca78cbfd54d374c524b351088d304bf88bd7848cbc98742601705c00e429569a57c29502ed482459c92174290133e48e52e59228ec12a5007905fd44694e1f4d5236ea038d2b6c507c965b66478000),
(192,3266,0x5b52b4573f286d84719ab89258b3d68192a9196140cd827cc248c0ac3db41344cd4737ca5e70206a51b06190c8bc531636c14d59c84ed44d2c86744c57b5ba7f09030f835a9297f7092cd134b94665010c54c5fa4bdd31dcaa015cd6965e36d0395afdb14a5195f0a55379eaa99770bf6ea73639b14e2fe4bac4c29cda4ea539b34e1539404074d4e501f9eea77e03fc33fa981a777f6b173e91d3fb0dc125dfd98dcb17c30d0cfd37f5b17ad09f84feb62fae69d27f5b179734eabfaba56bd6bfad8bcf31399fd476dafc4da788a289e57e573e37c71143c8e1bce33a93af7e5ce5e4b0ef85af2d1f0137bbc35354452b66d446351d21aa82c1dd2c2b0ef24aea1cea32be7928aa564b231956ab31934a86b0bf4d3a820d3714a85298d9e6cd2b4d7954afe688e22e3ce5754b49ac42c4c657020384c5bc50835f6e5c799c5416cc4cf7a8d2ea95a1d4a21e20a1ca0b18b71a4a67d38311907773e982d67a3311ddc61ad2807d934cab308928604d0f567171e2f128802362844d9f2fe76af9a3de11417932970c1e1cb107503e69ce5b506f3ea1f8a9638000),
(139,2445,0x7368fbf963bd7e77658fddd7d776593cdafaf0a593f6fafab178c627bc6be899db87db7f5a83374b3a82ed8aab99835598d1f34b49b1bdf2d2625fe5e5a6e7a1f012d3eec00f765a7ee9b849b52a4fc1dc26c5ee189c7b848ed6de2ad05e94663766f5b6d4ca173a91a03101d952a0e40bfe2f1a7f0fb870eed37dcf70cade3f2f123da9220d2c441b7da9d40da925b0796149573928545af1354cbed3696b6abb314ac3bd3654d6aa54355a87db22b2a572a8b933239ec38f66c4f36823601ddb301653afb2f2daf5b65e5c7fc3d977f07720368f8f316ce269c80c10426f95c3530c2f44628ba6cdc7186227cc300be9da293aba86f4cc2889009bb0a2ae3857175bc69faf09dd4fca403dfe96192f666d2aedd2c407f3f4ad44065a4d0cda645e3eb82715d44634d4a4c96274ff9a6dc8000),
(25,811,0x3d4332a3e9f9692ff77d022b5a49eacd158ac78eeb84496abda8f4bb122f7ec5ed4254612a953ed28617b9a1584d794ae2738b11a4e98aaf5b617e8769b386b62ae23a64a84e6e1b17e201fc3786de7de73d7c2a5c5f9611b5d326122abea8283667ff5f8748000),
(192,3794,0x1d063118884a84e6931a527ff7136ffb74614e84149d294b294ce2abd9d81ecbd71c289a89895689a596ccf1cd3533492cf623b13d109a6a0eeb4213ce5b7f2446d8534421627967333ae79e9928926a4c05384d9cb08553d068e6784e144973681b332e83d6f400c3007589e566ae5966a67842ccd3c855207f500c4a70f7c534299a13cb44f24c5e1766945bb4f3cb2966d44b440e911eb534cd186768ce9a0ba0f6bd0006884e94e64de543d2816e649e8124c1bcbb53978185506044d64542699a50f736259c02b084cf4428b9d43f089ed94ba0f6dd03fd57d815f26be8f938fd1287ede339cf6ab95cd6b549be21ef657c9d1a3e4f4645a5ad7b5eaa10a7321c94d11357250df940abe803c7295ff37f8fcedf539dbe62217e5374a2fb24105e944237a7d76c518c2f665882f6cf9e5ea4635a9ff9a18fd8eaf20e03936fec71cfdcd850ac66d855bb038634f638e10005c75981fc87e9668fedce906514cc45d4533b8a81fb9c37aa48362049c2091cb51f110a2b58d12c86b48816565c1fd88d20f5d951ca444e53d5084a14ccf2c2a23532f162a8a88854544015c379ae3bc6fe21ec89f528728aa52e0282438662a390d690729b124a605aa9a39847f61d6a26cc889584a67e65aa40be1bf121abc7b80f0c828e47f0000),
(192,4384,0xa388616abeb95428ce1bd54688fc384d71a3ac3c57d7558faedac50fddc623148c6aff85a6f1d0f071f5e2635956735ce31c237acafa36381ef3ce2bfc4fee55f99e3997feb7ca3503ecff4882847807f002707c8bca77cc0532efd438bde734a2e635cc5c5b98d8b8d8b8b8b76e5cb98857065ebc5bb897312ee2dd2f72c6b855b5dd0e2ad731b12e171a6e1529771318acae99c1dfe58b72e62dd1d8e58974b6486203959b198e6ddbc5331e3c62cb42e1b4b995b8410d255d1eab88b7e98b89885949898a5cf262905c6c32442347aae9c5c3bb89770f1581ed8655205cac34a5a9c3b98a56586228fbb88a0848db85d2ff06d304d31127f37a811aba58284c16b10e96b286dc2b762c36e2be8ca95c42a42c46d1a63ab8594a0541b40a9a2d1cf20b3968111a6938498c7519820ead70b8282c4ad01247328676d7d717183c4170c386588542e19a99a89a6963591beee1e361e28a7daee1dcc305e5862d41fcec3aad70b02178697c45426296de05be5c56aa429ea65617aea561bb0cab0dd64b0d052fbedda4b9e8fd836fe0c52ec930ca74c5c46d804ece869c8cbc529a6c2941f06a4ec495b6b4fbc7b7a718b8c98b864f712a0d634fea6df134f29cc73e534e517ed1f3f9383abc4d5e0eaf35c0e070387cd164eccf81c1e0f0b7dc13ae783c0e09731c3d53aadc3df70b5422fa5abc2e0f35c0e68ab4e16f385c0e0735cd70783c02a5785abc3de7079ae1f039a7989e1f35aa61470b7c578e06a98eb54cb8000),
(192,3803,0x34f0b9ad5e2eef87cd0651e06dbfe6b87c10a42c67c2e68bae5df04e6913bde6b806a3af57578dcd6f785c1e0977af7dc1dff1b9a2ef00829e1f35c211ccf7fc1df71b81aa1d6787bbe287d5c0111cb83c3e16aea85e5bf0b458130b71783abaa28596ff9ae0f17845be8735c1e27079a2b0851bf5785c5e0f35bf3ab2d5e0f1781c10857083e961a413c3e0ea8985b9ae197b210c1ea781c6df3e98e0709d85c42e279ae36fcb898f8daa2451c4e03e95c10b668190470782ec007cb54bf38411c0e47547dc3776b8024e0547643b9a6c86379c378331735cd1799ef0bc61a704ed4d7facfa37dc3ae918e58b5137c4672d56beb62e329cb54be7315a58c745bd19b7846991d720ca41c1af7fc2df97feb13802e125cd29a8c7e90638a28c7f6ee54bbb4fc8800c8aeb1ad5c617b276e69bf2c76d62f9013dbbb6185270917c2bb3c8bcd3178076a5d8ed817c7689deeced170876a969da8ec2df6d0302c846dce846daf75860865f6e300463fc94efc74b1f992ffc8bef6e780cb8741136f011ae6bf0c6049734df97bbd7047fe38ef076fd0fb89e098361933fa3ef9cb3cc7315f4ca517ee7a8aa69162bde518dfc58df012504f6fbdfe4baf4ee6f7e34992ea50a6202cbde9a6a453293425d75295b188d05b5619bde4a95d630000),
(192,3548,0x162d708de6556dc00db0f14b8955416d2b4a584a414c5cba5fd8d08c2da7eb6172e68655f710566d13fe7382920423f3a53fb0f483fb37f7518f4bc3c1b0e0557e0d678691ddf79c1ae0bc29c45ba7c1aad84469d3e39cb0fabde04005f781404387d9c244e121189885d67cdb88e18cf832c000e88df7098dd6c86966eec010fb3f0900362f2e13f8f400d8bf99a7e7e006b6fc80c3bc38be1a1536e34bf6aed8df93f8b76804697fa41da53a7d311c6f8daf39f5c64ffdef53c6c48e0d7b969cadb56de66d2c5fdfcaadf91dbc944f6e20f0fc818658f25e46c13a5e4e67b7606725822504df6c48b8c7513428b2a73f163bcb9d42e1a13d2a57c8d84ce57cfc7b1705bd070c148f4d505017fab04e3e67bfc131011938bd00530b54120e913ffa4608aa058f3053a8d769234954913fe5758853269a731bf312d4f3d626caa0c9b22c5ee55044b97ddea810e6b0dd0e2f3a7d5e9e682e09ea8ad256d7170cb31f79c1545088094b9e41ead98d7a3ef5473c15493c17e9e8b6296fd048e7a5fc8dc6b7cf4f4ed208517ec783af43f5fd384fcbc2482f13e716ef809f2c97fbaff5f4f8efde8a9988062c6c81a1e76fc8951327854d40f71f834d38000),
(135,2606,0x319518fc41e080b7a7ac3ade4d8f1dc74cedfd886e0ab696e10b1f59885a044723223a4a341ffedf99a0f42c58f4448b2fb37ff38547af7fe3bc47fc9affb4fdf0f37ef4abfa2f85db4113638117eaeef5aaffa8bbd6c6ff5477a3afb7e5450e40cf632e39539b459764a9d3bd86dfc67b32e690a0bf73b7e86a7b74c905dfe5c2cb908469a3cbbb04e2530b03ef5892e853175af6fa05fec85dca6c21e4fff485d2fa16bc44f8df5f77823f14dff9bdf9df0f38314919226dfbf8433949a4966a1cfa60a58a8482ad97ac701c221f9bdd37806d9d7077c610fa1fb7a305c5809c163f508c122ca3c14e9540b1c4e06c51e8abdd0641540ff3418e3a551fea0304761a7f4203e36ff83a930abffe8f760384517ea0eadba0bfa23a1edd1e88ebfc7a3248bff2d3cb8b13ca4bc637dc1358047d1ac0af7697c9e604e46ffbe2604e5a3f299810000),
(149,2931,0x1cbc777c1db0a347e2017e6ffd1c19468270598a10e0f0fe085d5c5115ff7ce288f503bb1c168339c2b0c81c194b338fed9d48e9aa88eecfc3b0f885fa7f8766e8e63f1c67b871087c74387cab55e8ce5883e6bc0ccb1fd838268fc1d2ddc57e0e9fe450f78fc203f070f6e0ebe570f750db0a019ae0b20254240f43ba1d24b0d39a1cfabf49c5b18ba84a7c409a394815a4f0a1bad8846bbbc513678af2d9d78af6658febdc073a79fd42fb362fc269f217d9bf1894c30822abe32d3ababc1ff433b4d65e35178851c58fa97360ca098bed432bfe3a76562ff0c41d9628aa502357e7c758bd5fe075aa7b3c2fe076b629729beb29e7b17a50eaf8ae77fa35ebe2b958af7bb66f1147139fa5ee2f9d7e6d82bcce513f8ea55cc267b3f3d870fa4c9ed37d7fe052573adb4d4972a3f5bb4a63df4dd3a8cac58fed5cfcf3225ca739da58343eecd83fe3c895bfe03447cffc173fe3ceddfd5bbfc61dad7adde01f77f8acbe50ee1b07c3b87d3fb7ddc0000),
(122,2679,0x2b692d947780cd5ec1568eb629fabbbd62de1debe9fe8577b5ad5f2e7fd4d6990f56108f9e43242ce5cf974be89b7dd2ed312b7fe58fe1482c4cca78fd8b4aabf962dff58b7b97ec53777897e92f3614a96e3e65ee9fa40e4b1f3b67ec68046b0dfc38dafffd8e5d2fae68674fefe0fd4a7944b0137abf7f47b79e1478c3fe4f3c3a9dc428b8f2bf7d1ac4bf7d1ddf7a4b0d3edbc06c7b9f67e0357f47fab0fd1ffbfd2339163e4e2e19751d520891dab76dfdd5d2e43d665d2fff341eafba5ebf4ca8323f557f1fbdfe452fd8efdaff9f6a03367b655e6823f930c1eefed97ff418c1afc5f5c111c71bdef8e36dfe1c47f0e1d824b3bfd3870076fdf53ff1f8d2af3056f769bf6212c9b10ecfe903fc36f503d2ca96bf114bd9f0b12504dfe96c92c789ec2cb18bbc8b6c9878c7dcea17841f0ff4229fb7eb5a16de18c5812b4162e97ecb6967ca698953fe5af78e0000),
(192,5312,0x5a70ce0f37f44b3fa827c4ff5c7fc967c17fc9be8f7fe9e63a8e2109babf4f339de939af7fe2dd62913149def4bd8e325cba1fa80b9bf75bf2c52be98dabf768c681abf768929d75c5dd3362c38fd411fd2700562f9869faac0163d923cdfd7de5c1e377425ffd20ee3bbfd7e3fcbbb21d22ffd1d27e6ffe1d4fe64ec87129df2375f547df9d68ad45f3b897fef7fc0f95deadf0bedbf707fcfe235aac0fedc8c0c79defa5e3c67fd8c33160c159df6b2ddfa7fa6357fbcb444ef3c8609c80a2432a9490e889d3f6b5cd85f1368ff954bc851797629d56ad6161615ab568af36f0ad9f6e85aab0aac4b45325755bb58555bb65f2b468e6d61db2f0c79b55da3036dbc2b38454a6156745acad584122b6f70d8c442d9d3e8f05d68ba34ab08a44b7845d521705f55bc30e667a4b4128e1259c86a31895171a5b64b8ca5d03bf0efa6d6159af08b6b4655683b5ad90434395a2e4bed80ab5baabc20f39ae15457944504eec5fb0340279f5d566b2f8c216abb65e482daaadd76855722e4c55d933196117ae3ed4efe1c7f5a16e11a1a095542a62af16addf27f7c1d497014c3fd6c396147a806f77fbddf6f777bcdf6aefb7db9d5de14a9bcdeef354b95be3ede3de6aee77dbae06ff7bb9df966a6e8b9e8ef77fbaddeaeff7dbee677bbede6fb7c48bbd32fe7ea96bd379bedef33c0e6783badfee79adf167a6f4b31bdde0b169de6ef5779bfe67542ab6f0a950b3cbbbd5dc6fb79c12e8dbcceff7bbd67bcf71bddfeaeaee4ebcb785c34df00cd3b9df146bbcdf3ddc2dcd6f37fb92e82dade807cf79bcdeef757785a5ba1180ad6f0b4257e3ddef77fbedceff79cd17bc085cb19d14812865c5bd00f9eaeaeff7bb8df34efca5ffe5dfee77bbfe0ef37db82f88177c19e39ade09c4eaf33bf143cfce1a95280220be81a80000),
(192,3773,0xe4dceff75c1e67805fe03b77aa04a253252ab5933df6fb7fabbbdd0d6d6f8d5051a381ba7a7adf356677bbed505b5bd3535bc13cc93577dbcdd8c3a77bbbde8c8a3577232130020a9a8716f4337c41371bddf7000c4555b2dd7bdddf0377bd291a5c4eef81be135444f1d6fc6673c0e677635f0cf47505713b1d48c6033cef37fbd1051b9d530041ddc68d47d938cccbfe10913f05c61e58ec90bef04bb8c92fa802efe2dc6d8bd81b7efdc5c036c05e7c438b7f33790445beeb3795cc99d17d33045d896d328b6ef99e06e8bf5bbdce3c0c7d638c1431c50c5da2197325dd84dee2a4bb54e77127ea11b17b709fc05c386b05fc37503434fdedd9ca10078dda37dbe157c3771556d93bb18cdc64964a7338b16debc627a6e2a0bd50f23f14e2ac5e58dd871162f926bb9c4645e54d37dcce25b70ea389888f57ffd3a9d2d6b4a1e5586cf3fb37fa68a05b0ac369ac53a2adbdce0da8ad514e9aa91692c45fd3522962f4614a6f92fe2a912ade1b07371feb73d3e518a2ab56eea30b2e16f655ec446ccb96716f13d3104540e9f968815bc4d1d49c48bbf652e9aa1d4972c9d7a6016f7ef2600f78c7e32986000f95216f7d94c049374377df8b98078da706c6f6b604e58de56f2c1ad9a36bcac2957fdcc1884ddb2a8be8000),
(119,2411,0x3130c75607a5b2b876114eed4dff72ec24b9883750b7fd5a9a7ace9ac5ef829718a67fe58e9ac5ee4d04c3c4ea6037cd535ff90b89cc0176e8ea95d9534fe5b89c91c7fe29c4de52f8e6da56c06fb7db1c4892127fff12e29b55427e6dcf5fcd6bfb22ab5f38952f1a31886c5630d0a4f2af7db68aa4cb554ea56f0e2ab22e9ef6afdfbbf32c5f7427daefcc37e1aea8df86b7ddddefbfa6f07ef6fbdf3f53f07d853d5e93e6d97435656eefa80dbdefa6718beabe883e7a4f9e7a703efdf2ccff0be3dbb942f0df86f8ee857d37c61ef27a301d328e857f88a97ff81f148eed4c3ede03a503b8ea5b036317f7cf12a74c8777894fc1faa54de4493d9385807dda967e2b893ba5f7f917127853adccdcb2d616eda4dedc06054a37f549bebe0b212277b59bd9367d7d2bc355ee78000),
(135,2910,0x15ff93221ce3a0e9e0738a56bd55d11d5e7b5af69223d5cf6a968fe53be27d1fadc24a2f2cfdbef49a8b6e03768b0c03efd8ec97057f10c6f497bf0e2e4a7e558cadf023e8fd7d6c47807e2e3616de9449ef3e12b79f674fc2549f67f8c784a404ecd4ff6df9594dfe1005505fc57c1fdd509d370dddaa13dc1c3c83dcb7fe9262fbffa723f69f149c9e6ae693c9c89a84c73cf73bacdcd7ab5e4eeacd5894ee4d3bb80a657168f82619d3df51f05c1d00eff94f072b17e734adf83d6e0e464b3cf3421e71fb913f66fea3eb4b3a9bdcc561949c4904d5f1e6d7b504a4e0a4d6244ee52c17f04bf73a57dfc7c1f734af948927fdcd2b8526b6ea40dcd514ba7c31fa7df278e18fddef92107fb63be46140d48710c732b4dcc61abf65f3387de4ddd7c9eefdc95ed9f107b14efb47c21eb279419f87c9cbfc9bc2281e497f1be113206edb21eed497ee7c468a3a7ec6e233111e8fff3ad0e8b2143ca1b81e3d9338efa11d07da7aaebfa7f89d0000),
(119,2469,0xded0ecacb38552b7bfa9909abbdd9cb3e1ce80fc7f6e73fddf8b1be32738e47f79cd93885da3e17670ab385abf2bf8fc95c2c20a63a4e64e3b0e19afcb2f9390988fcb0bc4d6c6d7c6d841a4f29947335b07f0f66655f89628a0c713ffa601d5f622fca18b3fa54fdc58847b00dad8c4e7a107e6a6bfe59e1278a6ebf8bf84a366755456ea9ebfc83e0c90079b7c1f778a3d4f57c3e28f89eafb87145eeee7dfbef8a6406545e5f7c97f05fc8eadc7fcb7f23af75c643c3dacecf56adf6b336b20294eae4b5c95ee73ab9346fc96ca57c97597e43bcc657c3dd921b18afe1ecd1e58b8399f268fecbff3a65788a2c2fb9fe2bdeed2b5ddfe1a9f89a55ca4e67b103df7861dfbec7f67fe6cfe6910c06736e5403fdffbe505bff65f7c9c03f3375febce07a33680ceeef70f97f03dc6f6efe15f28b0000),
(192,3896,0x7a919463ff7ec8bffb73af7bf8d7c4ef82836f91b97fd637d1c387a7f0057e334ab30cc01ad6a17bc08d38bee5311b817490c0e2369b63002600f310e32fe0e9afff3d13f7555155135250f5891c2109a326f8b9432391647ba292108e36be489d07c1d1c8f88f1b5503c6dfc8f27a452471be292282cd5fefe930a1d105793a48a4697412e99a28a37cb104d67c228cc9841c913dd242391c5652073e6d8e52e99436a8cca044183c65e2c7bca1b1c29a66ae16cb1c545650f569442384c57cc9be2a56989a5a9b70acb0a158aa158749f59a93502aca9bac0f10c3149bab7024bffd52a9a167014756b26249146d984d79647c8f7c0a748e489e2ecd7597c531914e11702ace05691d21d932c1cee22288bf21b94416591a903a059bf936f5e42491961a3cc292e590b859c5c0ae5bddd018d6c0e5a675a237b63338d90974a146132c31d2d8724f1ab86ba39270665105e6ce03b054a56d943acbe0d01dacb312759a27b4445242db2f9a2158c9b245335ab49e2e001793dcd18030c8fdf580a16c028806ad0ee85685f5b9434003b292374b18de827121b41f13836cc8e78df848d5912388a52bcc533c6fc3bb06081f056278188ba4ad583106265d84cde04770d9080c9efe870fc7a58a8c5623abc7c6888547b2b0e3561b52ae131e255edb019b1a70ac8000),
(7,237,0x357e2fe1f840f1dea4351a7507617b6bfc6da01e75870a9c00eb40912060000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part63 : PathN TraceStep 456035 s684.trace s696.trace :=
  path_of_check group63 _ _ _ (by decide +kernel)

def group64 := groupData s696 12 [
(192,5160,0x7d7171bcffe16d3fcf4eaaeab6469894d74d56f128aeddba6b2b4b55bb75575d36cc4fb29d6dd4597e7194d5453412556229e48e68a1096384b3cb0b12589a69a89a13ce57529638a78504e4a214c741dc5ce52d12cf02fce6ca59a69e8333144e65fce94aeacc5cba4d2ce590935109a839f3a20532ca5f72d1315c49692e579b6d28d264a224d149c4a6d893db10a942c2a8c1cad25653322d797e7595534d14893f25114b08e584229a39046442b061a988807b60d88537d245094b750e289a947a48a6c168889b53729662d25110f2cb3cd416a24e504b12173ca1a0bd8a64a59ba16205caef1b11dcc8b976ee25db974e6f1943ef46d3dd6e76fb9dd6eb79b63a32dbefb6fb6df01e78f6db72b6d2b09badcee8a6734dbd0d7ebb4f06869e7e96bf44a2b99d9faed6e7e6e7e02be77f3b5d9da19a5a8cec07545fce1ae72e6e7ebb06bf37060c1aecfd7df3032bf9f833b0187af4706b4b589a398637a1833f3f3346fe760d76b4b6a99e4e5cfc18338cae7a183068e5ebc35f2168260cfd7172bcd35adba2e2339eeb6dbedbeeb6cd2e9e06cf7c76099ceeb75b92bf9db72a936e597e799bdcfced85fd7e968ebf41a4d1a180d30333474359696b449275f835c2c2b3ee99f26866962a67e7e0d6e7dfc0d5513b8cecf1cb2be01183d671972e45a56001e248d340ab4dfd1ce2bc97cee14f667d65caf30da4edd43eb8ec62ba47eb55032ed8955188064a86318ba92950188bbe63129fb2679251fb2638467429c7ec0620eda68a631cc5a4b10a018310b0df855807fa998df6f7f3623b039106704a0de07a31d4a56579172eb0a2862b80999ec4410da6b13c6c6445996a0b550dfc3a2072fbbd4dbee373cc6df6fb8e636fb9db733b639b3dd6db73cb6e370c638000),
(192,4228,0x72f2fb8dbee371b5dcee399db6e36fcb18b1cc6e4c49dbedf982fb976dcc6e773b7d4de6d773cc6e771cc177cbbce5f98dbedb98deedb6fcc733b4e6432ed2d24e6373cc72fb8e643006d0af2ddee76db6dc958cfadc0dfd6d42592e2abd2c31fa1b72eb5373cbedb73b82ea9398dc6db99daee371b9dc9696d8768200376de60bd406f31b7daf3221b4eeb99db731b7e5b7869c21b4edf6fcbeef6bb6e644c6c5e8428868db6e994dbe284db19d5cbb39cfd3082671b9d43a73c64db7305f0ebbbc7b6dc731b92f1e7f89e135377cbb42b090d3853c08d9597196e371cb6e76e292604154681730cb4d4200eb70073a76bbbe5f6fb7e6798015cbb6de72db7e636dcceeb6dcc6e399da88c05a9e6371cc01b350450da1d6e461eb992d08019b5b6dcbee76e2d81db2db6d8b5e8e06831ada8a00130a431456ec3f0d56373b61850a64f31b9e586a71b7db8c9438c6f798039b72fbcdbedcd2cc29daef351a7ec284831c482bd0102b03d9dced77026421e373b6617081a75631494dbedc706b6f414f056cb56ad61576add4572dfa16ed615ab5874d76ab2afe946f134b09a04d3f327fe28c1f61df31dfde77f75bf40c16f494309bd07546197e08ddb188b986f058188dc268188e04f846237ffc0c4d10863354dbc200ffb25cca6883eb17a409883eb17ba09507d25bc4a1461e647781a44b330cf4d676aba70ed02aab60b16b76aba8ae5bb8be31df33186cc298e8000),
(192,3388,0x401f8b78a6cbbf01e2d6e1be5865eabc5b85df33c5e2238936734468c639e231e6f111978ce4cfc78db616fe486e7e0cc6a82596a6e841ade1b2c9b4b8989b8e67aba856937c6e433badbed8da26db629d1ecdbc5bcc19fa59da1a7a19fa3af366d59ef65b8cbd136e87b6e1b1bad17b1ac6bb39ec6a689ecf51a39af6de9d767603635d38340ab5ced756d0e6e1c6c84b39ecf512a1b5705a7ba72d69a036b9db9ba77f068eb75d9980da6ded2b54a3c25cbd284b10a51d643a51e224bd2a8769d0ee600dcfb4e027de5f6c83c72e7218462bd77da6e37da3ed7a71b962f0e13d646e03983b0e663ed3dd23e4860a47d62552205bb62554d65e2b633eb53896e92e8a47ede859550559a523fc108424262c724a555b7a838dd39486eb311d2e9082931beecd166437f31791440a44545548f5558a5229681734864345444a5bf010529522e76622b6960abe8c02a618a205d5559a8c44cacd1155b4b552243145cba639dbae8c4ae82deb2cbf44caaaa66ba4e538174ae2c497a6c5ea4581257a41db5a45ac496651f333a0952139a42a1aace9bd1566a6297424cd5333aeaba8b120a98a844738000),
(192,3455,0xb110b37a7a2928888f0f80df334559aea24a868cf6dabb6dd6a6f87ac5aadd52dd10ee6046db800da6c8b5efb0676967ebf473c87f70f8afbdfc66feb5adadfe53a39ba2e11a33efb84612f580c48d3cdaa852347348455ad7158b3deff95a061e45b25c19e6fe5750ec5fc0ead19c1add2229d603a2333011a35c09a0ae97f9972bccb6b1d2a13550f9d0361ad12a2ae36952d98a0c72daa43b09d0daa37da870a78db6a8f1b132bd7ff06eb3efec33b47435fa3a55aff59d5c0fc023d64466e93e0c047c2cc12800f17b44be11535937d75659a58699d5c208cc174b45a849af5e93add76792609ced669d70029bfa77c0ba33f595c2dc9b43e127019f8a9b673551b79b7f56a8b07254dbbf41544df62b4bde94fadbbdaf1ee846d79eff2a1b6e0bb05f7794fe5cc17960d7b2377aa8675223aa1af51b23e953a754f5dea367e2e4a33791d546c80a5b1a9d5771d5e30dde775fbdf8c26ca8d54eea37751ac352b5d55ad58d4df0eb16a8bdd6eccb7c38b3c37a36daa48d794b2fd033719f834f5da3afd2cfbcab4f1517e2bf3afcbcfaddd495891eab45ee9447b46569bf0975a66ba95f35d447a97a14061a9670000),
(192,3561,0x24366044c84b59c85e35d9e485f2cfbf9bb0d6bf1d33b166bf1ce25d325d6239b1edd5644e8a324fca70f7eabfafbff7a09bdc7c0abcdbfb7e67bcf47096fbef07d5f113f69de283e7f3d5ec2a1ec2af5eabe8f7a70efc45bd855e97aa961bb7c79609edccb72556008334a6f0bb9df6a6f8bd20396e8b81dc78cb2fcdb3739d83619fa3a1a3a39ef62a5a0f6d91f20d816b6f81f06dafd66bb447c16f91197a254d4553051d9d5643fdabee0c1d5b04183f2df956fc14cf6e55aea82f36e97e58736293a32cbced0c19a6cc91b24aab674524db3cdece9262e4eed156017240e2dc8fc0dff3f8478f1f83df2f05f98c0e977cb8e66df85faa346bc2cd7edb746bc1b8d1d5bdea59eeb5373c0e5b6e39a1de1cc3b4060394fcedf5d9efd0383a259e4a7cf3b594abac1a24f56d0c1afd61c5dc93d53651ab9d31a1ad72689c1a380ed37ba552f0b441a0f8d88ea5ef8959e3b3a1a016df17b8ccd80342a5e67a12f4e0ccd02cd4c17740930e6e9d3b7409a2aaf7f9ade0de1a806f4fcb96dd6fb96dd39b6ade1bd3d6a0a5c6df7cea07cf6d9d834b3f60ea095a2ea0759f7ef30bbd9ceb75fada98500fad5a359af7bc1844a7475b804e44955f16a6a08000),
(192,3305,0x5a22d4256274e028ec175cefdfd2bfaed6950bc65e90b415272d020487e903a37b62cbbfa37a2b674aa07aa87eaa0c474a289a8d06779bcdc9152e270ba19c2dc8fa6eace5ba756746d75e4392d83f00d5a6559cb34492fe990bb056288c4633b5a2416cbd2ccd0baa8d82ce7676b4068c4db345985c55464b5d4dc73d3c0590982aa471458ccd2174a89b28e19173e99ba2651b3d80bfc8fcbcde0d2bf7a83d0eac80bf1de2017f2ce7cabc4031e4bebc5badd3a01121f1f7d6d8ed7df271bcdbb7f2b6e77db9dcd3f94edb5d9e3f7e5a3834b47469fca342f940c1e8b10fd382febdbf93922acc3bd348cf229c7eb20116718450e8c41fd082374fd2d754751c72f2d76bb3b5b7cb8bfaf0a359b0ad669804168ac2be406ad637f525cd2f8df7a75f7be137f1fca7993be3f8ef5ea95949a0552b12cf7aa56c7b9dd6e44e2aa8b5bcbeeb57aa9471f24f43b96de9c06dd4cececfd1d1d2c1a3554a39980d886a248e1c961603c494dcac6e13aed6693921cde4d6b6a8b3f75069cdb635d7efbbd2c0eaaea9513a0c8445e4e6e9e02e0951496aa16a30602830b369bf0000),
(192,3556,0x646f8a28a9bf21f75e63d5b7eac3eff00ef9cadcd4097aaf8edf93c1f16afe15dede04d6fbcfac74bc22ebc28ebd6d293bde317dfe3aa2d7f8de3a8dd77b1e3a8f8c97daf1d4a11a2233795f1f9ce97dc260dfa97b7f6a912f7ef6ff7a748957a69dd069c96d7e4afbc716e9ec9e739b1a85f89d0d94732826e8ab2611a4ab5282ee9f1e18d9679c008defd9676c0a2c637bad4aae306768d8456b8df187416a33745ec226cb26c232596daa9a9903985c666bc205adad9ea0b2ebc6e968d6f740b7a759a65aab7f5f530736940995faf5c40e27671dd9287ddba6625a266d30883c9d79607ee8ae43b74c8597e499b3cf276a721b467ec1f0ad57eb4d7b7d68a88c444e81427b5a96dcf1b22cb935b9c22ab3821140a9f0c96dd050b2bfa05aaf68d1e90611f3164b2d691d96a6e77300c8a1ee19a471278cfd03c01811568685b853afbb4c94681b83997ba05234fcf5dae2cb975c1b559a1516a8a1a7d7aaa25f55bbfc440fd54c50f796dd25610a67625256dd58059ccb2fcab28a4f554e4496a49cf5a59f7b7a98e889e5af5a61ea4daf54e28160b39cd4139672dd7ad2a269836e6542cb44aed44c8fd59d25b440e3ae62e69682dd23bf5af2d8000),
(192,4682,0x19da742c173ec80267f007404e7f283113bfc4fc199c4d7aff066c6c3bfcdbee1deaed4d412c352bd7af5e12ab74fca766ac743f8daebc28468725335fc999968e7ec306bcdeb6b4086559fa3e319ade9d994d115a437a0be01d50ca621e298af9884479bccec5a09a03e990f6f80e1d139e5a6e34c88d092c4d6e03befbcb8a85ae4cfbfaec05cfae8172bcb56f4f87c6e5e7019fce7ee79eac5dd36ee57b213473c269e527fe13efc3e978d1bf1bb3efc35f44c5e952e554c53c5807d5801fe67c5d6f20147d51b3f2de17371b3f8ae177413c567d2781a799a1d087f33f6a1f5609d8e8aaa6b77a672aa9943f9b7b55bab07b41c79ece37aef8a357c3f4edf17df245f63de1b599f8376fb72a1537dbf1ef9c9c44d73df10b41d4ca78bc93fe7e2f25da4befa137bec96ac4f9d256fef302fbfba4b55c5114edccb95f103581af66fa68d76bb76fa6d156c86b52deacf8b3997369ab4eacbad2a1856596ed4fb0f6a2bf0559bdc5ef5be3de9c6f7eb11acd5be3950f7c3f0ef5137ca80a37a8bdf507af5332c085b55adf499173a85b3122fadf000fa7e8d799de6fb73bce6779bbdeef398df733bddc6f779badd6eb576fbedd6e779bcddeef75b8de9d1c5b9de6ef99dff33bce6777bddc8451b7de1e950b6f37bb9de9908de6e8ebe0dd6f798dd6f779bbdd6f37617bd1dc6eb79bedd6ef77bedbeeb77abb9deee379bbde6e775bedc9d33cc6ff9930bc9bbde73059a9bcdc6f77dbce6771bde643a073da5e2c7bb019badd06c8de6e434e7b7def33bedcef4331a7058cb77bcde6f7701b16f198e36faa69e770000),
(192,3476,0x456e6379bddd89d2dc8630982513f14e8deee0b62036ef377bede6eb99dff31bd35614f0816e0e95bb3d57e2b06146e37602b4eeb77bcdeeeb98deb51c5368130d4f35238b5a37adf48e3e0d7d6a477452f470e72946899fc74bd367393fe0f9414bfa3474d826fb93062226ae0be2f873ae64ee6914ee8ad8261dcb7b4c6e357747417b3bcdf6dc5d062ed3d29ff9dfee77a3445be2ee371bd1878d1237dbe3d76596ff71bddc7343095cc87418b0decf5dee65989bbe637c32b06a6dde6e771be2e426ef7631cc8bb44e67782ff97b30f149f1a3c4f434673afe07e716abeaee8362afd419396587d5dd04c51578dd6a89e83e1a7b4c85a78b74219ad43c48b50b15001b748df6e079963185f6798ddef0544f8708752dec45ec7be5cd0a9ceff73ba6b02dc0b483205417302976dfef375b76f8a658cdadbb17056aef348ff3b023d2894a79a8ac74983d31fa13933f3b05fd28b2a49f8a24aedd64cefcc033b70dbf32f8fba11a81f149f63f23693162f140afdbfc8e1abf2699f295bfa7c3c5f933c8d60ffcdf90b1e0e8fc85b5f9174431767e45d549d95f90c49c9c44bc7f90c7298adacba0fd698b629bbf246b3f0000),
(192,3734,0x194475d76db1e86af57ebef59e231bfebef7ec94eb7d7e1defc8aaf4c968cd72b8e6faed194fdb7d76be9fe41c82e31de62b42984a1dcfadc866c5da850720a9d6fadd747d7b8d8729061ca030ed9f5ebd6c8a8f9a4a4e06bf1f253e39698fdd8d6dc04f8792977b727bc996195f57ea95a932eb7b2c59a699e9aa3c24f8792f77b751a4cf279d9a6c5d1528a8abeafd42b545415debfd42abd392b1f8094f7aedc9b4539df08f83dedb5403af74550bc7f45dd7c41df73f45ef5be92492e42d480568de5b11896ea5b1944db76f12f440f87842ef6eb17a21a1d4fc7caa8afe02a2528e7424a13bdf8fa757d09e4a41464a439be84ba97ec3287b16aa3abf8eada04e140207bff8ebb57d02b8a26f37d022fc29e395f2dd1462ac4c5147a5f8db9cf609ef943fd9f8dbed9c522f57f1b768fc7a525b45d5f8f424b609a3f1e7b5826b4b5e97e38c71c52d4cb63ec3aacec7c955f73f8cc5a5e93c5f8e50e0a15f8e4eff3b2dbe7803e1e55bdedf1f89ff7b79321a4b809fbde2194073848fa5f896ef3fc5649b22b189fe7da4a3dcb0fa52906cc3d870e792d1473103d6451bddd54a8a1e8e7f114d9689c34dfe17e7f861757ddd2e968f65f8602d80b294829e6fc3c925b94bfe1e3c0fad7aa6d6b555d4150000),
(192,4862,0x99eba524e573de949fe0789f505c02fd73ffb826f70800eaeee305d2ba1f2f705469ee7f813bd6fe0b8c51007e828815449aa2023ee44238aabc42b8b9f70886c6b1c7e0b7305d320e0aa25f5ea86b5caada7e54cf74f9e13d6fcfdf7ab8bd38d771fbeff1b1d290c5fca348fdd7e7c3effe02daa3340c2ebfcfccbd3922dfc1f9e2db60af9e3387e7f4725ce97cfe74d110fcf4847a5295bd1b10fd048439e5277a9811fba7ccb9eb7e6c7af39d58e9a273cd4179dbfe66413d5dd3efb21a06da934534d6c8699f7ff2d757aa6747cb5fe97cc31259695f30b9e35d4181299c9cd56adc30f8590af7a92ec79dcbf3b0b1d5e2835b223fcedbd5f9376bc0c11fe761e3ab54609547b618ef375eecdf39f89806f6554bd6f9c8d56379a1e83326fb736823c2ff1cffa7f1bf3f8e7fc5f1bfd7274dfe399d1f1c09f1f3496ab5c860b292a87662eaf8f86fc367dabfb7b5f176a5ffd52e378efb3157ec3675e262dc24efced59aad5ab36ad3fe68e2c9cffe0aa283ecdba8b0da597f8603fa7a71c4e270383c2e370785c4e16ff8dc2e1f1381c6e07038dc1d5291bbfe2f0b87c12c9f533c5fd76b1c2384d026fc19c19940a34f0b8bc1e26fb89c42df978bcd7038c52270f87c2e2eff8dc0e1709e5b4eafbf98d0d8737cf36318850f686e7b9ae72c4ae73a2473dad79dcff247f24902542cbfb706fa6ec757c849a1bc78be5581bc4162051e7fe99726f655ec9cacabd78a2f56027078bcd34bf2e27078bbee21ce28b1c2e188aae28adad52fa915869ecfc559251a74be508348a3b6bfcf2eb726f5ecaca0f81dd7aa2a59d801eafc9955f261cfeb96fb44691aacd24e3390000),
(192,4283,0x3abaad669e5ab4979a191db83c2e2f09b26e2e1f35c1e2f0f8dc2e0f0383c53a638dc31985b5785c1e30d5d7a86d2b3e071387c2e0f0cbdcb5789c1e1f187131cd71ce95c22f638bcd0bcae0326868e6615d552322cbfd12dfd0c5293e97fbfd7572fa9428d7ff5386f0383c3e10eed71846f935781c4e6f87c0e07039be1735c62012387cd0972e2b4243c572c6d6573acf16bc3c6a7c7555df115aa7d0cedd8b58563087ce6fb734d74d3e669fc10ac62d7894fed16e9be4d5a79bcad93d290a4b6dffcbf5497ef29901c1e170c7676e0f1f57880782feb9a1d40079b6bc42003288b27d1ce11ae1b7eb8e071c6140d28e6f82e0a57001340f570c4f3291a593e95a55af0f171093dd9e1880926200012b9291fc30efa4b0de597f5a0d9b85ce0e0f079be1f0b81cd70f85c71ae2e100761dcf35c3e06835eb88e11c7342142e2010f2f1383cd7138dc3e0f35c3e26af1f820006f40b71abc4a4ab4fa49e9f7b7a6a31ef2050af2b89e02fc3f35d9bfb71f35d28b67cd6c797324b0979be6b692e7ddc7f35a1e08aff5101c8b27e89b7fa7154856d308c9ad9a22d2857ce5f9962f9b0d63a756aa6e8d760af9e74e857ea9e1d4ffd25334389c0f95fdff24ee65b74d0ced6f37c93925cda737c937b4b95ea25d65ecbc9caa835f999795979193acc8cb2996f646b32324b17bc01dcd70b9b1e7f3e1f37c4e06af148301b90c86381c51e9d734f5aeb8d781959d7465812bc57dc052d68000),
(192,3259,0x3ee8e45e60e39178df6ab3b1e01b85396babbf76c5426bafc98827717f46fc9891aebe726210bf5c9895c850ff81ff2f572e6656590b719792e39a2f6409f2bc328a4fd6409902cd546a69a698d1157c8b260ca11b47be1404c67df745b34dd1c9ee02f8762631767272128d71c1acb2e2bf9c5aab71656b2a38a3232dc75c64e5e01ee3d2e0842b7d6f3c9deb8ab68574c4929509592757c04a780b6894a1f85d746fe859e7e1f17a91797d4a3372ea6246a44c5528047d00129b9693d5e171f9ae0f01c114713549412e191ba4a8170095e939a72b9bcad239ae1919c4a70e821f08cc1c9c707884b4ef2b9bcb6f2ad9878972f1a15aef56eb5f4483aa325c718ffb397f7e0fd7127ae2158a8a494df7148d18e0718d86a389be39d705cc18a009696a8052431a50b27d34ef4af5de2b352a3c86261e361d1fefb5187f35fcadb3b655c0a1024d36fa70ad9a09556c0d44e2240117f4241b6df7138dc016116036912415526025111c0e33db0970f1a6d8335782f6db73b28e36fc232050136924b6fcadb6a0411f536782040d9e360cb8b7ad746c548000),
(192,3470,0xddd7ab2965da2e57a406a5e8eae8810dc81ab72b8a988a288b17c7002b752beebb5baaeeddcefa892acb4d1c70c4ab2cce6b81c67bae6add4b56ee42965aa9f4c5295ee5a3d49be9fc3bcfdda49a7863eaf877d5cf37c3bea23e1dcc4b20951d4bc9cb2322e57a2961ba535895918524d5a8244b4fc0430fb0f83a1ebe747c1d1de963bd792be451b62d529735e3252ae255c6bc462e5141d2ddaa964d14c2311dd306c4786b3c5ef26eac9878e592099f6f2c869870ca537cab9cf722b3d1128b0aa01b10639943fac1a78e043b3dec1cd4f31a694f377a5c649356bbcd2e23e42ca9a271cab77cb21a4300f9a9e8e7de1379227353d1cfbc25c910a54631316a3d95aa8efd11f6e3da1ec7236a902066bd392e9dfbd394b80518b869e9aa7691d7a7e2a4d50d3d151cea995aceddb4fa47f2d6b9a525dd38726b1ba7044d689ac97b1b7418381f2d757d5dd3e8e5ca6195e6cc37e7acdb65952d6f5e534937312b74d25dbbddc1d37e802a9f9ade1f54fdf0ef14a145339a9f6dfbc52fb676ae0f227fd5e0f224b11e70a544b7c7cac8b2f1cb5493f47a196ee46e99c94545e1779b78a6fde65527584868e2b2be00910000),
(127,2475,0x1ef12a99fd6f13e3de5b056cde47afbe9f541a31871543a0e2c16287fc9f0f14d7c5865eae3405aae2d6f8f29c2f38fe744eaf0f3385e619ae38a923f152e3cf4c8d4f617a435c1cdc13babf39dc7ea9744e8a8ee3ee4e361d6df739f809c5ba8e0019946b5121de3a741b344347738a33541a897e28c2069444ce6dc0fcdb924964fa72a9fe6dc139f725bec3fdfe28cb0302359296d60487b2bce057e28a937ee246d65a3733191bdccafc516bcd3ef8a29a5f1ac5d5095e97a1be52f16ad6bb97e1a0f8a13e295e6e286ad9757e2cd5e2168f7ee6c233a37571196facd1980bb3734bee955baa903b7dd4aa0548f4f3fe0f93569b4c7fefa5882b43fcff7661d6da9f23d6329fe1f54523cfc198d7cbbe5263580a9f81d8c5f07db02056110c292457c2fd36f694efab88ca2442a94913ff79c5c8000),
(192,3650,0x1b493d4e7030ac7eb7bc90310cb3066776610cd8c7eb952c269dac82c801962c60b0c2ce955065b043b82ca339f4b14b96686566f4a86150867605f3421a4bb8342b864dad2ad0bab53068c459728c864e332f2464035c61b8cabf8eee792d5081001e8cfe33b7abb4634a16f94b84a0320bd904f6894da5ab2b0bd609a059b169ab59f0d5d31e358bcd8511369e86f3144452d286d405f20ba5fea61c173267558679c8bfe42b9a4d2d333ab379709c1a680595215e8323f8954508c79df2066701ed6f952ac0d4beb7fc38beb08b1d705519800566a17285cd380c1822e2841a08659269817e4b828d9a9d6d9a97eb5efa7950de0b111e65ec42bf7332fbc11c16d9a9925eb8300af2976b7a417769ee7ad6b7114d0910203e711569ac146d181de9ee05fb2f53d8a5af17e3ac45f1bd318f83fdc37c1fe229fdde9c446f7b5e49fbfae076abb3630eba6a3f889e6ce1567b0933aebb252a16cfc7216b766aacfaf662ce1bf61a3f988c24cabc2ae9b65e45ab67c5316b7728b6679613f62b9d19536f0ecd75fe3eaafc8006838308a34a2baec576c208c3b41b0cf1ede9e5b772aaac611489855615b04fd76ec6161d8aecda34fcf0aac5aa9c234735555b024d56eb2ecfbaf920000),
(192,3372,0xef32f8dd6818468f2af0ec59ae8f2618745846309e19a549a25846784a72b1878562d8ac15cba0a34e158aaab96e934e8b56848e30ed88a88dc574350230ad343097ab6282aba5cd615d49348cadd172dd9a5ccd3552047415cdac3b34b9dc456eda3fdd0288b3588b08518434cf2ffbeb7c37cd98818d27fbb20878adf8cf467d4cf530576d62bc5b0c5d8ab128540e19e25356258ae84b8a712e1196c62f16ab14a8b75d276639918b56475cd8997e5d09be5496fd2d998db8949606d8c4aa908c68c2bfc1885d925ab18b5d8aa98d2ac6080b0244b10b6a93b8022b63e09d602c4640ece92e55abb3847eeeec5bcdfae765f7cfba2656f8fd6f861b19b2a5eba2c4c566ff741eb2a7d8de62042622e4876f53bc0981cac787e247337d06fbfe21d1881292ff44bc08d8afa57d581192de23810b17a7094b28f0d7197435778cda6ab433ae3d778d16f6df7634b73fc1f234ee7f7b178d0dea3fabc0a4b96019dd7dc2dc4c27febeb9ac84229cae7c9e6a62b101ea73a8fa4764246f9cb7c997e9af49148f89f089d4d890d4f1ede6bf0de43e1e5dd76c893db8dca3d7ae1bbed25dd4988000),
(192,3592,0x4359767fd26be6cf8a077686bdc5df5e8a29228df1c6f6d7a1a38dbf7574466b6fa1bd23a391ef8199cbd56f22469317a98b23f727d4f809a6645e6825bd022b56c7f2e75cc44342e5acb2fd15e8e374808489c996de9f78d3b85ea1d9d0d8b2fd25e6c4fe733d7ef284f69f1ed37bbef9ed38be679268f77ee6c04f0dec3ee1ba5b96be9c1fbfe086806ef1180cb27dbe93555111a468a8ad6a23984d456161a35ac53a7272a314de812f461d52c4788cac329f83f0526b48cd9116dd0b9cf3158e468dc42c862e06a1b5e6e63cc2b78494b09e5f431e53670aa54d3974e859e84d632edd0baa416e2969b740d620622f724638d0d46c5eb428734d0c41694654a09e1d4394b4b3c4d9191d21603db30afa448e6784d69d905e95e6831c7bd0cc39978f3f03de30d027300b5c032d2d51e83de89dc7b6f7c61240efca6f2d63509cd2cef3ffb5efed0dc2d06f3bb45e5bd6b1d5fef9ec6522b6bc3e2e584e2c7798d0d522a095397f688b49e613bbc8cb6bed7c68c9d96c30a30bcbbb65e92f35eb4d108052045133cbf8b6d0e6f2a3154acc158d664856341823def8d37e2a709209c81c3642945d53698f1734c7a0de2d83ba1a42d6372a597848c7486aedd00000),
(192,3458,0x16898718d91198895b25d4e524b31a5a1cc2687b92e8d1bbd82e10585b718288a83386865524f84f45843f147091a8e983be0bc98659d5a69a3354a66e0a03a419d36e637200305e1c6a53d2a20ee9b8c32a557070252174d562f2dddbbd357d72fe7d5841ba4fc8f78c3525e786c76617d4f780db63797da2d59a5fb3de0b8b6d4c5e5e89b85f3b3bd47ed0e270f8bee6b06df59ee27687c474ead63eafa8477b7f281f145908e38ac9c56efc5dcdd8b4705e6e79019b571d682ba220b1845dd88333b468870b8085597c72620a5e69e83d97e4617dafc86a6bdc1cfb417dbfc8c9cbcf7e539f8323d2edad95b77f8faefa428b81643ee4f0f378dc8b10cd43bb30c88e2695cada4adf79e306e3fa9c5f88cdb78b6ee0ef661c67e0047aee2675699b344597daa06bc2648a04089f44c9354ce39248a28c912b9b092274f243aa33a8b951937589233ae4b41c63196b99f32e83d3ab8fd2c9b3b871b95fdaeae1c97af1d3fb549faba7c9741ea4ef8df689275754a4d90eae47f0842134e2f60a046d73d5ed7c35c8adc9f1a4711169add2246f48da5b511fc40f93e257bebf0d666d8d626b49367046d7b6252cd442d0000),
(192,2726,0xa60a538900d9ee488b4188cc99e4f256ca722f36e92b637170d5a4d42dcfa36338b743e211b956a874357958da1954821832c360751a69bcc66ea21a9a8c8d0b7d1478c7fb2db4ce4ffeeaf3c7faec6fd8998ff094a9abb10c7fcc42a17c3094c389a5d1910b6623c8ad437e55f7e93c891912e8db48d0bc89628d86a508ad2248f1293a8b81183041304f8138ba48284a217239e1ed027308cada22890539a9662138d4a31d3371138cda7b1064b8eb4cf42834d82eac32368821a2278228c2065c738025019764f6c0b346b833a0308fa4846a98e68c60630934b19856397159a4a5c0a88c0453e9ac0e289910e086ae23c9e256dda2983a1a4a432a1d16905cca46972ed6ec4a29470d05cc388eb62341b20b435e284204161d00813301143c0201c206b6f130b134b4d2ebf234e744095682d1d1c934d4cc55fe7588e885616ebf327a30f9afae5a3172fc8b124d58be2c2540000),
(101,1898,0x17ced5f73699c455ffeabac799cd8bbbe82a5c9c89b8f4577706efd3cc0f49aeef404d2ce359a8514dbb272e859bd8c07f4a2ccabebd28b282ff2e68af1875bfcdfec38bb3fdf8b1e80f77fbb00ecddfe4383b387fb2607610ef784ebe1a97109cf0e753d849a213e49fdf162f00ee04374045417f34055299ba0318d9f0a0379a2d47b0e18b43f58e73459d8bc785dd16505ea6bc13e7c28673c06532d701c9a302701d50a9f8701f88b61c6f4e2d4f419c3a31baf5a2c04a67fca231f37af032bc68fb2f0cee49cf88bc96313ab03abc81025d2c0336bc9982ef0ed49cd1521b16e2b839f07a53dc1a348fd298000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part64 : PathN TraceStep 1076217 s696.trace s708.trace :=
  path_of_check group64 _ _ _ (by decide +kernel)

def group65 := groupData s708 11 [
(192,3293,0xd6563ddf9566a182b7ce606193fdc610635f1bded6bd1b2248f57b8ea2e25ee88c1dad5744ad8d232eb6a3deb13627298166b9ca61195ca22891c5c288ed39f32beaf8d0cdc44e3365f6973cb8ead70700a336a3cbab42f837886511a66b8dce7b6357500a60d795b4c0b355cb180287466554466c3200d82e19a3d3ec878eb6044f429d8264f7a111c794006a30a8e94f34de488a3489ad29d22400694bd98d260f66a108f6a4c16905cd3234b976b9a62a787b17a0e39966a469233d28854041e0370e425e27469a2e66a817a20d0d664d487518a12645751aa259b7cadb8926a2685073ccd352572df240956898abf518511f3df968e892afd3189e6bf5319ab7a9c289a5e560eabeac960d7e6bfd5a5743d2616e10ccd093cadb21eb83819a94b8067834f3051a941f7252ff48432b2865ab1548c313cad406880aeaa1633caf3b106676e65d07e1b618ddc831c09814120d1a83f1a2c2bc69e9a7328d87f6914a3a1e2322485a530523c78c61b936e2d44d8d1d4dbc251b083960b86da04173e37882e550d41f60cb278cac762195b6b0ca34b006dc18d08c80000),
(192,3394,0x6237bd1be53db5352f55e72cf34278e6813fdbe13d909e584f084d5d96484d03b2259df6191ce13473c26bf6489a531756199a3b54b59be02b7dd77b2bfd17b5385ce65e47d1e1194c1cebb2193e0e75d868a8e78c8a9f073be454d839bc8cea78fced51e676fa23bef542c555556e8a6ab762d59aa8b345bc239e6aa6a2e7cb4d8b5559b54536aaa2d614f6a83aed629b749cd145463cda9ed9636d8a8b75e7b841941a278d59e0b51856ce77952e628b61f1582b06c89ed1622aa2e5fad2e6d4f841ce2d5345f46624dab36198c3daa4d522b9c3484f3558b345f35331e2b9cc6d766d53416225269a20a27b41795bc1783889e5acd8c2a197b2b162ac4982e1967a0551acc9a6ba1a9077338daab18739782f16a2ac29c00e01916ad3538ceab013e73555d53d0cdc248ce7a832560cf85d8b5644335a15bb9cd5ad41ddb0ac59b2d301578a270bca60cc15d1d03d9a456555b33e2c318566fa42a2e745683ae65baf39c20043527e000d0673625562c52d86d1d85c55831e27c218ed08b354f86175a3773ae55d25a88225afcdf09de474669e735ef13ce6bdf29e13d129d96a659663b14e740000),
(192,4667,0x32b04a9456bbe659677d6a73598a96f84a80a49025a79e898e7d334d62527205e996c4c5ae52e83e2e9c2108c989240e7f2464d5909e84c529560fb788adfb949248e38e49020cc9ff2aa70ec1a7ef523d65d07c8d384908c02a6e014f539f9291bd5029116b7cba9cced2c5f76884170809d7fdbd57400362f73f1924dc006bdf6957fba462c5d07c9d334f506c7fc5ab47c44a66b8d597c917f8b12b3175d5dfb8459b3a528bd35ee1a9ceefa3e0a687756f9d538d99bdd59aea45867c007aef831efd353df2f9a047da57bed118ccb84b397397180043d802477e9ba116df32a07538935f0aaa90c44f592dd7add73857ad85554b9f2b56a7b3512e725ef539b728b89eb080903790b75e7785314cefcff9dce3702b2375bc63f07b9901c5f33e91c4911badae92a771e778fb8336e9d3e47f4b9e1e6573b16e02141d63ed6700c2c6bd0f37f5d9fc59ee3ab6642ea51cc335f412fe0d0bf9daed7dfcfd6ebb374f3306860c19fadd7ebafe76b73b5d9c73fcfbfadd0c1afd6ebb3f06669dfbf9d835d9faecfcdd1d6969a66676719bb6bb435dad2c7260c1833b0676b747373f3ef841c19f9d9c5d0781103beee8cbdb0675fbe1d34e7ebb5bafc1a1ad6740ea1d34ebb5fadcfc183403a793375dadcfbfafd7675fd0c17f3b3b3cccc5fcf6810dc1d16b8298d768160c39cc2cc1a9e9f9f1019d9ba020a931b5fd7e6e7892db3b5d9f7e814b38bc8d7660676a872666c3599d7f47334706bb5ba0533195fd1c199a0d002be27ba75b9da1adcecfbe580219d0ced734e62247b1871127a88f707021eaa31940000),
(192,3247,0xb9d249e9e30cc022cb01a707fb5fd1d66bda3805607429ccccf57050b67e5e9660a92bed7d61e0aa18d37f3af9959ced76b42759ef5357ce6c8b8299fae6a9e10b8e8224bcb3d8a28a68a2c5160a4eea29e5adf839f9300f05f6a13368725ad0d11835e1ca33b5a04f4021b556a9399a59602809e80439901e32119f995cb59a37f0670cfe33b00d9cca78ca54be5d07cd89ec462a15b5b58c72b11a7626127c4e7541e7e52307add69aa880000d818856a3db33068df6801d15b5d834730eb9d66c331b9e1e7e7335d9e0a0d9e80c0638162bf4eee33b3c70a0cd8d0cda086dfc580c5ec3df69e7befdfd687d2675de741e7f68fea1bb43fa33a4c4941b9b31d5a87dcd54ccee072038a538e35b95a72113c30e412f69f4fefa0a5a210e021f53c458a4f25154c0de9c612a75224d10733453d2208fd27eb34c348c42183c3ed6109a2393c2b1a3d1270f28de9c7a22e21ac1e829e7d0ed3f17dfc1cbd4f3d5fd1b23432038e3b8744943be6d5958d4216040287ec40d4dedebdd60ec3fdfe0428b8b1d03a93400aaa87548b146a6b6c751b5161ac8000),
(192,3657,0x43d281e57d9b1677e043b626abf7d395ed43b51d11f55fa9a4e75fdc4214972ca0278e47097b4f7df8702b25d07cb041ed3d1fdfbfd53eec041f7658863eea65df7245346a7dea191334f350c8d542578b542553d3fe18cdff1794284bd77b7130fbb80f1990fe31f3a272cbd48cbd387de53d69c6f85546a449e0d6f8ba88ef273187e1ffc2ee3f47fbc5e07b503d7f7e53019ee0ddf3bd4029bde0f359e0f53f4f95011f86bd9cc890a7ba5ce0eb1f6da7abe56eb844808d27992eb3683fe2cffc37b694f7850f206703195cb0c9d446f330c098cae1ec32298180c33b825bf0d55295f8268a59248150b0befdff3b0fdc5d02d615ab35e1574dbb55d56ad9beea2ddc3c2db4dbc2c2b56aab67471536f0ecd76e9b76eab464b2b75576b09f83c655d762bb6102c30955a33c789ac5bb86ffbe0c229130aac2b76ed15f3b1858762bb262e9ab0aac5aa9c20b0aa3c130c39aadd65ddad1410a82a70eba4d20f08c3216b55d7647822db2ccd9aab343b6ce1dba70ace1dab26a59fb21e9319c78e25994924b14c556512c74aac961f7e2a0ad8622b87612c584553b372dd222916ad0a0c61db1331398ae86af2c269bbf0ac56c57d5747d5854b39d055b2ae1ab0188028b748209aa8000),
(192,3216,0x18c3b2c31c22e7963d545b0a66cd75b5696134ee69af0cf1efb5a2ff44006089257d1ab02faa9025584130cc75d8c3c2b16cb7882a11e871a9b26153deda75961fbaba0ed562a316eb6a11d2706e58878f8446ad9c17e5d09f2a70d7b82ac4a4b036c625548482362cf189535572b18b5d8aa9a05abaa9ac45c4a8258ae93b8207c280eb0a06ba08874972754d8af14e1a263c62a065559aa049a6c178d0da7129c607a5483855a14a5e96ea51cd4f42a1c6d805317b714cfcf8f6fbf8221525e987ae8924ddde2daa22dbd74446377535781c2efcef1cb3c99e54f023a5c7565b504f2587eecca51528d95da0f8e3aca21734739faf94533ef977940ee15aeec2bc1a3c47ea4412052a6655a81f019f6f032e20faf034c42f59037f731894f09e86a85544455613fe85a611ff0781f0501caba7cff14087ad8b592dfa6f8b4a950c6ab2b7f68a0b503323ffe786ea7fd67afc9bff76a2a895e75e2a6ea2a028499c6a2a4dc33d8dce71a0b088dbea0d0fcdce5ac5fee9854f146f30b021e01417d03198dfdc31d8e1fc50c8d4fdd25d920000),
(192,3262,0x1a9fb6c5e302765fb6c5e94209bfa3e8f1af53f93be58be87b731ebbcbaeafa5f0c175456eaa856edf1de7dd7bad9bb7de93680b57a815e0f7057abb2e4ac91df97681dd6844f71258e291d13e1141d244e2eb8a395d1c8f8a37c23726098a479675c8b23dd14902ee1af09f4c1f02cc58048fda69913d229028d314914166699925a2158521b224697412c4d106c5295e4bb740ddd12edd4bc58f2f961628e273e392408d3c3c8693490d0a430004336a73408909847b3fa6859c4e6a5fa902486cc1ee647c86864a743349e245c85a48f8a659cba648c4d2d02b48d6087ca18d9d9441f24b3503a0059f339711b03e55933bcd66eb435792679add69203c1dac9c1842bbd391baade14dd571642b28efbc6587fcf2f706843cdeb008d84d33acc25c27e30b043a56e20f12f13598a66b4cd3c5261cf3233446f62fa91a7d11b8cad04705982ce25c5da819d626355da78b38578208c840a54adb1e65cb23e0d1623302b5a7cae583844e33813825250d6d7b18a17618a9becbe48da40688d583db12476609230aa69e148ec6258c1c212c3a068a2270a38000),
(192,6780,0x67239e565a238ac88e445295e6299e650768a409cce289ba6190605c6c839ed3641bad605f1939c45298a4b511f85d49ab06625d7261ff7cb93a9f6fe9a38bef7df6b815e07794ecb71f7bcc81e33ef9058e0a1075be933b6f09db72bc2f6dd9f6bfe5daf6dd9f84ee3b5e5785f09da769db767e17b7edbb8ecfb5ee3b53a3c7da771db72bb7f09db785ec7fcf95da771e14c4d3fe5d9f6ddb161297fe7f6fdaf2bfcbb3ee3b7edfc2765db7f972bb6edfb6ed7fcb95da197dbe17b52c34ee3b1ed7fc82df8fb6f09da76bdbf71da76ddc76ddb76dda7840a23c2728cd1920d418e7c2f6ddb1a77176ddb72bb8ee3b8ed0b769db98869de876ddb978909dc76fcaedbfd395da76ddaf84edfb6eccb987ae694ff2ed4d1dbc216820462716edfb4edfb70e1b7c2f6dda17a409d9f8414af3fb8ee3b12ed90917b1ee3b8edbc2f2bc2767da785ee0b8b769db76ddb8539785e576c5d989d86a8e576a2699f842f089e13b30d5976bdb769caff41699ee3b8ed4ba0079f6a5de04ed840dbb8ee395db04f3e2cd02f16a7093b5340bc208806bfa1db179c34edfb5ed3c276dd9f71db7f976bd8f71fe5caed7b7ed7c2f6fdaf71da72bfca923d7fe5db765e13b7edfb8ecc0cc619976c5f28d05cd7f95d31d7caff3ec7c2f6de13b7e50c3e3b7ed5ae76edbb7f0bd981c65e13c2f2bb5ee045c6ad3d9f6de145e34af6ddaf67e13b7ee0c8dbee1af683332fede10bba30d602d76c374b17d1341b62ed04d8b2bb42ed728c36bb08df97b5edfb72c4696e93b7f09d997a1083b4e02eed3be5ecfa7eb393d515bc7d3f27a9e4f5bd2f5dd5f57d6f4bd4f27925c474dd697dfda753d4f5fd4f5bd3f53d5f59d5f27abe8fadeabaceafa8e4f5fd3759d3f59d5759d472793d4727a9eb3a7ea7aee4f57d674dd4f59d5753d6f55d4f59d5f53d5f53c92e23a9ea020f9dd6f55d2f27aceafabea3adeb7a8ea3aa2d7af5a489d4f51d6f59d4f57d40788eafa70f96eafabeb3a83a43165d417729d4077dbd7751d6f55d5f4bd6f27a80b862849a7aae4f24b3d3ac35b31d4f56754f27a9ea8c45d50940722b173c9d5f53d517b309d5f5dd4759d519812eb727a8e9f92268baa3399f53d7179e0864383ab2ce42d82755d7756188b4281c5d61719393d6751d6f4bd5f58014387291a7505e5c2727a9ebba7ebc398000),
(192,3908,0x805d697c311b2f55d5754692bab06d71727a6e4f55d696f93a8ebfa62e60bfe99d67acebba8350e2ebfa4eab93d6f53d6751d3f5dd50b0c74fd601c88e5baceb7a8e9c3c72f5bd317f309d3f5a5ffe4eb3a70359e4f4bd785f32b4162eb03acf4dd5f5a6f62b152bd20cef2ebfa5e4f5bd41dad842e9c4aa7abe9bad186e9e9cbc035e4f4c1c574ecf5c9d774fd4759d4f5bc9eaba4ebfa9eac16d75806031103b5d309e89c05f5d304c06a5d8a080c19e58be0b10e8fa8eafa8ebfa7ebba9e4ee0f3887c58666261905277fab8f59788ffee50cf14503d7e688a07acddf142f597aa288ce90c5ba29176c41ff3452920b5db38a67af2d914cbb30e3d38a65dc066f6314c423cfa909f7f14d6edcb7ede94522ee0885f06287af356680d9355b17e83426aacfe2e9e29ab3d777a5355606dd355b17c134f4a6ab62fe6684d564bbe61d1de9aa9218b7a05ed3a72310d747dfbf556babdabf5b92bec7eb5d40602ee08ea416bac24513d4759c93188935c92346b5f8bae0adc9857242f9ac22522671754733962c74fd419935fe4b0175c699c05e114b393a8eacbca1ac45d599c2460d6310248fc98aaeacec3a0cbcf781a489edd575bd475cf5e2484e7cc04091754f5a91d5f24eeb79e35ea2b5d91d4f5a68a091981750e5f84b1b2e4f4bd517da24b62a4640ca0000),
(192,3550,0x11d6752e4b13d6753d31716ebba9e9fac263da4bfc1af59d375e49cc640ba326e04d363a7eb49c0396dcf5bd3726a5f6ba524e2bae263d3d4f27a72e008b3e9cb6c9d375cd59d3d4969a75bd2f5a5eaea0d02eb467c37804116a8eabac1ad49734833e5d380f27504a9574c1fdec7632c9eacbcc09e58be806b9b7e9eb7a7ebbad03b7bc423d7438847ae1e388471ffd4884ad76f9a215c9138e2143949489d88841f2bb94cd9f707fb6a669c427e3a99a7499f6a99a7afa102f5f5cf4cdbd7cf34cd6c5e51884cd7e0e99c35ff3e6d7b4220ab5ffd47d35d48f4dd77d35c933ff7efa8f58a3ea1ce1d4d7892505d5e87d75d39a80546b34d6c1299b7565d12552a0baa3c0ca7a9eabaa2262c5ff210dd5f2e9b925fec866e7ab2f20f5b6d309ea8bbd3a575428a6be6694eb4450bc0c249ef3e9fade9faa2f9067628434a9eb4bc91ae323b6c5bd6f5810852d7a3b34f55d6f27a62d54729a318956aeb4a5b848ea55a1c8524275eb88f15d39aff04c9ebba7eb5c905d3d325fea95afd267ed635d513282622256ba80a33eb4bd804ea45b23acea866c49a89a9949c4f5bd5f24588ee15f0e02811d774ce607d6df6d62f18695bedac5ddb179f7da8000),
(115,2330,0x48b77efb4b17ed09cfbed1beadbad71e5948bccae1c3d1006a8a6a90e7c1f1037ae5e6e206e425d6e206e409fd15c40fa935c7264f35343548aae50fd0e22ba8fd0e100b82145c898791c3f577f8b09225ed3f57cbf8afd8bf184f72e2bee917fdedc57e01fbdf0e871e5f85c3a7af4d27dcf0e97245f82e1d2e9a4fd2f0e9ed534962f44c411bec53495e42d5da37d1710de03e8b8befe92e28e46324fd4b8a3e2915d1e4347e433c790e27b807d9e21178e8fdb3c42ef4d176b8857cba9a2242b6f46bd9f50dfa77bf33d7a53f33878e9bf37def15b1f9ff49c56a0bdeb8b0f73e2b505e9c6cb1bd5fe27c56e433fcbee387411b693e5dc3a3e3fd10bf1fc3a3c1a680d7dcfa25e51047d27ce20feb81c2eaf7be790ba44cfefbe286fce2dfb5b8a08000),
(138,2757,0xb446f69c859a290f5ac290f498a43d784c5dc65e19f6c5dcf8503a7c44df141f4f88a3e29ff95e22b54d8fcb788b55361ee5c45fb54d876b88bfb6f45e5524eb94f5855493f8bdabf511587fe5d4911d4ffe6b5ce15bfc6b8b83622baafe1dc5c5fb8fbeff8b8c06ea889bc72f6387dbe26dfc4f87e3921781c3f3f87fa27f497cc6216fd78e9b524016f42bd8757785bc3e73886636d750dfcefc231725bfc977d7f6a4fef3e2b4e934f977158385aa4e1e2b0e827d7e2b162f42c4f7ae2b18a43d5e290fc521cbfcb4722aa4c44e38deebfaff5c6cf6b88af7fe0a1fe2bc45dd339f2ae22bda9a958bff189d3a67aa9152428df997575af86fd2f89276fc40d727d971741faf77173ed3f5ff06e2e362f6269ee7c5c5ee99f98e2e36eafac03f19c399f164f90f0e6fda7f0515e9101e51c2e37caadadcb43e637f07c3f8b8ad7df3be7f83c50c7d1fbce2847097fe27c505f0d7fd6f8a08000),
(100,2095,0x240ee3670e8ff8afe88dc70e9fbea6249024f9f5ec2ef9f507e3fd0ff0e16a9f49ee61d47d3f8de290f6dbf84e290fe793f72e28f62fc86dfd5b8a2d9ccbdac7e840b38f2b31d980778927c42d76bf95fa2020bb33dd03fe59fa1fafc4208c0e67d822564a856faee15df04b7b831c12f0fb3ee7c4e07ddf69c4ddc4ffbdf1377f3cc783c4dec5e80d7f857136803443f112ff23fa1e7fa5386b75be879b17ff3138fe879ad79aebfaded2f70dbe9fe7d170afdafcfa3ecb8968f8ffe55e2590e0f77dd5ee3e595abd032bfcf1e819f3453fc67d0f5fd4ffc8fddafa1eb1c860baf1f79c19fdb7b47aa17c7f1ddc52c7f1fc8714a7b50fc9b8a531b7dbe29505f8cc1fd4b8a48000),
(84,1691,0x101e675440feb5f43ab887fea8fa1d6faf85d5834ebf3e738707024ba61e82fc3ed7525c63da38e16377b473b5c4f47b0fbcfcf9cf89afc4fe7cefe6dc4d714832c9d1482aff4c5c2c8c774f720f770fcff257d0db8e1fdfa5a65abf23eaeb777e7ce70bbd67ee5d59d187effbde2bdf26fd830fd91c57600d11124517fa5fe8727e429e1fa1cabc850badfb5fcf943cd7bf713bed7876910ee413fd63c4e747d0cb8f20a68a4578ff81f387631ff55fd0c75fa261727c1fcfaae116efe2bacf94f1637ed37fe13c58db67dfc58c19a97dcf8b10000),
(64,1532,0x58bf6b13afc58a7920fcd105e07d0b9fe3fc3aff82fd0b97e43debfceb2e0c1753dbfd8117079da7ceeff141fe86fea396fdf6762f66c6fb6e27c1368fdc9b478fdc9bdd121f91fa14084cff307d09f7e23deeefbbdae2a3fa1fcf57fb0f8a7645f3d89d57a7c53e00bfaf4df0e75daff467d09ce217b5f4277def0d0fc9fd09d5f810975fd67cd7c30bdc3f601bcdc4bc7d3fc3e25d8fea317f4e712f80cbc41d7c023ec3e84792d14ff33ff6353eefe846bfb8a3f37fd8a57081fe53fec530000),
(54,1239,0x3d2e2678f405ac7e1fd878d1f21da66ee1c5f97fa154675fd41f42a3e1c5f75f42a5710e5d75df99754400d3fc6a7e97003fb6bfb14dfc5389fc04dd10bf9ffa16ffacff90cbbbf42dd7f424175dec7fb13adfeff39fd89e70effd43fd89eea713bc521aaef0ff41cb176b1ba5fb0ec87c87fc9c9fe5dfa1967ccaf61fd29fd8bafe29c5ce033b5c3ebe53f4393e1fdfd4df4395fdc85fea4fec5b8000),
(51,1233,0xeb6fcbb386b2f6efe08257367f041403713d548d785c4607da8d14ff8efe876ae28abaff4bf6051c2c2e4ff03fec5d7f44f1769ea81f4a221c50fde70f0ff3fff63a2ff43adfe04ceb7f62e7fd45fe4fd807e1f0e47fd8b9fda9fe4cea99d7e838737dffc1055ee505d775bfb115fea5ff27dd9c3332b7711158babf9236033fa7ff916ff847d0df3de2f5bfe41fec52d7144fbffec52fe3f8a20000),
(45,1094,0x10077bfc99ffe99fa1a4900cf7abd77b9ff6249f14dff3bff624fb1c5271489ac4d1fb121a3ff94b21ccbfb9451eee21bfe2ff449622bbf9c7d1275e8345d6fb8ff62ce4b7cbf7ffd485ff2e7f93d201ee888f8afa25ffadffc991d5fa25eb5ffd7fec577fa8ffc9ef8a473148dcffab86aa44f544d7fa9be891ae44835b7f09fd8b970adfe5bfec5d0000),
(50,1201,0xebf15d809de882ff46fd11b5af5f4bf6060f6ad753fc9db87c8ff457f93ae00dd113fea7fa192b5fdd4f0c3adc6fc5fe4e7fdbbfd89bfdfffe4e610b8e206f88171fff083cffdc35c76a4d5ffc20e99fe31ffa2a0e4cdfcafff4543b5e885afd8b1fbefea316ee295f99fec657f53714580377af27fac3e860fd4bff4544541fa081765d3fec53b7f11f37f47fe5077e1a7fe47ff2830000),
(40,995,0x31fd4a8c52211830fa5fc92497f9cffe8a9f6a99f7ffa2a7fe27f440cf9a5ed3f3dfd8d4ed7174fd93fd487f85e2e700ffd55ffa2ada29a9aa47d769ff1fff62afee78a1aea767fc9917ff687403ff51ffe89ef9a678481979c240dee1fd8bdfd8bfe4ff7fd8bdfdf7c556033fd4dffa285e699f5480176bfea2fec5a0000),
(56,1327,0x3d3e25abaaaff2776effe513c790bd6b4f217eafd89b4cee7f240ff54fd0e4f87e7c93e872ae24cb95edffb1a8e11ffcf1fd8d5ebff941601bd8c9eb43d2d8cbfd27f43557e89a5d9fde7f634bfccffe5067fd8d2fbeff283629068bf87c7ff9478b959ba2e27b90cddebe6fccfd0ec35cfd83fd9077b92fe8bfb20f5f029aecffc67fb1b9fb078b4401fea6ffd13ee3a69afafdfb8fec6fbe1b7fa0fec7076b8a2fed9fec6f8000),
(60,1342,0x1e97145fa929bbefbf84ef47e0b228e48a48a04e57c229238e4792a4507c875cc5088bfdb1c91906941427da5a7f6bcc88a379074b3d6488c088e23ede329658cb1d08d2424718a6f0c00f2414e2650529948d735def07488589114485aeac3b4aa579e61efe4485aaed576f84a51c8980a33003f2705f2eccdb25d39aaf28d2308789c4ab1168b8a589eaf1d23c45a0b1cba5945d5a52e9313840b997111e5c83371d237fea16030000),
(192,3579,0x3d11ffdee649669e59a9a269679e79a69ac5131d1e3a26b12c299e14cb34d3d05c6b96984f4c25b06098f345898e85399c8a2933873199d72cb4525a493bc7b4d45121d063c5994f31019a500bb62eb92c19798e7a831e5340bb143cbe0f508a67080d5b3b309e5b1287698ec5017ccbab05fc42c081503509b258d4765287e33426aa06a39512d88e70ae24a04aa2c4a2c569e5a267f114eb9cb496ccb620020ca9a4c53389419d1641506a5c42c8a30a5edb04d4a2685161a83c908533553cb24d44f39aa85794282828231980ab8a4aa52e1a17bc0ea0d5e24b0fd6ce64f3b13c0b154b22a2c22c8ba349ac09cc5998c0549d4a5035312698ec322d7295f52fa6680aec5e518d0e698515fff94ff34b124d6261973fa540b952856a63cf1349e8d2269a240249f4014cd87f862b482dfecb626334ac067116142c89ca5e744640165517ae351810ae88c699e4a6896880ab4531897018295e382dcfa20a3c42984db4c73d998b688d5f549894ab4c0bdd06692f648319cfe2a2169a35ac66adcf07206178edbedcb2ce5fd0d0aa59cd49586ad8e846d2de4b90bba09416f50bc41a0a45a4a2795e755910f25e294c29359f030d4e22ca634531d3018c8980000),
(192,3125,0xca99272c8172117c96896a830cd7361742ce7cf21392504fb79d359883e8a20dc4589893540c0609928a480f2038d24f40dd8bb64a419e0084554c0b03c03fc10034054902911ce1383d67ca843b40d9234566c47496148dec79262b6902f62885c6578c1245f4a65a37d1e34f590295bc6dbf7859d930c0996a2a918ff0268f4a87682b8ad0fc03ce6524b3d53325530f60ac05c1f507911f5b827b25fa5aa5e95c958c3dcda92f22d6e5b02d38510bb4f653d2a5807b10f845faa070b62f56a8df78c818f33d3283087511666352a86a5009628805bb17c072913ee055b8a539f7444171c029eaa623bd461e9fb2042dd8bc72211a26acac8c70b803082ac0789108d4fcf34a6471e193449501e39c5fafe680c6dc6a199af4a1b21a14c368ee43439337661a1caafd3868a77fe1434a941fdd9869723c07e8f921afc50d20147cad50d241a355a299faf0d2a02291537d9c3439be7efb86873d9fc843407cb75e90a4c44da86673f1f7d866361b26009c43326fde4333a3d75219b29ac164a68dbeac5f6020000),
(52,1048,0x56df41f41a86c9c977edf162f6e69c7b7c497509d7dbdca16247b7bb1639b6f7b17c462009b787558de36edbd9f6f4b6f677cd5eeeedecdca01be5497db6277b6f5b178b72fbb6de849c78bee7cd0e11904923fb5e5f6d3f4fcc87c6478e5ed8552c291f2fb290df47114626724f768df4babd81705b27bdf7a7ec0d8cd93fea8df6050000),
(19,368,0x64e124716af279fb2f28dcfcef321a88a37e50f89a37f8c713747e3058c4412f441ee3985144dde52bffa8ebf1518000),
(18,361,0xf86034c6e15e4ea8922f5be51492d3fbf7f280a92bf404a8abfffe7063ca0d84fd5ee74fcc78e7dbff526ff3de0000),
(114,2455,0x3dcc0d94804b43fcf29f7bfc4b2a531dff12d6744d49394fe25aafe35bfbefe25b7fc71def9fc4b75fc676a77fc8bb69cb15757f12d2a5ff3a073ff12cda98427f79fe2597fc997e17f12cc58a3d6ff2c0855144dfd13fc4b5ef9fa742c5e2152bf4e834a357e9d018b256c8badfa74ac5f55a9ecbf4e958bf93146f13de393e41fa74cfe39e49ebbf9aa6c5dfb94cd9fc7033fcbe68725c711bc70c6df4bcd0c82a2a87127e0432df59ea1c70d0e35710d316272427da86704e8967ed433a8006ed433aa4ccfdbc33f6bf63eac5fa828b2fae8677302f0219ff45fb1f06bf3cd0cfefdfb1f150cbfe73fd8f9d25fb9ce2c54f5bfa732c5fe1e9ec3f63d7125eb38e3938ff155f5f96f86e6bef6afc57511495fcfbf68891de2dee311c78ff96f17318bbe9ef74341abf175c68affd48dff2c68000),
(18,357,0xfb7034c6e1c7f8a77b5e506d5e5003c9f89f7469447932b1ec06781da4edf946a3361ec9398f143fea3eff3508000),
(100,2239,0x3d781a63075fe61f7f19f57ca4cfe555eb7f9884f9556d3cf2d15f2f37c1ff988b1f2ec77fe52cf7cff17e7c7ff98971fe2fbd65f94d272b6beedf2953ff17dfed3ff31278bfc5f6fe52cf97ff8bedfcb9ff24ff17dbf99c7bbfe2fb3e6655fd9ff9ae2a172a462e4cc1b7affe61a7189e9ff986c1eb50c00f5537b97f9871c82fdf7fcc39fa8fd78350c2e643a2187b5f5e1324f7dfaf0bfd13fe61c528a9fc7fd780496d7f524b68dc6faa4d386efe9c2e08d44aa11385c6f52c2524f0d21ecfe6dfa1f3ecff3705e463faf7e6e27f5dd7caff3716afaeebf98fe6e2fe2ff5de7dffe6e2fdebf5dd12665fab1f5944c8f81f5947acfb8bb22d3fb9e6470ff6769fd6657efe7ca488a5863fea704451964bbffaa6bfea710000),
(192,4182,0x1d5037fb4c547d6fabcc0f4dfd2b01dffbe050e0101b8c1bc3d94d3629a2926fbcae784d24b3c25966909ab3c744259a134c55ff8b908e49a4849096384248e690b169249642ce52962f83b47e531f2c7113522909cd299b1930d5fe64ad2c5f859b13e27bc97ce4e5e7a7426212b80d6672cb3a39238ca87139c4f6c465a48257460875f0fe46410693ee43e75658fe3fd4981668a28b344f4cf6a739e2c52fcc199599ea96c1d476179e4b13d9a6c51628a2aa68a299cea8b33bf50ae766d51351605b8f3dfdb6a945267b8ac55666a27aa1669a0d09f7a0c554170162689aa3d231a6a2ec10a640de20a6a9e9324a810d354f43f7e5dad4d667303697783e27d939e7981654a0bc7a29460c74a98fb0d420a27e8fdd31cf296524cd8b4cd09cc70a865d9d88a82cf479c33479c238a42e0fa7f2801d9a2c09c07656c4ea66b340882b0583ac54d59123153b55451604da6c9540c41247ec2bca8c29e89829131545268ac01faa9a9713cc0a02930580c9064530641830b8c5343f3b58b996cf599063502d1e85b032540769ff549cb16cc4b138b52f7d4b50b49ea95519e8821636a8294b22ee2dcfe05d89614b5a90be3b60a66ffd6a22b138b8990a5fa614474b559e74d23e02b0df054d87c15337c309b39a49c9e977c2ca48e12c07b0b4239641f0a9f04e71f454cdf087c11f09fff35c4b9231ff87a86f81688b17e3fa4f83688a76ddf11444368000),
(152,2752,0x37b0e77c2645e67c58f1dea48789a6aa018b49a0b6a9c5c21129333b5dc86ab4e55ff4a879699612f99a391a647638799fc7b4810f226aa3a4fa93bd50f2be475d374b74a6ca5a11bb167ca571a8fd5238d27615effce1126ca619795380664cb33d160aba1ef42541bf75d44d1669757144f64edadfeca7756945539bf9cc775649cc5451c93e1cd3cf415293d34babdcfb8a26aaa537f8c42d1f7f8a9cc8da82ddb4a88715424514b309cc704d8b133aa28f826b82cd32d99cb5c962c9545188ac951065f0fec9c26756ed542b13c0a802b7fac4b3d6f17b5a58515c0a1fc3e059b4e5529d912cc5e950fe92adb3c27863803d9ecb164e1a55c678e03b69279e4bd4a76842881a0d6522957fdee4f550e285719252166268cb0a32a2e3a5ef6552df7af6ea85f554570536adee454573edb35e5456541f3decef1a656f7e198671155144f7502cfc49d4cc16f8f7ba788935388ffc90108000),
(192,3090,0x1be9cf8153a71158296f29a653e3cf0e5c3f3bc14bfc5a814cfc4b5048fcdf8536d14ce61189a679b0e7aa59ebce62e9d28a2a3285348fd2311bb4654a87bc55597e7190bf8de606f3999ecd41f95053a41fcec5294e9442934e3cdf8ac94e93de6efcdeb6f85f64e67e6e25255338a6aa73d495f9a9ea9bb299b2f94a53799cd02892874e9a8048a774f1c4941793cba4e125a52e0fa63cfba9826ea8137143a5914c6ac2b2224738b329a9773d0d534d8a80a4460df1a5d5a89f0a86b3496041180b95e8e7c8a54b341bfdd5934e48674322a1a80a7c307684b59a4a330efe8e5a1714285c5316dfa1282dc5140b3af802ce2d1d2f4528b3a9b77a29808e4a64edfa3b24b83e95f9f7c492b7e14f7f5d8338f7e1b140cbd199431bf0ed2c91ccf7dfc9223f3901d11246f7e9a83f3eea873efc0f37a9a57b7e3df779a13949a6fbb4feafa96d6eebd4f9184adf2d4fd4f53e2f4c7a9f0e0dfe5c22c2c22ade58ffc7d41bd96691a55296a71766bd351482475749e7ff1a0b5001931fc2e09da80a88000),
(192,3132,0x9855518a52a9406bc49288cd5ee458bf67692355cd36feb3e2c058510ab6eaa4e7bfcd8fc4ac275ea7feafa2b96efbfe8d1e9ab47a9c54e7a9c482ebfabe8ec1e49bf0e3d40b30aa72e26ab135fd35cf89a9d0124d16ac8e5dc750e99c0168f54b37b9099580a08f46f7867cce1040d003f98fac5b5671ea98543d72067a81a20dc131597f98bc7d65efc7d6528fad7e1f95c3e94c73f9bd4a5e97aa64f5b116b57aa647d8718aac38be121caa9ec589b09357adbdab02be5cc4f489b1d74ed63410b4d70550bdb92a35c1c5854651295aef233407acaf2b545a9a835ae0bc2df9525d22586299ec0b54b5b08eb9a166a8ffb4e5868c46bf22338a46b50f32d6be9f78cda62828a263bd64fa5c3c5deb17ef3912b0daacb7eaa8f70b21994cdf902d3f5ab8fc872ec8fcae2d6ce48494fc95de8cdfcc8b85f8bc4fbfe68b49f799b10fb8fd549b9f6fff3d5ea90e72480d7d671a438a8463f877eaa437af29dfa968dfcd162629fb378c56f1eadfe95dfe26f368b360b35ea562f9faaf4a8b73aad50598b7f55b8000),
(128,2913,0x3792baa195216d52ea4733cf8f01bd60b8561ff15b9c741efa25631e02aa72a837de15253a1de2461edea1692a16c172cea51cbdefd93b135ea4538e2577dfdfbec5ef7eaefb2884e6f5252e3bfd053527377f9bdf0762dd24da3e0c67eb1c553dede13eededea5754b58a9591f1bccebfe77268e4af83214b7f5523e3d071253a38fe349f4bd540be0eaf8050f5504f9f9ddff94bf54677a9cbe83a9f91f43547a6f17cc00ffe9e872de0b25729e2ce89ac512d87faa9effa96abf4a89dc5b7fefed3a8e7cac4f3589abf45b9f8f44a66b394b3d2998cf94d2e5234b1db5fae0bd0a4b78b34c5b342e024e5c9fdde29032567766f0a197306639d9dc3f1d41c1913411dd32d1602992c4437898658c85680503f4ebcb66a4240be79a964a45a3c7245fd7a6aad91f9ae5a8964af4bdba67ad2946afa790a6fb7ee0e124647fa0ca679fa16fec49bae2d76b8ba3814b2961c0a174b1f1cb98acb0f0cb4ab2ada4e714ad26e064cb9dff9fb930000),
(71,1451,0x26388f152c3fbc2dd4a91085ea56e029beffb838e423fd3b2a54cf48b4b48baeffa035479d72697017f4b22b0fd29a7a35cb3362c4b5e91c89e83d2391441ffca4294ee314aefee06b2d89a07a41c2132effb3eeffe435539f7073c8f2cc5ae4a63a4a2695940ca7fcabd25c9fc67a5e91bd045335661517f4cfd1b54cf530b860f37a7ec3e737a7e4f4c21e979dde9f592dba68f4fa645c9f07c5268e04ea7d5c09cf4c4e6410a6fc5bb81357ecfac39fff402f4ad0000),
(36,815,0x3d7934cc0555815f7fe5fe03dbd5815fe5da2a80d1f02c9544753e05692de2767e05592e4fea755e45ba9d57855647d9d579251a5fe03a9fc1ee0eff01ce8feeaac35fff41df80cf9c993f454bf552d1f6d724a48a53783cf52df04c566c96b292a69ffd2cad0000),
(52,1058,0x111477e1d33e6796b5bbe1023876c4df939f8752abfe81dfc4d7da269c40377e3f489e82ce8fd92e89a8f17e3f8c7d09b25813a7f42658b45f468fa125ff492e393fb1fd04bbff67794c560eea5a3a79bf67828c35fb3c4ac162331367d07d25cca78be83dbfeccfca556df01654eae02d28b0ae02b11c8f80ae3fd47d6084dffa07fecc18000),
(35,819,0x3b44d354478a96b47c2afc7fb346bed1fd3f9e7a98bfe82bfd3ece7269cd0ceaffcd2ca62dbf4c557f12173ff14deaff9a6dff14d9e9113d26e7a4ab87f8a64ff9c64ff9c919bb22e4fe6f149a2ac356347c0615e9263e820e9d57b9e596b3585cd7fe857f4100000),
(13,304,0x7c86d5a60287c52b9ffaba75f0d178bfabaaa709757f575baff0ee9c5139be1dbc8b93f73c520000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part65 : PathN TraceStep 3271389 s708.trace s719.trace :=
  path_of_check group65 _ _ _ (by decide +kernel)

def prefix66 : List ℕ := [10000001,17381070,17381079,10000003,10000005,17381088,10000006,17381097,17381106]
def scalar66 := prefix66.foldl takeValue s719
def fixed66 : FixedBlock := ⟨1,1,7,8193789,19999999⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part66 : PathN TraceStep 8193798 s719.trace s720.trace := by
  have initialPath := replay_sound s719 prefix66 scalar66 (by decide +kernel)
  have fixed := fixed66.sound scalar66 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed66.finish scalar66).matches s720 = true)] at fixed
  exact path_append initialPath fixed

def group67 := groupData s720 1 [
(1,31,0x349918000000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part67 : PathN TraceStep 2 s720.trace s721.trace :=
  path_of_check group67 _ _ _ (by decide +kernel)

def prefix68 : List ℕ := [20000002,20000004,20000006,20000008,20000010,20000012,20000014]
def scalar68 := prefix68.foldl takeValue s721
def fixed68 : FixedBlock := ⟨2,2,7,4999992,29999998⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part68 : PathN TraceStep 4999999 s721.trace s722.trace := by
  have initialPath := replay_sound s721 prefix68 scalar68 (by decide +kernel)
  have fixed := fixed68.sound scalar68 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed68.finish scalar68).matches s722 = true)] at fixed
  exact path_append initialPath fixed

def group69 := groupData s722 2 [
(1,96,0x74184c30601820cf3fe5fd918000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part69 : PathN TraceStep 4 s722.trace s724.trace :=
  path_of_check group69 _ _ _ (by decide +kernel)

def group70 := groupData s724 1 [
(3,305,0xf9ac4f53fb7bc637d3789f780c0361990fc7f63ac681567a2660c8ff17d8eb021a11fe2fb1d60000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part70 : PathN TraceStep 6666663 s724.trace s725.trace :=
  path_of_check group70 _ _ _ (by decide +kernel)

def group71 := groupData s725 2 [
(1,71,0x3ca0830d091a01b0cc0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part71 : PathN TraceStep 5 s725.trace s727.trace :=
  path_of_check group71 _ _ _ (by decide +kernel)

def prefix72 : List ℕ := [35000008,30000015,30000021,30000027,30000033,30000039,30000045]
def scalar72 := prefix72.foldl takeValue s727
def fixed72 : FixedBlock := ⟨3,3,7,1666659,39999999⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part72 : PathN TraceStep 1666666 s727.trace s728.trace := by
  have initialPath := replay_sound s727 prefix72 scalar72 (by decide +kernel)
  have fixed := fixed72.sound scalar72 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed72.finish scalar72).matches s728 = true)] at fixed
  exact path_append initialPath fixed

def group73 := groupData s728 1 [
(7,337,0xfa6d77f4fa5fe6c3606008810d02a11f94fe7430308795f359b0343a20da868a47e4ff9d17cb4f93fe740000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part73 : PathN TraceStep 1944443 s728.trace s729.trace :=
  path_of_check group73 _ _ _ (by decide +kernel)

def group74 := groupData s729 2 [
(7,491,0x3ea953e0fbff7610d0218440868a47e37debd843f1797cc40a9a3b793f0f97cc068647ffbf3742e4d6f19ef5e97c0f394953cdfc9ef40f99fa7c90408018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part74 : PathN TraceStep 3055559 s729.trace s731.trace :=
  path_of_check group74 _ _ _ (by decide +kernel)

def group75 := groupData s731 6 [
(44,1927,0x3eb564f19fc39c5ffef77ffa0ce3f61fd7de853606f9ff7186643e1fce70485247f08b52744d56a10560eab36093518218a61443e71a1a34da8684ff7bf39d19a1d5fa52ff888fe0fce730cc87c22cfa90b8bf33f5db6791f473b0d86d68f2fee7b87a7923b6103e6f3c1c61211f81faedb6346aa1b0daf9bf744c13222042487b9fc9f54068456947e87cdf573f96fcbe60210f03a9363099f9fcc45399db97cfea58c3aedfddb23433324f31e4da030199860050f45e0b01c7347083e1027fbbfdf120610ffad96660055980944664e89a01d751775da9696e5f00b5e792cff27bfc567e8f9968775f23b54f8df731818000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part75 : PathN TraceStep 3000012 s731.trace s737.trace :=
  path_of_check group75 _ _ _ (by decide +kernel)

def group76 := groupData s737 3 [
(32,1760,0x7915fe4fd1f8c1b6fe3df678460575fea8da43f5fe6822b099e7bc164030c8794fa1406bdad8c93bafa146cbbc8e36b5f577f56c63110d884df23f42854690fd5f9a0c542679ff058c08c461df13fdf622897d3faae921e93d5648feffc3ffc810d9e53e16d140453751f2bea5fabcb79df242001a0093850c00c0603330c050f73f10d58d21f0be2183b74d3551553493fde7c43a8c191fc1f8868c6315093e07c4380040ba80812d14e927f7ff10c36f9b8b74d76ca9b68966734bd942f6601df2eaab9378d0d8c4524f7ff10c368c1a033ecca6d5623c8ffebe218000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part76 : PathN TraceStep 2850018 s737.trace s740.trace :=
  path_of_check group76 _ _ _ (by decide +kernel)

def group77 := groupData s740 3 [
(192,4354,0x1fde16bfc57fe791100643e4ff2309998305fcebf83013fe4fec19b877712ee1e362e2dcc6c3c4bb8b7316ee261e35cc5c5c62afee78d00eb22b33050b2f8c8776768a3c8a766d544cf8ffc8e73556d5be8318e8c87c8fe46dfd1e3b251a4674ed43a69b35127c660ca3a07ca064eb3171baa0ea064d41b4a0e6829aacd35a39608eaeb25659aad569100f0aeaccba6318d87d54cee98c8aacdf35351b6926a1157c8622e177ba313917317aa8d692afedf8d08629e220be299b4dc29eb0566e72716e7540159bd73856a933e3526b74d2f9a087aba4566a1a6d8409a64a76acd55a3861dd92e4a2d5566ae610021dd1384311dc74a6178aabf4a05e2b384d30b5acea4d27171b17aa9b526992b2ab566934c3af5f1875f21ab4a461a450013040ab3800081ad3799ef66e5dc4eaad54828a85daa789f16b23d24869c953dd50029ce7187b813fccf6fd5814589734e06d61edaea87d55cf83ec74aaf89f56c43bdfdaa3baef7b24fc1ea76812984f3927d1fba19fc3dfe336c7e3fa7f7437fafdb99ed7bc93e81d706f3aaba7e7afe0ff1cb452472451937c0fba104d2cd2c2684a4ff9c76c1cbb3b97cd3ba190c5c5f1a04d8eeaedcc2cf2cf62e6e838e8db46c956455d95d7b67f07ecce6c613047e54495826051cf065d1a963babb730279e6a28e7e7541843f0fbc0643f5e583a269e7abfb4e187837c1c7470a37e961b508fe932d2b023fa82087b68208a8c32afc1465d7fb32e0010fc6fae53f4e58a70000),
(16,575,0x26785229d4b4601b4b47f6378af37ea79f95a6bfb3e7584f35e5f087b0f7588acabbcf0eacf7de0bd420010e1fc3f2861a9862b5764032ff4b27ffdfaa8019f4cbe1aaaf879301860000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part77 : PathN TraceStep 3080552 s740.trace s743.trace :=
  path_of_check group77 _ _ _ (by decide +kernel)

def group78 := groupData s743 6 [
(192,4133,0xfad2c8fd7eaefddf8ff87aa421ea3d1861bdef6927a5f461a6d423f4fe8c065dac3b01938b5713503ab89623429a2899c3ee472cc8b94476078f8d451e721a35aae56b49fe87d186a236afe273d195c64200c67acac47f191559a35b002f4c1ad0a342466bcfd07a3012ed63d011962036acd986f6b47f2f49e8c29deeac16e64516a943a47a1adba41462ce00c01596902edf2c8eacd23f59efeef01609fdc7918c78ffc7ac4f57e49c04e031bf0fd4357c1f8ae67e0f75106352af99f04e1f3fe380618a6c369b4d188fb36b144e14d01d9b42069ce6a2aff69c03510d18f33acb89f8bfae6ddf45e31ad1b499f1f999ce38e1c76bcf0367b2d8ecb67a5a9a44ff87cc83d9ecf63b22b2d3aec48fa6db3d9e9ec5f66d69dcc4b97093e33b674e2d9d2edc85d2c1828bf034f06065fc9598b731ab4db09239316a248dda907b1d87be4f85cca0af12baf0f0b0ebb9756a60d8cbb9b121084d5a6ca625cb8276227928c5c6b8cd308c34345da2d42ec7009a0458ee6362b045379b7c9e65861a542fa29c6b98b5a2466768b35a284d3c23ef45282bc23cd1d981adcb616ae5bb331b16e5d545a584e31a6462e35ce4b0f08d56890ad1481b2c24373cdcef72290cd9df567aab6e512494dca0f6783b8dcb634cd8c9acc39a1744a43363b0ecbe16c6dd808360116cf081be9cb6583c1a76c631da67ed5cc078d5c9465785af068c01b8da20000),
(121,3029,0xa667c635b4301e318ebe171b925f098f2c25afb3636f7d9a02c5f1743d0af8da19f5057755eb37813303e1daa0ad7c8d421af8bc6eb97c2e36fabe13326c54d7c1a70b7451a27fec511449f87df4100f9bfb7110dbe0f92999fc7da35a6d40219feebfb3b6dff9e2630b3fd2efd57e4fae998611a68c87f5f8a60c05630e321f52db4c60107f4f559f2a092108c93e8db46491c20edd8331b1de1ca9c1e5a1595d10c40b0671201bf94fe95b81b111093e85b438c2dd5b8100b6edd81dcc864b2a20f3160cc5c9798869d682b55a2e48465cb9205dbe42322e566d1d66f8270c421f4adb0efa9e335287034aacd263cd3d40d45ea1a11e99c256a08eb1f469f019745b2bbfb3ec99d63d68ee70d897610d7a2cec4b782af39e2803043e8b4e211974e3098ba2cd169328b5f349df83ed46cfe1f78199a127b0f861be8bdc21a19d75e98792e74c015d5fdca7a6ff01860c1b013fd67c303e87aa534506150c30d818c3630a352afcefc30bea3bb362a133d89d5b4d1584cf61f0c0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part78 : PathN TraceStep 1622439 s743.trace s749.trace :=
  path_of_check group78 _ _ _ (by decide +kernel)

def group79 := groupData s749 2 [
(5,976,0x7f791a7c7fd9e1558c369c00629ab27306d3506186c04df8fe7f1a7330099f83c9210f07bbc30c0c61b19441fe04d14185432994abf6fe7f19a6866649f23cfe3487f7fbfcb6ffdf8ee697d17bae5a7efbe4dd1f1bc7734d302efcef4f38635031a63a661f9ec61957ff9df52d3343324f49f1a400c127fd7d168000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part79 : PathN TraceStep 2512684 s749.trace s751.trace :=
  path_of_check group79 _ _ _ (by decide +kernel)

def group80 := groupData s751 10 [
(182,5718,0x1e846df7be8b7218d00da681a10da1f779cd36b5ae24f77f6dea43d07f40d07726eeb8f521ff5e6910d8c623184ff6df6dec6191f7d5914f327c0ad693fdbfdb7a36af43cf2a2830a86186c01499be58d4abf89f5a36b15cd756921871a4fcc6131bfdbde6e5a1a10921ff5e8321a63ff7ef62067ff3ddf83ee7f10e609bdaf9ddbdcf6df1fb5b81aaf4a48699c1fbbfe108fef7bb65c655c180eef8148feefbb62050c0cc03e526a139586c432b488c2eee8c17a10fd205a3ec3dca064d44d442c4f2cf6278e685b84d1ce532c0bde84d3cf2d8850561610aa796139719c292448053996624f62533db614d30858961495be94f3d3251216b1b4c25b058cda2696c4e5d8a4f2961a4f399ef2cd3c259ea817090b19659e7ad5788bb742eec7c4f7080efa529d83fa5a629ccc7aed2daa3dfd33a4b8807f53e5fb84686210fb1ee51a1087d9f729033bd942f660302f5251d5072a44d24a64ee220d52dc88dac1585e9b4292f089b82e92eb9068525bc41a0896af8c0aa9290e6aa0437067b6d2e9db74f4aa5c64bc2345bac5e24252dc0197cc00c980039905405f64846a4f0a17beeba4bc22e167011b7e47b8473030d9b2340416c8ced3ff5ee52e1a36a23af11950f1fec4e275cf17e4ed2798fb110f1ff8b720dbfcfef5869a32050e47f0f839e1800377fef939390105c0861028613bf0ff5d6e0fe5e839d321f0ffc2a3115f3435a609d9e7ab98c6aa2a157ebbfc2f20021f0825c8358a860846f13256b18e3370560483eb3d4ff85020f745149139f146d28248e7c706952b06b9ee7c2060e6d8df1bdc11fcf88b2d0aea968f9bf7a1b22484ffd5ff481636be0d333ae27c4d846d8194db148d83a2912016f26ce93b598d205ad306c91168fa2346a32ea49ffa42c24a3a32dcc4f700b00c20c049a7a6972a0cbb2e6c2b103ce92d1f43ef43dc6250002ec723e20b57d57f6efb107c0fc9a018060eebfc488c87bdfd6f4247fbcf6bf84c303018000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part80 : PathN TraceStep 2759678 s751.trace s761.trace :=
  path_of_check group80 _ _ _ (by decide +kernel)

def group81 := groupData s761 6 [
(92,3682,0x1e894df83ec75980cc878df48e446c2256c6f398adae0d6cd1b5f0771f39b0272c655f817e36b5af6937ca7f26f20021e30cdf40db08dad7c6d83db1ccd6c2b47e32b0b02afe9df6bdad6c7595f2864b3d89c93c4fa47064299f1d3613d30bf4a6b054223e7e426ff4f46e7b1ac72a15930e6b35ac23b3e6315cc6354abfa57d8ac426f77fc9b000c56657f8333d046322562358a8c6349cb45ab358c734412199acc641962797003c8e89e79b08cccf44d7467288a2e478e160fee3f77b6d80fb3fdf9418037bbfe743ff9fd6c3878ff7af46b09917d5f7df680606445160eefe1cc0fd333e7fde9110310de57d5406474fb6f15f4c2194df57ec75997e6fe57680818ba166fb20c84d1cd1c229e29239a88a48a5849084259229e12be108cb1d4954b2fec051f4ce795f3c2114238a496c4714534239a39a58a68e1345083cff9222cbfbde8dcd36310d0d8d01a5e86653fef68552d21729a28a3b01eb823845084ef96788ce4cb08519ee585c8691f078bf48e40f73498065c0ef45ed6a5644c6b6989712143f97a37231ed756364192c20cbdc11491513472453c548e7d22558e107cb09e290b2feefa3738d1ad644c546aa2dcbb63735f45d969b2e9a2375ac64e4aeb929ff384a868418000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part81 : PathN TraceStep 3333332 s761.trace s767.trace :=
  path_of_check group81 _ _ _ (by decide +kernel)

def group82 := groupData s767 12 [
(192,4916,0x7d794df9ff953c80087a4f5e103dcd267a2f5e1c68a8ad45644c6b4a1e6cc4fee18f6b899e87d780c7cb09e2925842124258a48a89a39229e2847347312ac708165ff7f5c1c151aa873a685fb2943cd05eb1b9afa2f6b69a22358c0f9646946cf48683d6b8792ef2363019cdb50c9cac28fcc1a82367888e01e9446af31cd41a9ccb09003a94d5f6c257c211963a98fa4b2ff6fae018f134c53caf9e1011d132cac471453524f12c4186268b095303d91a64ec4a139a20bcb1a420f2768a59a3ac9cc51d80ff11c0cc4cef945bc5f4385163d58dfe77c45c4fd9ef221dffe19ddec7ef350dbf5fe9aa35c3330c0ae14f4ca54325061455a66561702b5a54abfdbefd970c1cc8fcafc065c316ad6ab94866b491ab0c1dedf2943fbfbf601239f1c1a0499b9f06b9e58503a736c6f8dee2f3a1141ee88aeac51b4a085a3f74cba698dae291b07452218d9bdb3a4ed79d4865260d90c986366dd2f89b08db0be6918421a1e909e108727a0b39b07978f215a43ceda22a5690bea7daf7ec8ca377aefb8fb9f33ee4f705c31de7cfbaa28680b17a8e64a52f743f9fdac64f43ddb43022871a04b67315812c286b4f42f7eff49c6bc0b0beaf778957b2f1384c6189b509bec7cb0463c717113cae229f5a50f57e580658b35513cd66d4f54f4535515514d89edd33592afbef2c1529fc221150cda188241a56788ab581dd94082480ce5dd1928386ab9f4b2864179434ae25a29a699a8ae79e934c56cafa69b33d54cf6ab4ab21c51534da4a6924870a84dc42ce650febad44a849465db5774b0a8efbaebc62abb499ecfcb0a8d8c77f4ba404678ca79eba2634ed345a9e9aa7b37d424abf3e63c9d340000),
(192,5258,0x76796d599a7a2ab362ccd4db9ec534014dc21b084f1011b55fd257380b2fbbf2c2f089eead561031a74e64b14a0423287f28a9dde153c8e2635ba2464d53a4c8ea936a52bcd538550f5484e98124b110c6ad5a159c6897a45264d7921719154e2e76b554f28b281a0b62b02dd06970c130bdce59eab53d008ca82f8c46dc95558d6bcc7c575a3f7578dd13c99ff3e5861cffafc8c2f7a9f25155fcffab13da7f1887defd5657febd14a11a686efdff453ba01c0ad91de65c0dfccea80d702e754b8216f5358f1370d255ff0eb5cc6789d9e6547f7eb41ea6d9e2708f2f6bc6c01bba064df1fd75c62318a49e47ae0dd4b778825d255fefeb7ba06e20ede4bae02896977f105c49ea7ad0ba219f9a1fd97661fb3f36a93b9abe50f11d70668824f141e515dae0560a8e69e43ae4452b50c7c9ad6139ad62f7b5aa55feeeb5c1378e4071c7f6eb6ae6cd62a04c652b4766b18e670fb1793fba1f47ce81ebbba982c3dc7b5012e7d1f12c4f23f09818577e47d189fff9fd335cc53281ae58f15a33ae09c2d1f4fc7eb432ee45dcabd9376ee3debb9593918f76f63e4e4ddc8c9b97b2b231cadaf2af5cc9c8bb9392635b1f232728c6f3aeddc9bd945b34c8c9c5d6645cbd772f1f24c7b645ccbba627d3c82d7264e3e266e197349918f7b2aee4e2e662e4ddca2b8ec3cdc4c7c92ce776ee5dcc8c932ff618f9776f5cc8d662e4e41744a5dd8eeafbbe978962ab51ad6a3daaa4c4794ca5bb395c857d2a591fe2fa1b920444ebcde9c65f95b3249136558de55f8dd6b83cac35f45ed99f2eb22a55ed0b76f0fadb80cd9a1d71444fef75a0f841ab2bee83292d9afb40c408b3eeefdef41f30383e8677c35b34f32d8c6f8a48846e7c8df56f0496a5ab24f43ab95ec69468854f8fd6dc3185d313cc9fe6f5a00000),
(192,4363,0x36bd5ab46af786a3809e7518457bea2c978577a4a109d5bc7dfb8c119a485a3ce56ba482137ce6b6f19a564da8a64f39e0a31519f23ad4acb59b07b4cda7b9efcacaacb566957e386b8b2784ffe25ba4ae27e596d15fb793bee1b20a3a710399647f7be19491d67048fc49fc95c5d0eb3e153aa78cb5e34608f2f3e46528b119743e51ef7daeb26224ff8f4bc4876f95bfdd00608c8c84da337894cfc34809797dba3d42c401c7ad4fd2a3402ede52fc19c7b445bcbeb42f8a4fdebd290f7ef294537e9b8c7e2524e523089ab80ca797368471c473c957fd8856f14cfbf013f037fbc4fa93298ca37b9f7f6e3d1fad8ee31be8ba85f7df0027eef04c3031feffda85672c5cb6a7d6fc9c0473bc5f8202287302d47a8c56540fb1d9e85ef0fe9c21bd2e20406d402e1dc6581b3cb8217ba5e6f65e6206edae30ae3e47a6f5e6772ee87eae6005f0864234b7c46f016e002f03272770c33f12953f63d173b5fcaf35ea073f7c047dafed79aa47aefb865fd4c2b376ab76b16d5785875e15bc2c5aed953e57ed20ab598e569cce547e7ab9591151fa766d424f43ea511ae8b0d9b292379406d74d935faed8b5c4cffcf5629fe4b755db55daaebb75d75dac5a83a51be1e75bc8c372058c98d462b4096380abf6db163184df9e68a4576845ad855e1d42321702dd68809d30541a9526685b9010b721865bb15a5052676fb4889540db360d98b12f835d2fd0d88b1a4abf6bb16be212586fce1254a24b9d9c2b75e2e10000),
(57,1135,0x1a0d610945cfd9ea3581457871f021b0954a8fcfb334ba5f330da716bb20a19dcb585876b11a39a710a9f29f692f08e532486f9d0068f10070d941211003511638222afd7ec5ad89cdb8010038550595882c674aac68b6a8a9f2633fc835e8dc3394c6d136951fab66ac24f4000619501c897aace87ab059a00e60ecd78b48640d3cb6b0f0ad5cc2aed153e53ed20000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part82 : PathN TraceStep 2950876 s767.trace s779.trace :=
  path_of_check group82 _ _ _ (by decide +kernel)

def group83 := groupData s779 12 [
(192,6115,0x3ce525d430cbc680088a2b8c056db064477021830be9b49b9fecfec736e620437088e050bbfc7d1cc1805e65e05f4b1c027fec8da80ca9f8ff7e4ee879afd4c0647f6b9c71be258ded7389ff539c0c9e59ec4f442c4b3cf351316bca561639a16e1347394cb0a0bdce79e5b10a0c0d308553cb09cb8ce1492240d06659893d894ce5a14d300bd10a4ade8cf3d3251216b1b4c25b058cda2694bc2285ec8b0d279ccef2cd3c259ea817090b1942e707763fef8e86d6b94ad0f6969345ef247151f2da6367bdcf2f9a632e638ed4d3b5f66dabbdf1cd0c3074aeed5287fe73804f61aa9eec9cd07de9a77a056c8bb74b13ef15c552df178e1bc3a53457dbe97dd6d525e11041e85c64bae41b5496f105bc44b97dff1f3ccc87dae72f18650ada5bf579c40d68cd76a4884f589222c6d2a3e473886d734c1a6ab04e2ff928f9bce3846b13dce68d02df4f9c0bc2a1aa45ae4a64199d2bfd7521859dd52785bd732914c12c5e11b605472f9bc769b4c0967d8e7355a80366a4a711ef6ba9b707c3aa775c0d22dfee364ace7fc0f522f7fd7a909f2bd3a21bbbbfdc83d67c4881e030dee87cfff8b8602302862088d0f2cf38b3b71eebe85e0158e307dd037228abe47970102a9a84665bbbfaf629800ef0bc7531006846fe5f1ac69a32e0700603838fbaa3c66ccf35401e3d40c70a2bfd9f765f6a3da7c9c4704012f001900558ee31a1e19298065fec9087b4e6ae08a48a28df1c44ffe7ba73c8fd9372d1ef691fecadcc423eff46e30c6a26647f66f711fb1683bb7322e645795898791731aeddba53a62e45cc5c6c5c9c5bb72ee363ddbb5e5d65f9dd62c84c308a4b25020574fb7cdc6c3bd5dcc8c7c6b98c5b542d5fc7aa19731b1f22e5778277976728c5b8f207651ab066b63e35db81a83f51968c9a6e6461e26557900034e316afe6d5037eaacd2cdcae08f73eafd9511993d472231588c44344469b14a8f4bcd21739b1ad62a1cc56b358c704a3c96455fd5d6b2b2b9937dde3dc3053a16f0c7016232cf0c725a8c6c7201f4d5d6bf7995ee31124b2938443696d393b7b3e6820000),
(68,1813,0xeeac9e0369ccb57f26a86ea013445637df3680cb97e5d5b822c3d7f33c57a68933ff607ef32af996afe1d5b861de8ff4cdb1024408f17edad8847ef345c694e41329ce59586da72b015b947709a6059cc6369ced3965f4c72c5e0e5addfe381e02ebdd6fe25b6f07542f75f83c26f746649f68f01e9b7b6dbbec1e4fcbf29f50ee799f4ca3f2fd8a01863bd1f9834f8be9cd0e629b57dafe5d4033fe77a7303a21970dc103ff07a763980d55ddf4692a7ff62f95ffc8e15792b68c000c110343a6e071d461dcd9b798856f3a729ffa8fe5dfdb0a034c1dc3b86266802b8ccee4887120000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part83 : PathN TraceStep 418641 s779.trace s791.trace :=
  path_of_check group83 _ _ _ (by decide +kernel)

def group84 := groupData s791 11 [
(192,5054,0x1f33972e5fbf3f45eae0801b8d43821b9978d4eae00158e177bde2545b3ed6018810657995183a92994b40d14cd722298605bc2f1d4119d508d2b4a2dc0c920c05ecdc7dd0f991187619e6a5dfd6a1847197c31ef3f9e77b51f977866c267adc671eb75dadbfaeccc182febb5b82f9d162a16f9cfea36fe7151166e76b4b2232d1fe57106f775bfdd6ecaf9ef775bddeeef78585bb2d69dd6f37dccefb75bd3b4b39ef0ac26ef7a762dd981ca5a3fdee05f6c3da8f6e3da959db9f743d895d7b9abb5ecef5cec9ff91ee190bb210bec652bda15ef7f25711f43af97bb054c666c2764325b446585ec8ae160bcf9c5810b57f0dcbc2aa08fec4d3d134f3931289e59ceab4d351396f32b7ee660cb9e4cc3cf60b8252eec4a4c312911fbea0026c55a7b811c5eeee09d4a608f5a98bdd0784ef1d95ee772ba1c5a7f7363ed92d14126f3f57ee5c51a7b1d9696c365b0d8696cb63b0d968ecce8cca9f3d8c86d84b635a9857759cfd6168ff5b8fa72b26f64e4eb323272af655ecbba4d4c7bd95924c4c9c9cb2c45cb3abd0a1326f65e3dec9ca26a96126b2ede2c57198fec49132f2b2328aca169a6464eb324b15a5cd2eb0ba8f8b72e0c4c3c5c2c5c3c423528fd1e334e89a8815f4cc4ab34d48c51dc1d65ce55f95c6531476acdb67a3b2d83580585aac87dbbbce364fd5183a9e679c633ba1f39b2b5f807c7efb9fd033fdd9d23eb6f99b5c97f05fbfaecdc0454113f3835bae7144b5ae288b7e498b21e5a3fc6e385fd75fbf808b0a8c5235425640aebc59a84c3fbf133d6635c662578b5e1e215b6e2947e971a23a6820af24f578ca38de29b42a6710ace36975854d4127e59a171bb7bb504cfcb342c3b96097a8e9bcca487d99890b8000),
(192,4000,0x29b7c8555041f121ab7b8994f8d81d3156285aa3966a687b72d8c621a1b0e6d66c287a3c60cfca8bbc6dc9bcec03fc98b7b1b6f9e5b38cb57ec5cba688d267ef0888c2b233a3918d462b186d32b45d177c458aac52afbbc50ced86985462977783a55f743ae380d12e51390267f66e2337dbd26631badf934adbb8df6eb7fbddd6eb7dbc2694b785dceaf33bb3a1cd973d5de6e775c0dd13008de6e8bf8e06e4c65bc2715626a6e09cab9cc0464c7235799270fa4b9a42e8937979a7692ea3e1dcb878646f11b6472b8de43d269fe66e7ec5af2bbde6bdb7efdc7b32b2726f6513dd2be7959793919578ad191924fa0a05184e8284faad9058e98a173a0dd504ecd2d8a042e8a05d6285ab27142ed25be5ca2ea3fe8d61755c16f74df8c71abf05e65eb5baa6a4afba6e2ddf632236dd86d239f8d5dd373d4dae771abba1df97faf7db7d5df6df7dbfdd8fb5c9bfdeee4b4e2dd6aedf7c56473f77791b6d5ad01629dff015f71751f2ae38efeade455bccae8783df1b908f2cf721106b54dc85e7aef2c6e423cb3dc86771abbc1973001abe9dd6eb7bbfdcef799094acd2e9d5ddf3260ade888ca6ff76f7565cc85d3b5680f26be48ca3f263d763f2c96721ce5347c1df99a10f5d8c0ff2ee778de51cb86159c7b1dbd936a71f17011496c324422aa1a859828cd95537c20fb56cabdd10fbb5048000),
(192,3933,0x627936092d5fb6f5fef71a559aff11ab47e931878225ea637ec4502c099757812e65abf76e5e3ad9b38f667d5c049f0068465ea42eed4e43f1554e596ef785a310fbbc45a3844c52d16efb992e1cbe602fb2655a96cfbf65ebdd50dd8467778c7f3aa325a3fd0894fcbb49796ba586fad9aa999efade5835b1b5ad7937f6079d5d099ad846f8ca774204e48de5608e268c22560db023bac5d99f7c248ad78364641b4fa0c61f9265fcce86fbd3f4d1511fd79acf3bcfb7b4ccadfba981f558e75bc05bbac87bbe023891a922de6ef61b153e7719c716647eb71827e4c44e79c839ac4233ab153d6806ccb47fb5c6a1ded55def5cfdeefa7cce367a2235d53b083567fc0f04867380ad7bfd0f8d6cfdeb82b4bfd178c7d718b47eecb67b3f09817adbb8f02eb51a6f3a6f890ea7acfd6a8522157196134e9b294adc634968fe8af1912003540468ee80d67bfd07874545720453f8bc7e767832fe77c1a78dccfe8bc1a473708c22a7d96c38fcb8f7a4c3f41e09cc50cfda8066caf0e393619e1c72c631da3c3934fa2c6892aa29af2354218997db4b017f336f4fcbb41c3b3bf96050bf128385a3e2515c2ee1d80f2b0294e1979676695b4af2c22fe00f0ef32e07808e7de330eef1d65f5cd8db8f631d5e5ad87c479f69f7c11df80fbe6b8fcf6b6c8245af3da3efb192d7a0000),
(192,3814,0x1d5f400d8b7adc9e3f3ffe65d47c7b8f17eff5088353ce33b463e5beff90e25a315641dfef5e07e19cd4e72eede25237f049d3772f26f169b5f8243f06508649ad7de5fc5dd062b5a8a4c73e1350c6fffabeb090f3199c26bbbebd092a53defd7976fbb714f9bdea37f648c0479df88f5c31e37698efbf33eaa07c341fbc16bee91ae564870c7ae5e33afbf5cbbf5d3c9352feba6d79d9b7f06766eb738f83832ced66bb066d70ff3c9e1b3dea3082fcbc93bedeee0e5e45b7397924988fd786b745fad53b2d426eb7c72108467b0db32c25e06db7c700f3d78b248872182de5fef36c7b0d4fbcd9701d5fd9c494d3452fbcb201fe71ab190ddeb3be6fb84b1f7c6a636a1f05eb2a0189fcfeb223db0c8326f88f58ae7f6ee7fec403e4d57f7cc3e5cd63da306b6e3b95fd1e0460f45ae3e31607c1e0433830661e06719aafd47395473cb350f84fc7b1a0f626be5e5bfb0fe37fbd3d87efd8d0b56b979c79a3979f3dc164bb7bccbbd92c556f577f64846f776c9e377bdd9ec905bd3d9207b9a6fcbecdaa7e77d6a97f29b7e6da9e3d360871cb7e9fb6efd42f3f9cf56f307c225fdb4fc7ca097f6d39edc27f71f5fdb50fca12b99ddee056e14a1868f70017fa3dc0118487b94abdc0325d47cbafb8a8f5e2eafb8aa1c98951daf91a0000),
(192,3606,0xfdcd2df3312d1d79facd76bb06660d70fa67c4439dfcdc058a979624cf34ae5888504df9bf5b3dc753659f9bf5a436b9013f22b0f0b11bfccadae921f626b13cbd3f9961fccad08771abe1f9c7e4b452fe71ecebdc6a968d87e593841ec7d99b46c72988fea0fb418aa39a69473fd0fad55d1ce01fe67910354a11f2ab434f9f9470b4746455f97c61596fd37ac8e3efdc7f75856bb961df5e24805f5ecfbaf8f6e3a56ad7e7bd66552ef47dd7ecf13e357b0d923587f4deb651d9438f1b909329265af7519289c6e9ae67a6e6c4cf4dcf4ebb14699cd32841ec3da354bc52d08c695f9ff5cd5dac7dafddbe3583ee2d2a807f716e8f870e110c87b27455c91df9c7241d71ebb2c6cd75be4eb85f0e22c46b7db91cf3b5b9b9d8334da934e6e7eb7375c56ab68c8566ff9ed4e9aabae1ccc0c27bf65989eff0a1dd6245c15f1e597676846f89a50e44c02df6439d8e4871e11310e5490d4134ac282b38e8b15b5c054b2b5c205fc964d03178dd14dd0ffadf824a3db4d5c82be2f6b03e415c780c71f2185780c267e51f7f8e15367171f178573e2e30e3c32461d8be589c98343515ae1a544483ad1a4db38b2106a2c3af25d346a133f70562221dff032c350af26c60000),
(192,3700,0x177e456154e4461652957e531757098bfdd97ddf1ab92a5bef7e34ebeddfde09e2ef70c366e9fe3835e771f20ef77c7124a94fc5f8df933e29b0fb8f8cfd7f371bf501238e7012e0dc889bc1b8e1dc1b9e27039b6e3e4ada124bc7d72b1f5e6e7826bef4b7bcff555a17a707f3fe45b5f7f14df7e97c6cc00428e3780a792a88142a180881d52b3af27bb64f6d694698660b5c33057ef25bf2411af6b5b1937f58835b7f914722fe81233aa5b08125e96c1fabe47cd2f2afcb62a33edbdfb239a97335a6b22f2d56305f1bc582e8dc66eb69282db1b304da49caabdcebf9fe7d8bc36f1af4c2cabfbf99abdffc96fddfc20c0d24cf80189dde322fca6717995424f3439911162b7eee6bd1139f0ae56fe5839a993191af3768dffd96cb754fed31efd1f923dfa18ff43e6275f80e29be6e29030ecabf358cd6978a6e7fce117f9624e091ecfe1f87c1222e0c7e2353c8237f469ac15b4c9ae9bfe6163a0fcc2ce21b1af8cca8693108aec4474036c1bf3be52b047bc2f7e87c9000db871823e24ae06a0a75b08393bdb014a8c45db9bad2c86e02c453f3a432b09ee2c0c102b79a65776444cf2a6b6f2cd8c260c6f83f7dcee81b51aad3b935ff0821324fb9f8c057f23e3016b97e77ca66db246798000),
(192,4792,0x63f00fc2a78aa493a3672267e6fcaacd18841dd860e7637505c97d80b7ef5e4e15f7c784aa7cce7d54f98f640dd8a169efdbda2c06e0e94b86ed7fb5b1de8f23f09f7bdf7dc60fc1dfeb57ec7de913dc7fdceff61f7dd73deffea865e00c32e1bbf07bb891506e3e478d0016b5b3d48f443d38f4c585e98b2bd295d7a42b4faa1e80af1df0ac52c6654f8a7063275e94c55e98aef26ecaf5058646bd19dcbd19d9f5654f8b77fec5ec318c879a7385ebb9446b91957723231f23271f26ee4e464dd2c9d99645dcac8ba38fe2ca2c8fd2dabffbceb1ee07f7a9e80e3842484b08a68e4847098a7525576feaa2842119549112a15ff90887badcee371b7dcf33b8dc6e373b7dc944bb93b276fbbdb9db1bae5cb59733cc733b9db958b3f4771badb6e371bbdc6e397ddee0afb775cc13d771b7dd6e4b4576db7ddee0203bce34f33b6dd6db7bb8db1f99eb946d76bcb6db6ba9b5db6d76bb6e58c94f2db5d43a7d5e636bb5e5f67b6e5b97e5b536bcb6a6db96db6a15ff9680fd430c702c81896db095ea2e1896db1961ac068c658afb1979617a9c585df6199bc8ed53b7511f9970322bd0b290cb59f0a579f08ddeaf5057be7de5611970956e1a94d5b1783b45d16e814009b01246e36d429665a2ddb9540f95658af9dc6968cdb81eecce6d2ea3fe472fb4e5f6db52bced36bb639e3539661341540499f2fb4db122068084b073f42fffda5c65baebc4ac97cb39cccaf139ff13bdd6591fbdb51b9f4e9d48dc76734229648dbb02bc93d0ba1df4cb14075cdd5295a4d95ff8c814618c222b53d4603a03c03a1f000f30c99300d1b4a193047a9a51d85e8000),
(192,3349,0x2dbc1be446003086463145e7cec0871024f3a17f191e0bc236c6f7be271cd9c448ae88ec92b7e1c67176674cef7b35199ef66adb1415f62f8b46d2d1fc436da9b4db72e3255a83c9b7ae1942e58650b6b4f5c5d9918e5b6b808210739ede9fdd3e47e603819db72da83f68696e596d470ecf8b6c1f2769cbf2cdc4101373e67fd47d5cb61d3dd23d9afeeb488aec1526cd7e75a4417c8a5d90a1d6874791bc8dcaddd91bebfd6db830b0f0b0e9ef73b876f12baeba6119eb847187e20d72d1fd436dcb81de5b426a6d8aeb6ac46ab95b5053b6e350b09dd495c5727743747775b5a57d646b1856ad5924f2e30fd91e1d6d6a5d87a6ec80feb419d30f843f0960a0b69655cb5e5882ad43596d5ac20c25b52fd6dcd759d404119494b3a4d90dfd6893c4fc10a9f7fa197f379d6b5caaae6ab95a50f22e07aa22bad15d85390f09496bb5d4e6d9dc0e46db6cdbeadb0ae2da103837d9d4e639720e081c8dbec71038873ecb7d381cc3df76658aaed4b1e119d64a56e2f17be290758b47f48230c46b2daedb69b6db53475b513a7198276b6e29025ea4a4a933643cf5a277030fc3000968000),
(192,4125,0xc8b47f58db39e8db67cbedb6600d8b8b6a4f9001b07ae60823ca552a9ec092f9725ade4631d1c4514b977320a97645d17fe0cac6ca2725dbd771ea35ee1aac83c7b0b325794b9578263f1f96d2c442e610b64acc3d02ea3de0c6b97716ee362e3e25dbb76e1d7d1bb884f6e35cc6ba4c52342b2d6f73378e226c324895367d537b92a51ddf015bffe6a3b71b7db6e85ef3dbee775b7dd6d8b51badb16a373b62d2dd5f7528db6eaf48c15a779cb6f028a6d7c4561a5153badb6f373b632a23f548c3ddcd6a3dd500d06bc3632b2e5c60408a3729d8edf962d46a6d87a105dccaffc9407b2563d696adde320f2fb32c9a79bccb23f634338e90eeb497cdf14cd7d97de590df82a6358987cb997bbc01e4fdcdee87d8f3411515af2f01364a5fad2bbbcb9725b755ab552e54cd92a1eb4b16f97c996acdac232ee58b86ca36ef72df81c1ba2c742e7d0ba8f7e45791351b3db115f53d1722a7b4b4a2ed071ab677dfa0b6cfbe162ffc71c96c96a75a5f14e4b93da8f81bc304109bdd8b9ec96375a5d54b9f2e7ff7f1e238de4cf30e41e952682e1cf49a3d67275f7d5adbbd80b76fac9f723972aaa74a1bed84b24905577920a4eef0d2761c9073b875d78785439a033b7c36e9c65f62447b2093ad0915b1243d5c90c91db921c2657e048f87e771f79c85d47bd18ce48137316e8baebc5bb709f45dbb85e09ddf66162f3bb8b81d564ad8000),
(192,3626,0x1549523fbe91a74e50391751f006e4e04ee47eda99b0743ec63a64a4438995be2a0676f8816c89943b9c3eb63e94679e1e665c795d9d740173d754233b314178c8d514777dee9c52de8dd25be5d11f305a23ea5bdf0dc72cfbcbce6cc9ff9d111e73ad031cd0871a29e6827e5d19cb4d799e60b4682a9ae1264ba8f246ef66b434927eb471deecbb017f6b95a2fa5e211faaaec8d479cc90a671ef9f9b355b37cfb15bb42a2bac7b403d92c4eb4ba31c4c1ec71cdc4d1f1308bccdd71b092c56ffc35f7fb2b353138a857885cf7c723ef0d7e1ebb5525909ca533dd5eb723b7d2409c7be3fad2baaf1bc4dd928beb4abf1ada7ddddf20b52c88c5013baab45bfab6e1be130b0afc23bd9ef2837ec5e75e5332e5be7790923b3bc3adf752e03871de3e50a68fddf249df8bc351bbbe34f59148d60eef8d3bc8cb9323b4f64b1eaa2347bd73eb78d0e2311d444b6c2ed5e47e2644b6a7594c3adab5e461e2f34c3f3cb0d7354acf8319021250f1c3763831f77c85f7915591f1c6e4548564bbbe2af7f153612777c55eef53371959c429b33303bbe2c0f2908cf083f6c318dd03d5b5af252825bf252bdf5e089e5fb89abffb8186c621b141b0d71e5e41ce193d6d6bd377a9878000),
(192,3515,0x10f0756ba56db43d59f1736db46c8751f660442a19fbbe27f78d577bddf13f791bd339ddf13f791e2efcfdbff9190f32e43c29cb704517b3f24d2fc14f8a3dd9d14f9ab9703215a07c82f637509289bee7ba74fba174e224710e7ba4c616290f3374b50e3051ebd0dc9da938e035ddf174380d2f138aa0bbbe2d94c4aaffbbe2d8d894b8657675d377828b87495e132844290cf77a566fc67d72efc918360e86d36e4f6950f27d657ffe9031a69ddf1ab6a44679d6beabc91c6bebbbe332658d7d017f77c4e71ac71e87d852ac5257ec29549efc72ee296bc4925fffa9745bbbe24ad165fd6bf438647e61d96c265efeeaf84696899a2f1e6eeab27b32197e1679647ed6a30875f0a9c392d177aea7023c787b313a6fe0234afbbe09f77c88bd91ebbd6a11f9db7d9cfbbe0a41b1ef043be2e091f00b6b0fb3dca97e7af269b519f0e92414aef5bc86b25ae53a3edbc8696f6c2edcae1deb15d49b3dd0663c288ef7aa527bbe14d4b1e4cb56aab6d6380c6393bbe14d507297bbbd60b6e0e7577a10894397baf1e7ac06cc7b5d5bf75fabb4e4e63d6027abf2025f7f61bf762589d8502130ed7c9d2997886f75f279bf11a7ea7a3d4f2738000),
(192,4533,0x7e21439acb972a136ef642521d30a85e8035b67dea7113487648e1dce84f7b6a4047225eef87c533995b368f1e819cfeea328c78af31127e7f58cd5fdf53be1fe0002fc6ef00683efcfd74ca1eefa3f12d5ffcdf87a7562b2fff2476d565efa9cb2884283a88a72bbe4352b6d28d6788ab581dcc5c180ce5fccf20661f5d5cf5b292597f38c806c5398666fac572597e01904c7d85ff54ac61da632cbfa1e4180ace97b4a273086752433cd4690685790ad2eceedac32b686871177311a1e7f2c981a581e5daea6620ae98e7564a85b54794f55a5710cb9c46a175c8c424703469821983b6d6975ad2eec7e1f1e2f9e25bf9d2fda597ff9e41978c069058c9c9531d38b60838b7f68c223278bf9fedbd7be778b55453009ea787fecf6f8df5cc0980da977c4f6015438c059cef0dc7b5c3bbb3fe6581309c077471f3742b204c2efd011783ad5c4fd7f5b2bc01fa7d25b5603bac530b6dacab55e2e361e25c2b79d878d8b5951e7615dbb76ed576a9b75d20f2ced5baabab10b6799736d76312aa712d59acbecad558955b2ef96c62d762ac2b55555d75527112caa295310b67545550611ab9d61445ac23b95674972756562bc5b1682092c540cb6aecdac40922c565d676ad5389556595845b9aedd202c2fedacbc686daaacda35718904b917b21de77c2bfe3af22de262e2e1e292a6362e1d284b08504af6b185876038808d385562d54e15a127b9c404977aed1412bb3630c4515b26f93855d42c715d91412db2ccd9aab343a6ce1dba70ace1bf3948bddb0aba6d8000),
(102,1797,0x2f22d5b0196b7728b667985aad9d16a6de1d9130036c0b0458eb8d28aebb15db08161d2b86afaeaa6ddcaaab1846b8a70aac2147cbcd77c2e8ad6c79511cae456a2a951e93fd90b32c461d7ae3f6da2198593686cf18b8c7d4bb18b74fa98dad622148c4dac3b2c0184c95b7abb001e19715d6d765842ae34a8c3b037e68d0bfb6db17d1aea074a9042584138b17058c3c2b16cb7896f08b956ccf6762aaae5ba44ba863461db14d1538ae863186f82ac2cead8bcaae84b58570856104d6a2e5bb34259a62a6edc48ac716fa4da648a8fae09c5798911f210a43a2274fff9f8dc8000),
(80,2161,0xf227800cc87e9f5815934287ff9ed7d16fe5f580331b0f0b16e625773170ae625dc3af16bf63d66bb753fda76ddfb4d45c4575fb9fed35dff6bb78ff69b777ed8ac96fd2ffb6292581bbbf6c46c5e68268fdb11d65e942178c098fd8f2b29cf2bff22452a1c5783158c3446305ea24fc22c599dcc5b58b8cd638af1859e312b6b13fda8a7fb52ff99fda8bb5b2e527dcfed9b5d66d2198b72bc4c56a21662e630aa69b85479b86254696c09e97ed352b661fbefed35f57f6c5857a4bfdd3abfb629917fa2558575226e9ad7edc3a4aff8aa2caa8d7fb7192a887edc642b2ffb716ff74bb2c3bb897309ae63ede45479c861fb83ceb6ddcef3def9fbae17fdc72e0a7f2f8e90ccda67fff4047edc28000),
(192,4366,0x1573c4ac96696c42726fe43f6abfc86886c62b0d18c293f01fb55fd019385875e25dc5c5c3af1b170f12e5a7fb1f8b0bef7f69d7f45ff56b7c65ec8799ef8289a59ec425a5a34b8de6c541698460b9013d9a547da16ef2b322baf0f171b0f17171314952db5b7dc3f6a67f2bff56c2ffb5a7180cfb59093f33fdd5f98589c74375d520e661a94b82652f9e42a3edfac174d1ad47238820cd5aaa51181977dfeca8b421a47fb60acc017d4f7307d2a3ccfdbdcddf33f31a3ed7778d4fb2fd8c5ef7ea537bbef6280d4013dfffe21d79d2c2134259239a39a58a496134af2ee64840bcb492c931cfae78e48453cb1992e59258a3b04a944734232bf042784b1c702dba9ddc934b08a0f92cb6cc8f2dc4b333c960c233ea7101acb3d688e296465a884034e73c509239c40a98419aa879355cdf2979c081b146d10a48ec5d624e2499972c908a27fbd193245032dc05ed42465e4c240c3cf5a92c2394d3ed117428697c13c907cc5c042c710914465c9cf133c348032e2d1cd1582f6649e1491a805b89a3205223818201e6c41e5ea94b62fd24d467fce62ff5584826f32173e6a31b6432b3e50d02e2944d57af1359f861a19c418a5a88569aa4307e08178a63649e226b49620f1b418fc1317f9a1709662f24285050163354560be8df20ca44a53c4604a4e7b40beb98471b0414189276cd2dee189103d33f2e6929725aca3245188f9a58e2739a82f84686aa22d71113833e65dda7c4fe4c3440bc01332f7ffd98930000),
(192,3673,0x19328d9edb10e0f8bfcd885849344f6d36632f58100d8e64920100c917b878f96c1b1954da4da3a1b40465dc49205a1e424be87f43acc84719022ccb58907c6de313c5523a450f603edd824718f6525b0500425905e483e6b9622ca695a421d818305ea42f414816ecd83e2117f27c01f4daff75f44061830a562cf2b0a656139586c4333e90b481cd2c6197bc460b47e1f8c4c1defad65e2abe97d3f0e843be5556c4e6b5ed73d227943ff7c623bef78756f8a4d9c454783e312e843611ceeb06c495d7c853fc9f4c099de7dd3007a504998a68100429971b8debdc2fde2594d71bc39cbc27a8fa6383119be61c568cb7eadf6860cdebd43b238d4038f08e371f60e322a943aa38dc46f887180c21d3d2906113379059193b241562fea13bb20a219937db4820884858f1208b17cb09d690458bfb84e9c822c5ee989dc90458bc6313c2904111f3efff93052c60c4214178f212941ba73a97ae2009c3382fa8b7422c7b5fec5f5e1217a23a7c50951f9bf9f3c255bce7f46285f4fa848d11f4634c45f7e8f2b2471af28bf819ec47ac7c8febbe3d63f1ff6df1ea4475bea34338e738a36fadebdaab1c7688b6e9b273ea20bfd39d003f4c00c7f113a0c460f7674022b3eb427bd4e89c5f0000),
(192,3750,0x1ec6745d68beb179e627722f885a49dd8be1fb67e4ff261ba24179d0701bab417a3a7815f8d8f91b266522954de77a77420d4f4c1d75506d7f3df41b8f8bfd3cd41b5eecbbc506f10afece8356f3dfdd8953fc871f9b78be274179d1589e864e657fe689cca654cc9c0a6c999b76bd599a39d4f4e66ae4e918eae66b439b9a66e0755bd2081bf61339f8ede89de99df777a2776677ee7bd11ceb7ee37a2104d3f0ff93077641378a9bd73075f78bc82f423fd97da1f9d443e768a7057c3308a7058dce77e78f6bfcf64ef0e9f14ef23fa7f4e79de47abfebba779dd894a9cb4e7ff1dd5711a46e04e5bfc3da1676ff1f9e158913da5364e9b9515536937cc3a7ba48d4a7bb387e6f1880f1369a7f6c4da98dad0e1c6c44067b94daf653e3d69b6eaa7be4b849ef336eeed3dae6ddf0d4f6f766dddda7b5f0bdf7aa7b48345f00834a7e58f4dfd753f2aeedf4b7e5737f92c24aa58d7f6d94b191491fcbf913fd92f21fcfd3a5957fe1051d39ff13dad93fe82fec12c96820d39c3af344b89625e94ff2a7b30a08114840c381f51380901df60fbfff3e45c3f1f9ed15f8deaee00ff13f9df83d07751ab02151f8bd037b9f89e47300062a1973fcfa40e59c818442b24221594c3ff94c3b642ac10162f568164780138000),
(192,3265,0x50213cdcaa1885908d586ea81b411a99e70c87050591f3f49de9fbc9c118f2180e84c7d291a1d0ae2d28cb562b4a1e46d77dbf8c8de40c880e96358615a9fc1a4069946b2248400f3d542d2225ec0861d891266896dcfffbfd8f321fbb4a828d5ae6c8a1f934af9ab6ad72c943c166c0d6a40d83cc90821ac7f299a166b5cdc131568591f43494c611a98a0606bb19579202a97a4d50d71660cc222ec58cb23e8e93c520ecc26a68ef54773cddeab8ef7eda533cb47de69603c27626fabbd5b1a5299e946922da2d8e4ecac548544d4be7a57a1fe6ffddf126cfffdead7dd7d93bfecb9f1de79555601365e73b369df1974f73e8b9610f923be6f4b78ecb5f3505ed98a6e197435187cbb9016c642bc23193ceefd2e1bcd42b19066e0a6f01043144f535dce6c6c7dc9832cca8cc17eab3143a2146c84c002cd02ba205ea0ae8519c5e83e225d020e8c09e6683719a4d67e90d8c37070b7803ff7f301cb38a5338f459b4e23f0019b574cf3c9a579fc9224ee41769957e985d88ea32d20e7e7b63536309503e792a10ba9cbf5be084f11bc886b3638de4708000),
(77,1202,0x167ba28c8a0c9f13e4697fc0e8a4591ee7c7211463b1b4913a209f38a22d1f3de08283f0d30d90df8e17d217f3246e08997d96030a795ccb33ae71b5ee9232d439cf49873cc44fb97e58c50bc92e5f1d7325511995204619002bcb1d70e8da29adc5929239ed65e0f89c64ac5a3e77c11a7ec8f75f11ab261441f403095986f940d8f33123c80bb4cb2462c02cca20f66959168f9df040000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part84 : PathN TraceStep 3199338 s791.trace s802.trace :=
  path_of_check group84 _ _ _ (by decide +kernel)

def group85 := groupData s802 8 [
(192,4617,0xfeeca8f61f7e9ee4182084df33de0074cf459a299e7a66a2ab12d9a2ccd3d545544f628b3627a68b33d10a68c29699826d76292c0b3d561e4caf33da98cecd8a693a32b33d52d83abc7627aa69aaa6796aa29a2c1948c8408fc85cc25134f6aa9e59ea9e8a4e7349f2545d52175e93d56662f221198b5cf668a2a2ed918135c2c5544d4d538048aa834901f34d1488c6b8536e98589e83b1580af4cc590a5c7469f5a154f30a0e9a26aa82ea5c5a3b788bfd94ba942e3a978b0f7b672f2e16d4f35067cebd7c549e9a6c58a03d74659e92f961272fa412c4b54f66935514e3a22d4e74c179e2fe93792da233de9a65c2a29850288a700c03cd3397ba0d94be3852c09668160d7e74d28a0a7469f2a9ab819fa3497f1084a85c949e5a2cda9e718a65317c5370c205cf29e6a6d406442b8a6353540c905174d0b0b54cd38b208ada9a0b7acd705f284c2d3dab3409e29ccb023c977a62d869a35082f78752f202ea1e35d45e358853a07ffa085dda7f6f2c1431ec6a315a8a8a4f46a153e3c1a436a0697dab4289e70696f68600d8bf768f154f874034a1df85da19be9b4b6f0b4f1deead2dbe673b4b10794c5dca4dbda5aa44a0567f05a7171da69b94f417bc02e0da7672d92f16c5e9c59d8bd13107f00d8a9bc5ad8bf91a622d64bfcd6f16705eec37cfc234bc59b01f1c59eb2fee6a5de31040a5f3458d8bd8b1311620d5e2f15e5c5f0d7b899e6d8c7536f66aaa2bdd9ab76db99b0c3153a99bdddf652d82d04eeb39b504a9ee6ce58f7dece59cc325339db4174cb397950812e19cfae9770000),
(64,1192,0x71b3a5515f7b3adf2eedeceb7cbbbaacef2b05df1a6c97684893d9cbb41ec9ae499e1cbadca43b52eb0622f100c4b1b9edb8c4460c45669a271b36651bd9bb6f3cece19b94e1baf06431189d3c2a337699afc7d193dbb38f8fa3258bc3a268a320ee72f21e5c5d31d958988c1dca33abc8c06098d2a7c477822ef7ef179a50d10c9c575116b49b4c9150d5745d665529227ff015dc8000),
(192,3936,0x6d5346b5588a56d24f46b1ecbfea8a47d3fe5eec7e82489e82c74bf97c1538fd4edae7aaccd3d1668c7ea769a2a98ebfebbfd858fc1fd59362eed3c8bfd4fd2f736ffa9f90e9fec1e5376e9fec1f36e7e17ec1faa8afdafd83fdffab1ff37fb083fa0fd58fedff610b7feac6b17be627df7eac6e3fd504bbc3f54140a474427fd3fd83e6e530cde9af7e4ff61072b25de85fccfec2053f5f6bf6107f917eaca0657cefe9e584747d2f7d877fdc79e78f1ff2ecf73e8bd880c5febef14122cfac06a91794f6ecbbf43f20362310d18c28bf37c9111bd1a8d6b5e85ae83ca1f8fe4853749144e923922a23f1849a79e10a669a89a68024e71d89e59263bbc71cf665966a08d204aa34a884e5e090cc21285333cb0190e5251253381d4c27946485ccc2160c0d731741e7fe48ba18304491e01f08d01e9e731cf66943c101da58e8a291d100fd00e0c4a810734cd280e9a2594070ca0d5049ed2d89a8684ca796c42701d362494c0b5534731ab088ab060899992d7442884d4c262bc42831551488aee4106c64cfd620205028ca9100a80e829c66a826885204c6a2a70bc6a82ab4720f5154c00264b1307516439d50110b69925389a455209509d52035a87c7144f80ca2eaba600e0a8075270a814a10c6941cd9847f2185a98b912b530bd8faf344735335545204688d118b338000),
(192,3645,0x2f4670a5a6d585561862aabf535540dc4f03f0a45d8544930a1d2a0196e202985d29828638a691ca08d8793a03c8c6d4f80ed40893ca42a9250febcf31f7c91451be391d07945f941f685cfc15018dd9ca9087e50d0df4114d0d27ade72e8453d0b4230a6bb1fa45c2d0593434d3690bf41b4783fda6ee7f07d760f95f8edaf77fa660777fe7f9a45efbd3c4a34401e4e28bf0ffa0bafd9d34d55518562cd9aad59b562cdaaa7c2aa8a6aa2aaacd53e1d8aacd828d2cd14dba68acc9841959b166ab25e71533625560b75ebbfd2e9e87ec1fb63f07fa0dc59b158322ccfc15534dbaa8b56a7b21b382d962259b54536ac84313d6cc4d059556e8b360c2e5a6aa67aed525baf5bfe8acd103c9d46cc859a2aa4ad16e90e145a0d99614f6a8a84d8475a4020cdd4d5b2c2b05666d0ae2c5a350cacd16f0a866ec3b1dbfdf6041c51fe1dd86fa2c998b516eaaab3866099eb0dee6f0b220e27c210736a9a0eb7a4503037c615ba37c29e87f54fa4ba4e9a8590339a8aaa96316b8ae71215642db5a82d1a8c4f683687d550cf95867130856e2b9e92cd2666c267f6ba596fc5bb061ac2cd3426d05574d5cee680b55630e72f15029335614e19c4dc12ad66c6150da26562c558935d8c8000),
(192,3295,0x343e5a8b0db992801792d4c3dbb60d916ac9a161aab77412b42acad35e9521dcd3ed3555d5495c5d189a0098d36f310d1190aca80ea2c2b6189bd82b37d12a2e835684253e18ae012451386dfdc4d516ebd67fa4c9f53dcec6efedfdc63bbfd5617ff3ed3c2773f93c71835005d111ab032e83bb6a834360314f8f2a81f3f9c542218528d54b2febfd090c008b497ecfa1238ccc03ba498867ac655c46174014a85ae42c642a90a2446680e0882f72141a5f17e8c880b1943cd9a859cce881866986642e4e73cc2ec96629cf353581ecda223c3fb934d840f484823819934cd346d303d86380032c22346e8c6ddb08d4161dd1985412834ecb994615815708041a734661a6237a70dc5c27069a3151346d55120b72e855b44d6f9e886ab3c2561a5594ab5a36e7ff0e05ec806a3b45b0432f3616f497290bab7303705b334c1a90531649a786182e097e3a62f6985496bd281b0f03fbd9e65ec46560b6bef04705b66a8c97ae0c071e503612cb71ac40d89406843a75ea5b2468ac382f60d54006698076d23b16c111dde9e0b58a5cb369cc19f905d8d2b22a6674018000),
(44,833,0xb7dc3540a82fcb4ab13e17f79e46297261c161792a3c823994ccb6885c96bcba001a4cb9029a22e682c85be504484141b8d620da5a12a5eb0509891c1a6a5dda7eff212dd36ca79ff7b92dee7f0c084a3c7f27f0c10994155eb2fc4667ef7207792727ff0217ef750000),
(1,36,0x7fff9c4dc8000),
(192,3826,0x1f50e424f37e71ad4feffae9bbe5bd755178ffa1797c9ff6c61f43d363dd111ae3ffae8ed60cd8c26a16f166187b3ffae36c90163279bffae36f37ff5d3705d018819d1f37ff5d37e8174285e2c7bafae818d4731e8d444337b51ad6391ac42e9295e0de6a7b5a8aa88d283b3ad8e5646c2797c75e4ae54533e9458ece6234c5e8a9709ad8986f2bca85988c686b94720674957019a1ec2c64f62b14d520bb7334201187a8d620802cbbf0f065acc2ecd032e51956a661f9158d2f5e10baa54796634d5e0b0e801a4ba342fa41a281c85b7442342c34698755c13b27ef042c6beb10bc79ffcfd64c7ffb47188187ed24c9caaf6bf58edf42d17c7fac75133016dfcc788306d79b226b1c220bba7023892a416f0082ded4d67748c2e85204e48656cd2cf434e04a6af15d2531f1d830d4ee18e49468292a30ea1a058e0ac34b835b258d3686813a053c95a5e1506441f93ce892f0e199c5b8d1496d505605a5306232a5d619e0244e60448272d778f361b8a1910e284ee5e58cd46b2174e82463055db8c12108690069ea7b5fac903f47f83197c5f898878af896eefcef82d01411b250e351e5eacef7c38067d87bb99d0cee1f807bbebbe5261d912a7a4f9690147269b0b39e6347ff624cd707ffd8930fd16febfaa675cf6cb022813242d0000),
(192,3712,0x5f4c0ca986a12d403179057472ab187bd7620cced85308518439d950c281dbd1e83ef7d988bfb7d9894bdd7da8a72ff1f662337e7f7df6a281647a4f30b1946ef65f23197f5fb7b8d747a8ac00d075f80acfe3f3a3c01ec3ffe77577a04ff22f0734734708e6842141654673eb99f09a11c5297168e68ac17b9493c268cbb5032194d19411e574c52425b10797aa52da800af98d4845342692584908492cf1485cfa465b6434132c5305eca57cb3c86794a5cc970904319098a7959585e3413142068a2788324cb08c3b2b076da298bfcc7c4d2b317920903570b9308ec17d96f9258a312e4f11d12e39c52054322d824cf0be5d4cb3c61626584a74e45c942c70e194f197faa9a6e98a4966a2111a609791b625b97930e84c02e0b801c852ad34af852a05da9048a2490766a0267c91ca5cb2451d8254a00f20bfa88d29c3e9aa46dd4071a56d8a0f92cb6cc8f2da95a2b3e50da323357124b167ad03255232c2819b04f9849181587b6826899a8e6f94bce040d4a360c3219178a62c6d829ab6b2f961289a590ce898af6b74fd21a9f116b5252fee1259a269728cca0218a98bf58bdd3129d4eb2eed3f5b14e662e09085b2c0931d825795bfeae0cd4ba360b75d593ec5d94657c2ed4e97aabc5dd88000),
(166,2971,0x3edd7a6d2362f45f9307c2f4dbaea5e9b60e15e9404074d7af7282467f5303ffc504439c497822a9f24fc30d0cfd3821b17ad09f8504362fae69c304362f70c42086c5e5cd3ab04362f8469eb608722f3cc4901aabfa8355ba7625b1a0352319445cb1ab3123767ff77387ff7737978d7a9c01ab456c7f445285675e920856ff93b9fffbc5b5e32f9419936f41b8cc9d6166b2ba7f8b9c1cab5960f1b554988f2994b7cae572394b23f639443422620c2c89532db4825cc565021d96756699af22a55ed0b0bf59d6d88ddd705eb9905b68b08f7e679c1399647ea701d296a313bc396a9ab19739d8aade1143f5096c3d70fe4a5b15addfc096c7add6ed8bc6313eff5ba42d2fec6d9c12647ddbc1f6a56d433b62b4a201ed5b6353cd2ba6c7be22574e023f272bae9c01fbb4aebb9b8e1b5c24fc0dc70778bfc61de5bcabc271aa2f58dd38d633d258eae35a98178a360d34ca8c5876fefd1b5bf6fafcfc6e7c7edf562f74c4e3dbe81809bee7b7c645dda7e960000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part85 : PathN TraceStep 2647252 s802.trace s810.trace :=
  path_of_check group85 _ _ _ (by decide +kernel)

def group86 := groupData s810 5 [
(192,4907,0x3cafb3f9fe47b6180c2780006a9cfea2888d4e68e108a59259248e041248167c9195bf17e6991c1f24724523ce72f79628a114911392383a53aa638de5f97aefd46edfa25a7f8b3e3791a44f8dd1bde5e87411d106ce42a92274513cb256230f289c51ab22929d0e8f1c8f2c35796b5242ce48cc68299f4795f13e47135238a3717449105c0c417b8242547c45ad6c61a0cc65ae4716b4bf82ba1267a485ad7c61f4bef55f196b622f5c3ddf896864d44f6a6a299ec5349d19599ea96c1d5e7589ea9a6aa99e5aa8a68b16292c8408fcb458a68a269ed553cb3d53d149cfe7d33cf5534599ec4f4d13d56669e8b34332a9ce88aa63acbadb542c5544d4d5384619ed3514590c015edb10a6dd30b13d0762b0653cb31642971d26a2ab10aa79ac9a2ce6aa82ea5c5a3b7d42ff652ea50b8ea5e2c251397970b6a79a833e75ebe2a4f4d362c501eba32cf497cb09397d209625aa7b349aa8a91d116a73a60bcf17f49d496d119ef8a9970a8a61417549380601e699c9dd06ca5f1c29604b22b3b4bce9a51414e8d3e55357433e5497f108335d65c949e5a2cda0d1a702cc5f14dc30c173d73cd4da858a6615c531a9aa065028ba68585aa669c590456d4d05bd66b82f9426194f6acd1288b99604792ef4c5b0d346a905ef0ea5e405d43c6ba8bc6b10a740ffb525b25e2d8b45430b18a29db49db4429a30a5a4bd1048bcbb360d99586795fc82d69eed3ccfc289507e798473102040b381d88e420a2f03977f220065f1c0aee0ea2288bdca474d1c6419907663b81adb19662c65a7f873cc74f1e647f2a7dcda4f523574511789d4faa170ce37da82d8540c8ffc9f4fd0a3646e07ec522bccf0000),
(192,3169,0x9e02c440b0fbf456ae9048f35114412b89692e894cd1993346af1c2466b20872910b99690597814f1b8dad6a3555cae471634ab50a94797304c350e0995a591e23e2c4a0d6e813c423a0a621295c0e2e143d71281a50b9cca5138ad7aea2344b226e05660e507cce90e90d644fc24405d3f633e305dc2faf5ea95a730f880d5888a3bc67d05aa2e18cf18d68909b11e31d774842c5a891fdbc8400b17c602c43010819f0845a83e92c8f16c2a99a116020b47099e06656c4bc1442d4ddbb1862e469b41081a931ca1b8c45265a9e5b77a04d1f7b3c1f97182a2a71701184f81cad22834bb8457b5384d01b4c85a4de04c116bfc31fe046be2b08f42f0939c6cc152043978df8b103f149db12d4bc9ea2a9f12d48a6aa89072eda982ea9402a4b1c3281733fa9a474e502e61deba5036b05a098940b9c379a5024d92c5dca4dbe502a912b01ff832842e39a507b682e99672f2a1058c0be0bde050a9a9425e7cbd3942ba00f1ca162aa7551c24bfcd6f46e82f761f27e11a5e8dcc097a37497308e8dbacbfb9a9778c41050b50000),
(192,4195,0x1064baf4746992f2228935fb162515176c97a34049285ef8baf5f468bcc43a18111a47e9f7aa6c3434630427147e87b323fa3e65e0e5ad8f5ec79da68d6a0951ba2f7068ede177b476740c9d368f9592ef42b7fbfc268dbf775e9b46dfbba799a46560bbe34ded23ee77717b69787bb8bdc5bde37710672ef019c8ee3392319cc6658ca3f45819a80c8019ac67006c341633bd63418b148353533ff0b7bbf86d05be6b683f99dee6da0ff3bdee60e49fe5f06238972339ba264a809ff9204bf63bc043e9fa5071fb970087c163b7b090d95346b3d3d8346b5dad833dab5a7b0677dad7beec19effc043dbec157919695396114267bccb56f3fc54946f3f379f5a37c222c5fc0671c11ed1cce90c22a54e048cb29211966263c0b4dfd75516df82159c522f4f7f6a8efc06bc2effbf0aa6b379b2f8efc073c2a719bfbee1f4f7946a1f777fff5d4e53d998a72bf3bb615e9ca7159ef14e576b6c3a780f7fdb0883b4dfbbdb03100d92470924d1de0ea52b901c407c95bf14fc06a1f0af276d402da051a0f0ea33a6257382d515404188e0a2cf922934404380651d778868e15ee02ac5223dc04c5a6fa5dfdf25ee340213afafdfdd3213fb1c4a35402fad1eae05778f66f71bc7beedde87daf6dbbc03d3e53bbb31effc23776bc007f794952bf1bf77483e7f81e8429bbc7fddd92871a801ec6a3c34ef9847b1c6e6384e53def6bf1dc0c1f86fbfed749f8918000),
(192,4861,0xdaa143cc303223760e85f11145de9fcdf7348634ee8061a52bfcf88cbacfa1ec71fbf3f49c0321f7335462e35cc6b972e5dbb8a59f3eee2e362e4e1ddc6c5bb70ad25cc8b97312e9d9172e1ceb18b9cb1b1ae6263b2be2bb72e168a5cc7c5c7c332b18b70caf9c5b84c6b98f8d8b8b76edcc52b6db85b02e24a9432511a1950e318f8619a6e62e30868c4ba1c8cddae635dba5f85bb5d2c0eb81f22e652e63056034d1db171b1ee16b3ed5a56d70cd2782e17b40d2e5971f119e6c5ed43834868256d9296325d3ae30f240685a017256944bf4e3976298e52b31e58a5cb263071b63e31610a0b2582c6646c79fd4dc2e69714bd71fa6d603e3f0b87c1e3f138dc6e1f37c4e013d0a8f9f9aacc46bdd093c6be31637afaae025fe2d7e1ae0708e59b75fe9ad0895044ae36e5ee41183160b9a1c1c750b7183b4bb9763178c098867722ef036e8225bd76b14cd29acfec95f03a92a137abed81b15fe50b0ac5efc0f04ea076815fd0f59ac78cccbc7267dacd07cdf0f85c6e371785c6e6f89c4e0f39c3e2f1a87d41e1d2f2ae68734c2bf4d7b62624fb65f5b1afcf2fddf77105d23d438e06ac5f7421034c58d3e8f58f665e5e4b162cf3d65eab5d10bc5e170b8fc4e270b8dce70b9be0737c5e1f21b01b5f39607da668e67d1aca1f473753e9fa0692f283056e427fd5cd038dc1e2f1b89c423cb4f0b9cd5e6f8dc5e6de6e030694b86565c42b65c0e371b89ce3bd5de930dd643ede6b8e291d5647db91f1c523648a3295b11786ea85792c8f7e1bc2cc7178c394241dc9abc5e37178e547cecd5186dc7f49b0b99e53616e6bed9b12b8ca5ba2ed3638b974745f0cd93c29bf0000),
(190,3938,0x389cbd2eb1595b57dc11358186d7585aedd358bbf46ddeb4fef7a3658bca9ade42fc5124d0a26a269a6a4ae5bb40954e8ccabf8d9b11f3df298e8c8abf8b9b75f97125186fcfa99c5f4f3427087fe1ee892710093c2e3721be14449cd9e6666719515d3186cb3b5ba3f6b64bfe1bba4ef8801a75bd26b2f8a91f62495e5287d0cd7b359937899f67354627997fb86bfcbb74ef344f37fc7bb07a6afe3778fe47ba96f73a05597b0d603e19176b86500edcdf0b8dc12d2e71c60ed07c4e1f0f9ce0f1b9b28bc46c4f1389c8c5e942ccb85c5e6f89c6320b838bdc9e97b2758dea21c8e8cd7a39eaa34966d1159696769647c0cdcf36a23c9c5f66ad9cdbfa4943ff0da22fd58bf2e9ec42487970cdaab2e37178bc4e09b5b390f6619c3e2f37c37237368fcb83c4e2f178cef793079afa586c001927d7694c737c5695db89c8e2711aab4442d71cdf18a6e970ddebdacaaf62f8dc085021e9d3a9b9d5de0930ebb5497631f11c3df7dd97e1ed49f1f4e42f664fa542a71bba715134d89f4e59e888dbc99161d2fb5378efd248c54f0c20f0f6bef7f093ede7ba0a8bd5112d50c6b8a442b86a5c6d4ff26cd63fcc70b906cd63e0ae28ff2debb7d29b54b57f36a53f542782c5bda6b0023d5d52b1c5e38252d52391c71fcfd506030122983304e405121954a487444e9ffb645c8000),
(99,2151,0x1fa6bf1e6568c6b9f1fead2e9fa739f8f07e57d1ca790563d46b0f40deef692d7ab7ac7957b2ebd5bd0787c7eacc7eadefc05fbf787a7a6c5de1bbc5e5db58c367f17beeb2ef75813895ee209e17179c7e9c4c7a3bacf17b298b0fcd18fdca8b8a7a796dc5e3737ab8f4ae64f3cbcabc6304f3977b2993c5e5af4e2a92bf2b366527d1cd88f57a02f7f2f2c957f10f4ec28f77244be488870bfa827d3f74857ba2930f4d56be271f85c2e2f2387c53de36b84fd50a676e51d8f52b64591ef336f32612077aa36904002e679918f4f6cf1787ce1eaa7c2b38e5109ba195f52ba3c7b20d03ccc9c9c7e0f0f85c727a70389cdf0ce8e52a3e566d28866648ae36136ad5e391191c892f1edffb615c8000),
(127,2478,0x163451fcfbe6fddfe60dbfc4f5b4f8dc6e1f39c2e171b895e410bf901d7ccd9f36fc5e3c79411f91a2bc8cf0bc2328b867cca33c6e2f1b57c79d2071ce9b71385cdf15fcd6e7e56b5c477b3784559b3469f7d041f1cf2bccf0b83cd99a9e2f1b81826b3d9937ae84430807a5b42428fb7f9a08f30bc68aff07f9a077fa21c6c79fb5d63cf272efe7f642829685615fddfccc0b187a0572852fcefccc7efff2a75ff3ef241f1a38fc37e7d27e7d93cdff77949c7cbcc6f290e3bf9d0fafe79092c8f7a40b1f2bbae39f9044d14717883ee2e6f8fd06f3de99bfc8c55f925a387c710e103fc93eb8b44dabd32f9f803f67e688564323e6f83c2e6ea1248590ceb8d78668e6f84fd12cef4fc3424363bd71464515fcf9d5147239ce091471c6e16228638dc371462cf1c2e117a4752e186fd24f42a3e6e68000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part86 : PathN TraceStep 3489131 s810.trace s815.trace :=
  path_of_check group86 _ _ _ (by decide +kernel)

def group87 := groupData s815 5 [
(192,5098,0x1e79759fb7e6dbef4c3087d1b8e124513e33edcaf8e291b245194ad8a22cc44f2bf44b23dbdc038bcdf2387c8e371b9ee6f8bc8e116f6f37c7e27238dc4e6f91cd9d9f3b8dc7e779be2737cdf1b8fc7e37238fc6e3f0b8fc7e739ce1f39c8e27138fce18d1ce7367769e2f1b9be70b290eddbcdf39cd9604e3f37c533456e2e6f8c5c36f1b8fcdf238bcd9d318c8593393c8e739c30639be39a5c7139e64eb8e68b83b44e2970539ce1f238e76e9e1f39ce71f9ce1f15e6bd5e471b91c2e3f1b8dcef1b91cdf179be7387c7e778dcd977c179062ae6cd4f838bc8e0f37cdf39cef1b8dce1a55b8dc6e47183670718b64bc82dfaf1b88266b9e11c1399e271b9e09e783c7e7035074d25bf4e6f87cf7183a888f8cbc79fc9c45176e635cb976e1632c7c4b98d8c59b5dc6c5c62e0e7d37712e5cc8b9705095d3b3c787938b8d8a5a298b76e95a533318f8af33c452a62e363e2972c98c63e9c7c62c24b98e604e296332457194bd1f2e2e4e1dd2e69b70ba85c4ba1ef82e1772ec62f181310cf665de06ddc50d318f8664037e58b74b7081d631b144306356cce4ec131827985db818a31f0c2d89187658856145331176e97e6860ba4c6a25dc9732940ccbee842a5a526474976ad2b6b8621792e17b40d2e594bd71fa26160bb853ccadb0c3beae099ab8763146eb053092e462ad638b974e7efac85c0940cd6634b9df5aad74b03b8d68a6c9d75a231f129834fb50ebba0b17ca0ba9cf80d0b5a9cfd069c911c709a11c09bf36e1d594d084237d5e3bac61b18868c428be511183e347179c1fcb3e739be6f83c8e2901c41f902eb8c44669e6f8dcef1f87ce7363da1022446103b3cdf37c5319738e25573641ddb91c3e738c3f15b8a5af47136b8c4008000),
(192,3656,0x2e238d05cd90e51ce738e1f6a270852181903240d1110e2a567389e5c71422311709f416678dc5e71c4e9a84739c733c47c1dc44790810bcd9ad69e778fc62236c9c8e6f884744f0f91c223a173c1a8d2238bc612cd7cf70f9b2cb4e3f38292182783ce73662ae21aa86f23e238fc40bebfe8d0e45ff8178c65d719c615446c0674e2d5c933116dd6938087fe1b26f021b7cac453a7cb57374293866eac29ac7c49e8929fef7854b6397629dd979ed2f1612e1734b8a440e5e8712f9c0fb295f3a99c3ff94a1f16e3d9937b584cf02e2b2e78a424c5adebf39cb7e2d7fa6bd25cb36820ea4fe7db849df9fb822af524df3d6ab189cedd5c03792a137ab94c00153e50af787b2b0142f4e49137c9adcc85722a667893678536823831366239bf78cd909215be5e203e3932d4a65722a5578934fef99b194284b89b13a1777e6c3808b8c476e6b7891f74384dffbfaf8e0a5ff279e4eb2f131dae18aa3bf0c5d9c2ece1b12565b5c35769647b5b99e688d65117c54d83136ccca1f1ee5f3e39bb973006a67d7e1cbd7d987c27bb18bf6deea4bb26fc85ee2ef349801299ede46033dbb85efc70fca1ee2c5df86fdcbdb011793e462603001927cfb80738314efef0dde3b3bfbc3be10740000),
(90,1832,0x645ef4271fae3a6c5f3027ae1d205abe38343b42a072fe543beb85bc5f1b246f7913c29e8de6ce96aead2b5bfc4dfbf4af77fc4dfbf4affe97c4d8a6672f3f891247534b3bff9cdd61a8e6eb0a39d7761a6af218311fdbf90c7bfe2a1f8e5fbc2e26f5c3b201f5e2d9c909717c39389039fab49c2c5f60274a4e17f10549ba91924e0b8ce2cd9e5c5a2e41d3db93849605e393707bfdff26b028cfe1e22b31ae6ff31f383ea82a1e0cb1fcbbcc82fbd224bca9d78842f5042dc71f8dbb62dbbe2e8a769b01fde10f4dcefdec3c542efced530180914c19827202890caa5243a2274ffa4fdc8000),
(109,2455,0x2c0d4fcdedd37e3cfbbdba878f3f7bd9ae7147f86f66b77f8d57b7e5f338ee5bd0625f3d5ea69c7990f278bd97957f29170af370bfdbfb753f807b3df1e00bd7f1415cd969737cde43dfb8e458fd57c8778e4dd8cacbae4dd80df37818879012fc0c4b3d8f12e02aee78969e9e0f95f89658bed05d5e25770a6cccabd96052e1a96555a9bc703e26bf3e481312326ac84f426294ab07dbca56fca5c9239248e325430ed6e23868f8a763e65c3d38bbbef687e9c587263d863d5f982b32c8f6d700eafc510de0a9b9786fd87a977f40fd6fe28afbf7ebaf86d21c770e7afed6b92c8f6776b4357ebb5cb792b924861e1ae4da03ddbe74fcb91cd970d3e57f3a8f7e0e6b957b57c3d11743f94c2c8c43bfca5e8ff9dfca3fbdf4eb5fb6a50cc0b2111d2ab9b4c9152f4b0e4651225e973ffa4e5c8000),
(116,2636,0x428fe61f45177fe3433cbaf6f498807f25fc9d9dff00adff8ad66f3247e4928637578956456fd05c8ebc473227e2077e07d3a1fc3fc05eff211a3fe19f4ea7e1bc5504795e1242181d3b3ca893e7ae47a074ac3045dec37f9cfe419a10cf40c46b326fe8183f03db0dbc4272f367a04350a135a9d4d72feb1cfb6fc34e65e4b457f8aff26f5724ad9e7979742fc29f4bf0ca7e07f27635aa85cfd7bf0ccefe5f9035b7a6c409d58dffe69f99c6bd3e993c65e663d7e56347abd3e1d5f59566591ed2e03ecfd3ece4c3fc17f213f7e54b7dd712e396d383bd33610fa17033f0ff215fe97f32b77ff21677ff32b53c06af76f5bc000506287f27fc873df781a0ce033f9cfd3dbbc78d433553a7a3729c8a458e1b372a9f33724ddb95ce101f81f50b7f0d78bc7f1f377fe8fffe56f1804cbe35c799cdd4f729c796b9bbdfdf35a8e97d67ee9bcfe5df5a00000),
(192,5907,0x3a554114e52f4a3c1ff25f84f7bf13f51090a7f81f23cff1bfd6a15e58685663e45a6b67e02bffc63f5a9af326fbd9c7cccb7bef601ff31f8d8bab38cc4377dc7a27d8df49f80ec3f7bff2722f2455ad1939743ab579f3a00fc1f904bf85ce02879cdf6437feb59d3f1ae6a06182b6b6027fcbb819f71c617f8c459022dbe2e201dff8f07d7bc29067f9a784effc785df783a1d1f4f0cb0e2f77f30e23bbdef423ee79aa4301d62b62fd4f66d5350777cd0efb9dd1b8c32ff99fb677c3fd17e6735b74c014f1fe47f9b1e5bece66e3bbf370efcf0282b1830d479cf2f2b95d7f2795d9763d6f61d9761c9287dac8237f6e564ddbd938f7b1f20b7e8e4e49350a8ffd4bb898987730f170f17170f1b0cc872e2df3b443f2643d9959390145b26f5dc92dec2b3276b95dcc4329af1710a1f6716f80afc7e0e45eeebe31d14d14589e8b056e8949f6b203395caeb7adec7b2e5759d7f65d875a64fc9900fb4ec7aeeb3b1e5763d7f5bcaec3ac773adc359979799accb0ebf3f333726fded66665eb2f6665e5dfcacccccacdcbcbcdcacdbdaccdcb360ef3f31e59deeb202765d9763c9ec7b1e575bd8761d7f5f459c999797accb336125b37597b36f99342af97317b581d33bd7f273733328b16eff233ff0132714acd9f8b215988288ae0a3ac325fb35e291340572ac462e213b2cb0f12e626301c69b9898a489864efd564bd85f7c78989731abbb5e2e2e362163342df29707cf646af83ad61a1a31fcd6e746b287d8c8ba15041fa8a4df9c18847e5b1c1f2bb0ecb93d8765caeb7b1ec2e197a2d3df703744cf5e343474f433b3f47474b0145ec5e435f65d8763c9ec3b3ec7ad1c03c8690eebbb1ec7b0eb871f24f5110cca1f5321e0721b7232af5dcabb7b2b206d7c58e547e94c6c4c4aeedb6930d929b123a6c47ceb8388d0314a7aae5195cb776bc41451586510a05e8569ba25705ec5f5d1d72736bb98c0674282c56209600fd62814ac6ba0e4b6a80d88bb8606999707d0645e3a19333d8a01ae0d014281d78000),
(192,3612,0xbb4927e10645bb0ec3b1ebcb60c0596c60f6dde0e120b3060d669677b90bb1d876404f9763d8923464a167bceee870f113622cef77919e6d4a77d87f88799099aa0af01aac51d60a88b701bb0d62e83332aa9b9c5663b1ecfb0e4f6238b1c7ddc54a7037d4e2b83473b619faecfd3d0d3d0a7150deb47173c9ecbb06fe6bb1bc234f5bcaec4805b765d975fd7817908d0f037be3716c0b4d5270f13108d9b8162f018654526228b288e68e37f5a06d6fdfc8518d898b874de22e5cbb511bf2c61cd1666bc8c31ba380466c1b20df55c1e14bf7c360dde33c5aee161ab7614df100fd86fd7d6641f5e47be5d675dd8f69d60a456b3213ac72608eb7942aebb2bc6523ef386c346d3ef721ade06eb7d4266dcfd867e960d1cfd1d7b132a54dccfcc4a984f09530fccdaaddf99630a0d4668b6d4758b091a3369316a3ad628a98506b72322b155c6b0eeb630acbeb16826252dbaa18018fcc334d5017c3351d961d431e4d6eaeeb55a79c99fafd2cfd3cfcfd0d128bd911e6e5d93c9ebf94c68aec2e187ad7d525b80610e677857a63af27b43393d972bb1e4f5fda0f08b9577804c079f1bc18f0174e04e709c0f008c7278782a7808dc1910907f8c943470b6f4a8c68e80000),
(192,3742,0x3509c1afcfa5466eb1083586ab8358465e0d4d6169e5759d6f67caeb3b1bbfd6419d772baf1755d893c25d95e7a5de5be835b8c5e86aefb784cf5c371a5afd1d769e0d0d3cf7a7c3c6ed89418e426c7e84a8011de8a6c93d2f301150a536efd2d50853fba9e175680d25c1ef1cad1c7f4763d793b98269a62fae6ba275779bea4d635fa06bae6febf4b0eff2ec3b2ec7b1eb07776ec7b0ebfaebbbfef38ebbb492cef7814778520bb715e1594a9c04ef4e51cf2744e540c05fb9a7ae2c80feddbb3383b6cc22ee204a0ae48621eda65ebe96376d12befaa62f34958f351abb7626adb1ae39cfd2ce262cc4d1dd46aeeaaf8b8cb3b4b3f5fa34eea41f62e7bd975fd8f63d8f5f7dd838033b0ebf95d8f5bd7765d8126da7b2b6a7ddd9331c14649ff7713770c3c1b5d1d2d7dfd86768e86bd984cd8d2175c17c9cfd4ddeddf999d5356984cff108f43d0a2969e5765d675dd9767c973a4ad320765aa5b77a6a6147dccd2f9a7244a7b32e0f7d90e4ef3a6a198c5fb44908ebf2dbc937ef103c1a9ba7f672e4e94caea5ee99797ba3245fc723fa77c3bd1df2690e7877d1f4316a9bf1a56ea6fea78e33c5b43670cf069ebb475fa4d9e45663608625363485b40e6378cc9394b8aaaa323299ec3c3ef36168fca460000),
(192,3470,0x7b5533745148d88fcaa8550ad00e2127b0e575e524f48080c34d8ebfaf1c72ec4a941b8ec4ed61c3bcf8d4fd94c2f57e701185c5e18a66f155855363a86cdc6baed0a999d2d17df049a3c89b98c769c9d018e9fa790d7efb75c06bfe9d9e8e7ebf06c33c99fd40ed9379bed5bdf4686794228d2d7d40ee512471cdab72fe194bb954787298bcb70dee0b0cf01f0b46b0f5539e86fe1c94e2e322b0b4578b9867905156e813011c5014ccc75fd61c23af3b7ef3e753fa39dbe583f35e61ba1b9c5a08ec5d81c23ca0bd708f2e67b2ebbadc53dabade16ce8fbcd8a9c436cfc94fcce71e8d46b5af42d27bdfcf0acfbd970f1cc918a11c1ef4888e68fb7accef47e12023c14b86402f59d00efc7a57644ff31c7a768ecfb2ebbacecb95d876071e95c9c70e85bca1a2b6453d718348a7d6f2a595ec7b12acc625aeca9801b894351ee250a39b5af4966ad6c5c2aeb6f0592d34c487e8734707ceead76a66fefd5adb70e20518b70aef6b2b8e0851c2f9860d311eff7978c7f8f6eb24ce3cd779e569eec79ad9b6e2d138201c11a7619da15b6e241e563b1e5117a327bce8a0fb12440bb22345c856b782232575c72ca6ad0278000),
(192,4124,0x4578c576e7af51dc3969f10f0744feff83a2d338ba65ec7229469593ce639d36a0550a8157c24b5491af2332860bb112370ad74a257afec5f7f99604e5d2856fad9180621fc511724de7f1d7764605e932bf8661c7b3d67867af70403f0c210d218ebf5b089c710c3640c3aa0fea15fc284118a469af0ed035e21f218878879ce7887c3195ac043bcffde170c492e0f9f71473d6f59caa9c8cf63d672af1478a93b2d1d2d1d1cf29698d1c1514723b4ebce05078bc1c0d2874ff63d59756ff55fddb7fd17fcadef21e71079dfe1880ddecfdcc40c0f04fbef8d3af7dfb1babf6ba7bbf93c2ab02015e56ee017cd45f0a62aed3cbdb782614ca96c27cd8f600a13a53bb2be611e573cb6d665f6033b317f0fee61bb6b54279a7de7bf0cecbb6563cc8d5327609119d41ed5f2c64df99e7a0288437ed667f7be707d4b3defadad492bbc2c070901a23456330cf8d1c4c314ce6dc9dc796ffeb3d1781f7b72d20350c665a557254cba095fa57a0218bad14679e79c55943b82fdbb9f498b7c2ae86c33f53474b4f4767b0d2d9e7ec34f4f4f6076706cb4b67a1b3d3cee5b3b4cb33a5b2d338046bc45cfd9e96c367a27567a99fb0d2d86c0c2f2e8ec74f4f63a3a7a3b1d8e8ec495740ec9d86c348322d9060b68e9ec74c205b31b96bd869e8ec361b3d86787a0d6179679d91b0d11059e8e96ccb788640d3d6c83986f0d7af43625cda92a0000),
(192,3426,0x610770121b790bd90f299a1761aed4d0d809046c34995468ec8cdacf1210efc99fb5d76cb61a3b1d2d9e9e8e885dcc9aba7b3d10c73a9a1b160a8d96bc56da3ab5e67d6c5acd9ed33b4c9e82d229b1b2d32fe7474750d1c69e80904e968ed044c37e9d9e7ec748b9950b5254a85c5a46931afd80aac69688760cf1afd8b5f8ac61c696c4312d117b9d968ecae97d8f4f3b68ee16c43d18e0aa6896ca8391180446adad111f12edbb3d2d8e8ec365aedae797234059f45f6c3291ecb61a1a9aed806f69c87d5b16a4569e7346bf48cb0bbc69690665af334619ced8a8d634f6aba5b1cfd9e889fdb69a3a5b016f9d3d2d88b4ad111018387016f121a4c21e0e412574e438574e50458e728c658f8d8d918c762b8728e4e363639c9779647a0bef3393f02557025ac89c8b8b25f22e3e5092ea31eeb25e5be21111fbcbeac9e9a49a258d27a4b45bca375162c1cdc1627a4aefa0bea28301efa12ecc4308ed319f6cddf457def5d4d3e58cd6f793fdbdf060dfc3d9246f43a8717e04049caed6d32e753de60170303ac383e5b013777e8c7174e4f53a18bb8e759ece33b418b777e83baa1c263d0f106d037d628000),
(192,3252,0x318a0f1a25803acf56e1544c7e4d0a94bd934c84637f0b5f6491bb30197736e5c7e2739f997c2b178d0bdb7c113e5e4dc9ae9d4749cd7c81f0ec5e802ec7c2a65f0a75ae735d39cf62928d0d76c5341dc769d86be2ef4eb1a9ee87961e9d640f6857a7e23a3128d40ba79058e3f054a34cb2c72bac5c6695c64a21668b360df9e78053429d9145810b144f5d90551a4af3cc9667b34bc0c226650442d4d3353844e025de069fba9e0e9e4dbc2fb382e3deedf0b05ad9a31b99791cd891eff166cb5f1d4d0933aef17f29831c4a4ba9b03eed89ea5248fa9b03f0ec4facb23bebf7ce390d6d03cfa92dcdd2fc63ce3b937bd3ebdfc070d5b2943d892d4f34d5684cbcd5fe162f095c24f0a2eefb00a4edcc2b740409ffc5c03636b28d1d8fddee066a71817d27f3371ff7c7f212c5dd0fb9d4d9fb76d3d77dcea4af374b70257bc1a27a8986de52496a4ee759bc40fe367251b377ce5fd5b1119330ef938aa7266a76df216a0aefa11f958d3636fa9390f93bff58bd504bbb54cefcb73e4afff74c10fca7783fb57fcc70d7ea6d31bb6b8ae1ae99d49af8000),
(95,1632,0x6e9bfdf86bc491d70d746df00da80da91597b9b15f1b651b571b55e26dabbf28dff94ef85f6efc97de9497bfdf0bf257e5ba60870bbca1ada1df7c81f96c5de04d8fcb799ba1d4dc8f76e866e5a3e7f5371addb9d325850ea3437e71e07cac8f9c79edb46fd2262e4c3899b49b107c8a7f21fc4f0597e1243f91362c3f91d55e119111d6f2987b4de536f6d7c1f7f8047c920431c413bf2ccf92c0852610f1d4dad776dab43210ea6d6bbb6d5b92f525b3ba5f2c972bac060e64c39d196df6bfe54c8a7d39dff19c5023efef8000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part87 : PathN TraceStep 1331857 s815.trace s820.trace :=
  path_of_check group87 _ _ _ (by decide +kernel)

def group88 := groupData s820 5 [
(80,1958,0x1e8be8f2dffbe845f3002037879a9f82673f415515c8ac6b49e88d5695f8984e446a3918d2eece52a4edf29222aa35109a8d55531791cd52c942b2a88e0833e0ab58ae6672cf8cafa229727d07960d6b119da63440ff9aa178bf2e02ee7ef7cb04298edcf114b2ff6fc934992f2bf28b059e4fb1f65e8a522309aa105696a0ec2c666b4d2be7ada1a58cd2f7a05ad8164a96340a102c852df3c7d25ada4bd37cb7167245421c2578edb34a74d1999c7443345f97169985fee66e3df03535783159a5ad88ced94af36baed054239961185a696a229611904d0d1b6cb50bb5697c5311151f751bd7fbc2b0b31503d24ad0a7ffd98e8e8000),
(99,2478,0x148b5cb7af64aa5f2c4685c417c6114cff59c65043b7c9317ffbf0eec24269a6a26a2073fd8cb3cb627a212cd4cf08599a790aa4967b109e144f35309a14cd09e5a279262f0bb99e698b769e79652cda896881d3e74f1cd4d334741741e3ffbc404b3cf0304c8a94e9562b2a1e940b6a432d13c306f2ed4e5e06154181ae6b3084f4cd287b9b12ce01540484cf4428b9d729e52e83c733b09d29c25ce99a4a24a40785d6981721e8c0685500ecf42cc8a30f56926a660b4acb41f211a4095689a784e5e5a89ea80bf51d3e83d8ae6b5ed2447ab9ed56abdcf72b5cd738e83a7e9b9c52b5eaae89c5a3e2bd786b5aa5e3bd78426fa7f9ef799db112b2da6d1653434059c89a84c65f6764e30b5b5e594a5a3e1d963e639549beabe7befb115ad24fa5dc11fc0ec988c39b95109509cd2634a4fffd142d8000),
(41,1368,0x4c640b5eaca52ca5338aaf71fa954d515ad62a35a5af988d289ac6b4ab5446a3951e88a586a7569629642aa9d3f66d7b118f6a14ca5bc456391a5ad455447a294c885c271642350b66819f88b93dd79605effcb0442e97af2cd9558b5d6be09d7995088560bb33faf2ff7fc971775f29c5ca697162546574a69716c269343246127e0ffce9fa7d88990b5b1eeff9d2793ea0c4426ccd42ed61bbfd609a4bbd0d52699e9ed557fecfcff5358000),
(173,3499,0x3ed11de5b65b24426cc5e98410b71d02852ad6cff555c7eb3bffaaacff54e5af854ddfe904cc8d188820e18af9f4953ff9ec4c90d1439fa3d167c5efbf5283967b13cb0bffaa5d515fea6e5457fa998aea0ffd5c8a8bffab1747fa9875d12cb3cb2552970144c25b06622881a1560e7ca69ac4929816aa68e6c7fa9ce2c4cc9a2c4a7399089ac18c6703545520600e18ff5a0dffd5bd144e012bfd504575001414004343162149444d187434e525cec94ce19467192557919b33c6274a60e8ffd57c294610a51a696c4b83a0780c203c4672a64a2498b96b38afda154f41a3a3a7d1786b5ce6ab9c4e42622b9e4d46b5ee57b5a735962298e9398c1cf47c4faf0ad0ab36937d4fcf79a04e34265d960e94d3a7273d5ab7d19a2924431f389caaf206e7168ff8f5c1cd2f43ebc25166ca68814a60688723c94234ebf193d1555aac69468e3a2fea4f3245f9cde3722b5cc4715f42b2b58905305dccb2511ed3012171afa542e4f9ff2c1a757958d552fa9e5822b1550bda16fcf44289a5611a542165fecf92e46298da49aa5e4fe539e34c88465349613cb19ac0b504d2f17a930fbf065c45e402a96f95589aa0ca3d88ffb3f7fe8400000),
(192,4033,0xfc9a3b1420767ea4892f96357fd0d58f8c65a942d7f8bd4af1e9c63d4afa7bfdddf346a9ea57e2fa3dc291fbfec9118c39a1483e6b95c4aa54fcdaf52cc935eee391ce2c4693a62abd97ea3359b47acf19e541f6fac57fe0f47cbbc03a5fec3c53abf5ffa6db58d6030759bd806a0c01a134061dcf29c4cf0dfaf68d6283450975ab430d81873a616e50e22f3962342aa46069605408de38a45aea1a1d592a16d51e576b4ae2197388d2c67b24424706ccda60b9840ef66975ad152350b154a65cd8aa4530fe7297763cff6a0471c9146d9a291b23e47be053a173d07be48a0f839f14cb3c4e7c67db4b605691d21d932c1cee22288bfb166a4416591da49237859f1c237c6f2c849232c34798525cb2170b38b8cdf1b5f1d01a61ee3ab889892178b1ebbb50620ecf8dd0a30bcb290018794f2b5a107bee734e0cf1138c9180a20f0653295ee8a40ef2f8342ad659893acd13e91387bc2eb309a315acdb24533485713cd3855f39d688ded0ef690b49005cf0122017afd3f6b58361a1cc73e9630a1ea7b6ac6a074a42e8e7c8a1ea3b6017447c5f43a0986b92374b1c5088058a1da0f89c69bc5239e565b1465650235295e6299e65acd99b204e6798a6d4b2e92b5e8c4521a10d62ef993d0ba6516c0d90f685310902b891454c49d7b01bc8d13391f142379964f0ac5cc3205fb41666b470c24e31e2370000),
(192,3828,0x874d2e82589a21365295f289f08a3326100d3329211c8e1285039e5b1ca6a01b699f9aa164d383144902ee1af331107d00d60703ff40c0049eb7b6b09ddf8ac8aff37c531fafd93c3307fd7741bfa0ec40842e00d4890260369dc61f20a4c22b11e6d53a3895ca8d5635a8876fd9aa235ac71351515a84685868d3732261c68865611a8e63d0a3433fa50b4d5ac43b9295f90ded2cc452e12140326b4639591b08c04d3ae0bc2b348874819a11a6219186b43864f2bca867402064d2e442f5610b81050af3259a3d85ebc1a74176e6683ee668d2d620459fb60a5e9408b69fbc1585d9a34974956a685fa4c132fc85d52978f3fa3fddc0d0388b500c4f0010f30db0ac2e8b09e5f6963cb1915591d98a59f70625141b21310cb4b22698292e93a400da51ca88d512786b4342416b3389e68c294d0b3c88d3282176e88f63cba706ab175e88601739b91a51a08aa8c39066f1b554ac211a2a2b5a3184d0d233cc8bcd84682d88ad95a6f3a24bc383463584a68b80b6a85c142dba300472a9758d6a3510bef84177cfe7ff77600076de424fafe1ded0c3462b183a52fa92b69f8e97c92edcbf9f8f333337900866684278f89e40d212171058a678d33a1e8fc81a984064d73015a40916cce71595109a8c4732dc398549a42da15e644000928000),
(33,734,0x67b32542d040bf642cd43b6d8c8c32ca6bc74d3b977a1ef3c4782e65a21854430a50b79a9732a6c346188523e817fba82f803c5fef5acab6ffe78ab23f479dcc0307f1f0f1b4da7366b2b05995682c860ceb36b2232ced0d11183698000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part88 : PathN TraceStep 3258733 s820.trace s825.trace :=
  path_of_check group88 _ _ _ (by decide +kernel)

def group89 := groupData s825 4 [
(192,4141,0xe8151e8be0686afddf74d43463186c3a3ec0ca1fbff698592584f35534734b3d89e58589e79659a89a79e885109a984c57fa50a26967a2684f2d13c27a6696144f44b2cf2c954b3c270a2612d83319d109e796c1cf9cd3582e83d5876913461d0c6992c4cc9a2c4a7399099ac4ac994e1aa6a92534a540879966a4b85406ab4d44f2865b4299a62bf92144289e79a89a59679ec42928a3b7d269b9f22c913a37c6d91f13e38a28e273df07be38da7643de77796291ed74532c91bcb47c7f3ee08222564fc8d8daf73ca9f75e7cf540ce0d873230404970efc872c2154f44734d3c279a8a4de495581e2cce5ecd334802f5c7627a2134d4509113ce5b02c13a9a2101276b6ed9e7a64a249a9a04e826c072166d4d3346f3f42d0595282ee809f5c2ccd3c8552079884e2feda54429bb4389262f283311abb71d334f44b4427c0719d6158d68a41d1b518ae631aa856ccac2957f898b12d7c8070a30295102428e8523b8ec183448d18802b42c807d9c722cd1398b10d71870e918a673444b42c72c46f6a3d1ed6b51b8162051756d4f4eb6d2d13cd76f5497a9e83889a4bba8baaa5dccf0b177b9ca49e6b30d0f4b36259c08e99cccd342ead8d8056e150e62b696b18e56252b2bc1159418cc88dc0cc6a18b20332ea928a86fa75d6f6ee6248cb42b31e3b9f14ef2b642f71cfa39af8d627953eec566c8d6bc568e715abab2906e133d501b10000),
(192,3574,0x13351389045330e66699e77074db49722ba6035a29ffe28987ffa1cb32c931dd31cf65acd62348378ba79abc064b1b1ddfd53a9a2a8af02427c3496aa3678a36aa439e2713239ed394d315a6367b9d1973c5e6f9f42a7dcf9f32a3d49af19f15ef5fb35de90d78afe06bc7cbdffccd6d566d58b755345baaaaac15b2a6ab73da2c655514dba4e6f1d8b566aa2d4f856a8aad5341d736ac521595b2a2cd1856ce792dd7c00c50b49873558b3460e4a2aaacd8b35cf5554d933325888188bd9b33da0be1be6aaad04018cc2d34536ab9e9aa8bd66fb5f498428c2b9c31b362a7f57ed23576469c1a5d3f86590f0aaa3096e29ada673459aa811aeab1873946940adcd5853840293aed5566cd8c2a2a327cb62c55893525a8964b75ef1bf398514d558f16a861a35ecd18618b564cb30f15bb9dc0fa6d5aa58461b042699aaaea9e8b4282bdf8fa53f13ebc3ad15d77d46aba7f1c404953fa1a9ad077379d116acd2155b6d52d5518566e839a2d58a6a82336c2b166cb6402f9144e00a66aac801a52a2aa2b105c034cd53e10e329a9cd53e185c6ab5ce935d348b55300564bcd74cd89558b14d375210ea44cd9855fe46fc10b15f5f50d9294886bc6cabf49aa0000),
(192,3425,0x460934699b55554ed32b56a7b355dda0831d6364d13d6f4b689aa878263145d627ad8ebcafa16ebde860772664325664304614fa9ac9cc67c1114e3e5b6b54600ae9fb87c458473d350198349547c70b9495692a3bafd9dc57f246dd9c513a0d90b193e050ffe32de36b955a4df1de951bed7e5dbdcda2ede8d1e9fefde38790f7db4ef351ef39282d416f9fafde3066c2a53458b0070a809e289c6f1a6c5255fd3ff0c1c8861ed372eabb20e9a1d887d9fb1de30390785604008633716271812a2e7d55824651452360584dc051939aad5b85099b1d4e877770991f4dc8b757a1c94534fa634c76e39c1ebedf73bc652d1a8b340dd622402999a8b2122a2ebfa3efbabee8ed92dd7db6bf3647354f66ebe792aa27a68c296c957f53fc31a360dfd03c6960cab373e3742e889e57b86e940dd381c3978df4a819de990f7e6c7996ebed778c9da2569eab165b5c540a96535248b708533ab33e6c3f133feecdfe8205451c959a3f4d3627e13d4359c7bc26a703254ff617f42978022637ea6f193dad55d0bfca55576e6c8ad6a9d28f8dd49d2496ebecb84170113667a9bee82ae9b32e1514cf45d7f49de9bf0000),
(12,359,0x3bb3bfa5fd52d8e65551459b23d29d0a7234a26aa8f5f3e2289bf73ff7695fcdf61a63e27d8f1202d66d00c1b40000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part89 : PathN TraceStep 3406172 s825.trace s829.trace :=
  path_of_check group89 _ _ _ (by decide +kernel)

def group90 := groupData s829 3 [
(4,317,0xfaa54f39ddece9f83df660301a8d48bd77df719b4c9150d10c9c57e58910aa5244429d3ff99595c8000),
(192,4113,0x827171e5f07cb28530180d58666598443b36844630cb0d0bc487617fe42894da86186c42a10bbb169ab4cfbec86218c9866f226a22333a4314338740bbb541992a050c905cc99d5603e061c90cdc02d2687de02c371709c1a80b99543ba2fcac2e5d0ab4332df20668b170958691652ad68db97fc3817b260c3b64aa410cbcd85bccb9485d5b9a7816ccd34d85120b24d3c30c1705aa90685ed2f925af4a06fcf782c447997b10a58c85f782196d91002f5c180d794a0a596e35881b1280d0873d7a96c91b81157b06aa00334c8082285d4ec111dde9e0b58a5cb35b0034e12d5d8dd5983619d0076fb86a81505f9695627c2fef3c8c52e4c382c2f254790476c772da21725af2e5cebeed3f47bf95ac606139e5a14260c5b1b74238b81b5ca95a2fd34000af261d2980d6834117551d705cc033291ffa05c742b68687103111a15523034b02a1978512c178574c60ff92a16d502f67dd8fd3f065a4460d25b8048dadcb541d94c9b328da659027e10bd596b4bcbb5e1012575a150d7beab57bff852a5afb5e338f17d2f57ac1e9bd3e437f077f9b4fe7f538911bded79278dfdc19fd0b566d61d9c2a6de1d9aabb55d566de15ab751d3a70add566baed1d3c58564a54a6bc3b166b308bae8e1555dba8afa575556b0ad6153562974607259aec61e158b65bc4b7845cab667b82c5555cb74948968cf72dac3b76eab75d8aeba30ad0000),
(192,3607,0x2f086e85bb451a5bb74dbaece1dba70b0ad84b36b0b0826db45cb766ab56ed54699a69af0abb36b087da8fadfb05d35daab12aa6ba6b3578b76da58ab3b0bb8b5845c1d6aa1edceacac578b62d043258a824c16162049162b2eb2b56a9c4a9ea8b08b79d76e9b55da0c0aba48cc732395ab251a84eab2fcba11fca92dfa5b3319e252581b6000046ab0b162f3411a6b958c5aec5476cf78104701001538526113a496c5e9420a467efff633c37e5faac6ed8fcb7c237ad0cda43f4fb2035b1ae5dada026a67c69576b74214d9c3b40546a73855d2234c421ba45ca0149610a70825854e3455a9860e39b8d19345158ce8268b786128ad0d834d36ee55558c21af8dc15b216f2b7630b0ec0251a7ac21cb4538468d5571286345debb4504aecd8c314a56c02ac2630e2bad8e1558aaafa635e045f486c379afc58d9e680414992ff74eac01497fa26a8011325f5069086868db491487ebf6429a8b3e38af4675e88b0b02c75e78af4812c96e91c7441651d13abee7f69ae6fc27b26df7a6f66e10373d9b841ecbd9fad859b853007dc8f76fc3f803e3efa08c4cedf57f63300da118d6cb1f389fe1ff731a2685b84d1cf627967b10a26a269e794b5c0561610aa796138000),
(192,5115,0xb8ce149224021e896624f6259a88429a610b12c292b7ab3cf4c94485ac6d3096c1633689a5b13d10b018322c349e733fd19a784b3d502e121632cb3cf35016f32edd2c4f193bf5fc861699f8101df9d9c9dd85403def6b77ddf827b8ee42fd8bc686f4e176e97c359e671edd97bbb905601e8a3c3c7c94cba9e364bc2208350a75201bcc8254889494c83db865eba15a63dc4373bfe665d721220e4743fd497846808cff77ec6448d287b249e31eeb1f888d0fc6d1d30e351d306dc2629c61ded44d636b789d6817845f486b5d834359a109408f6a86ee3e380dde35eef29f5e5a1f3ff8b69ff9f94e61a3510d11888a8d3622b4d0a7462a92a1dbfb92cbf176479dfddce69e869e9676c343475fa3afd2d2d7e960d9e76869e8e86c74b5da7a39da3a7a3a39fafd2d1d1d22ef3d7ebf435fa3b0789e869e86bcb393473f619fa1b2cfd3d1d2bfb4d6e96991d6b44c78c1a615716bf3f61a1b0d7e895e4d131fd0d3d7ebf4f434743474f43433f61a7aed81449a1a621ada1b0d1d8084ccbc58f4b483401f674b475e13ebd2d7e869e0da6bb49a231a39c690222b4681ab4d97673f4b403a859342c0f4891a1cf4706cb3f474c2b39fecb43638363a1b1d0cfcfd8ebf619fa5afcfd9e0d1d3cfd2d867ebf639faf2e8135faed3d3d0d867ec0b49340458c913840119fa4a70781eadc07ff39849e9acb7ec7f5d4d65ed65ec9bb7f232f599378a1e7ec830146583dce8e9691a6cebb69800bd69003c2805d3d483780a0430528d3d731416bc064e7ec3480c6306cc62b19fb0018b3cc889518a1a02a8d9601476271cc24f3a19db03b33d7ec343434b3e9665a2355127cbd352173c03b0d275da5b16556ced9e0d26e04005b43619da439634036f2e04b8ce8000),
(192,3801,0xcb61aed3d867b6761786a205e23a1703a81b8e8f2d3c1b02db8070685b5bb4bfa41046cb4070401869e39e0153a1afd798e3a11895377f1b52f65e5e55ecbc9c7cdcbc8d6310381acc9cbcbbd95977b24c0db979250f3d640d7d233bc78353feec78d3f889508cb7ef92e1a771fbae28c1e83799fb61dcdf17cc3bc7ddd4fe001c7ef92b29dd7eea03c34c0de72f26f02b1d1714b3d66465e6e3e482b02d3b9db17c8f518d44c47ea016e85aec0fb6f4de61f8df4ba83f763ff09b53fe8f79e67fc1ef343fdd26a3a8d393accbc8bf7724850a751348639269cf92221b4874f21b5150a743446a1b0b9da58e8597e22cc4785312b0efb2f80dff79df05843d37c2dd083258c8e10052a4b7c9cf07d25fee9a20f45317a2065771e73e1e61d50fb3e1bedf90111d23d4d98926a284047c6f5cdf7fa4f5ee01bd27b0ee4c7e4b9c4eec17e21afb8f01be5fe1f7f152fe0176f434f8614211257738a8cdba43ec666554e2a068dc6cd15fac1b5f8998d5245017b036da47dc1b9ed65f34dced80d171b1ba3042b63debf8c497e2fe45f635ec0e3fc9cc56fb1aa1d81c6c47ee8e4f6f2e6bcb361996077963eb6e65e6689c1c0cb3aa6e6b71cd8dafb1ac446e34d7a71e9bb83cfe1259b7db9e0ef88c6bc6bf7b1f332f2b21a3d0d42d8000),
(35,606,0x13977736a1556517389b28982671bccb45bb8f35f832f792ea539e066932803b83fbe1e5cac0f791faf51b03d47dcdad7f0a5e83d67ac979d54d3017d21c6c31fbed9cbb8fc436dd0fc3c21e0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part90 : PathN TraceStep 2344776 s829.trace s832.trace :=
  path_of_check group90 _ _ _ (by decide +kernel)

def group91 := groupData s832 2 [
(119,6086,0x1e59e1effd5fc30d1118634da859ff62013c3006100c0c6b4069d155155344f54f6accd3d1559b1666a6dcf6292afea4239278a58472c2114c50f9ffcd91c51133df7a883454f37ae7a689ed553cacb5f3e9a68aa8b145446855f810b32473c92c91cd1c2396b3f31451df3fd15a29a69aa8aa59eab53d14cf55065de77c75fd38589258421213163be62247d663fc083967b13cb0b13cf2cb35134f3d10a2135309a6a610a26967a2684f2d13c27a6696144f44b2cf2c954b3c279a79e12d8331ff0ca213cf2d884f3cd35892584f35534731741e23ed2c92cf08e124f084268470a239a11cd0964965849084b34734709a59212c2059de47e6c60589a69e78589679e144d44d62584f3cd3c2796a9259e59689e884b3533c27a259e13513cb351085334d0a668510a279ccc672cb3cf6214ac6d9a39aa9a784b2503a668e801d9cd0842790077cf9e5921084b09259a11cd1cd2c21242596496134603f4f90f9b1b529986f3e75544f359b53d53d14d5455453627b776299c2109648eec624a1f2c62f11c786319acf09e6a2944fa9255a26965b33c734d4cd24b3d88ec4f44269a89a6a6109e798513eb65b10853442162796785134f3d325124d4d10967a269a5842a9e88e6bb16ecb0750decceec5a4e69a9b3e99a89a59e5b1a1827a30b334f215492cf6213c289e6a613429bbb0e59269ec42144f3cd34d3dc6f74669e896884f3cb3c73534cd1d1001d3e1fed2f6d83dbd27da54d0cd3503f5cf3c289689e6bb6ba3da9e97c89a4bb99b82739e884f0b177daca49e6b30d0f8d36259c4de98eda69a145c1f13cb41ef682e5ea406ec16e81bf31a74cf6a8a69a66a2b9e7a67aa7b73d53d3667a879f2cb24b24f1c92c708e68ca1f388eca746bded476df25d09e7ae89a9a69a2d4f4d53d9a6779ce484258a79239a28425be7262922be7069fd1a279614533494494cf3cd4427969977a14c2162585134d3cf085334d44d3428a1dfc92c935334d1cf6659667ad850a795e49e13cd34744f54212dc6def67bd9831a5f3d4713877bf0be806f7ff73d206806d634060000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part91 : PathN TraceStep 3216582 s832.trace s834.trace :=
  path_of_check group91 _ _ _ (by decide +kernel)

def prefix92 : List ℕ := [70000007,70000009,70000013,70000021,70000017,70000018,70000042,70000049]
def scalar92 := prefix92.foldl takeValue s834
def fixed92 : FixedBlock := ⟨7,7,7,732347,79999997⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem part92 : PathN TraceStep 732355 s834.trace s835.trace := by
  have initialPath := replay_sound s834 prefix92 scalar92 (by decide +kernel)
  have fixed := fixed92.sound scalar92 (by decide +kernel)
  rw [SmallState.eq_of_matches _ _ (by decide +kernel : (fixed92.finish scalar92).matches s835 = true)] at fixed
  exact path_append initialPath fixed

def group93 := groupData s835 4 [
(161,3213,0xe57d1f27e9a38dc1cc71d59f3800f662e262e1927b9d63cee6261e255bb0c6c3c4bdda65edaf718c576ccac61e2d5bb6a30c15bc6c0c327fb3d60604433aec66c52cf940350664a814d031e42c561032bb219b8cff20699a161b985b0431a5a80bc8542b987a58c2e5d0ab32505be65ae5361709585422956b471cbfe1c103bf3b60aa33505e6c2de65ca42eadc019205b334d12c9180b24d4830c1704bf4948807c2fe35e948878de0b111e65ec4296321d1adc59c80bd706008f2802cbcbc16b0ed835015c0865af52d92345f0ec5a6866ae6912109a3e2a691e7f4f05ac52e59ac2034a1295d8dd5583619c357b7dc3540a82f4b4ab13a17b79e4628fa4c38ccbc951e188c1c72da21725af2e8005cccb90868d890cea4b7ca0802b905ec827b44a6d2d094dbd60430b362d356b3e0c0131e352570c61a16de0c5e432eed3d2e4bd312bc5b977656c3af171a9d95862e2578bbb5caf1316f776c6c5af0f17738b5e23bb120a65c81d15d34e3d014ab5a433118f42d282c8ef35911a199922a1391b7b4a77d5c465122154a489ffaf35c8000),
(192,5155,0x3d036c8523fdbfd373cdecd4f43be1ff3d0bd0eafdd00917a6ece232dbfb5f6b0dc7e8f9125443e661c494534d249f270c1e968e8e96869e8ebf5fa1afd1d816be76869e86bf5fa5a5afd1cfd867e86cb3f4f474afed35ba5a65889a210460d30af8b5f9fb0d0d86bf44af26898fe5d3d7ebf4f434743474f43433f61a7aed8088f06869ebf475fa1b0d1d867065fadd3d2ced816dd0ba04d2c1b3ce2e1a6c74b5da7a39da3a7a3a39fafd22f163e45711d2220c1f1b84a48237075d1e477a3df59aad59c2aa9b76acd56cbbe04c2aad5555ba6aacbb103a6ddaaacdaaab0972b564b3bd20a7ad111160c9cfd2d0124010c096d2d7e868b56cede0d2d1c1b2cfd1d3ced3d139fe8686c706c74363a19f9fb1d7ec33f4b5f9fb3c1a3a79fa5b0cfd7ec73f5fa2c25e2d769e9e86c33f605a49a02be64edaed2d1d78282d215f5a22a5c1a7836856534b4b47383aad01528d1ce151cfe4d7a872cc56f1c2684a4fffbc371d35615969595e6baad097cdba6de1481469b556135715b0834db2cef4b86e1de5bb5070cae43b5cd4712300e3781c4469eba9c2ad78ad4e7ec3486cf1836632e8cfd80ad2cf3242f1259c9413ce7ecb001ab708dc3c6bf482e2d81db9ebf61a1a1a59f42aad16dbd68b742651aed9696bb69834de8d685c2c2c52ed0f31171588a6cb5a95869266547bec378137a5d5502aca83aeafa75190c08b993fe2e18069d1b0d01320fe69d96c35da7b0cf1731136f443586ac8f7a3de0d76da3a5a78049a9ee33d3d2d6ed2fe90431b2d01f51aef1afd06fe26390181038245af33f4f6fc1aed2d89632676cf0690a0e92df26c33b4b4c166940807781b682f0607234346e3adc0f313b8e07fa513af4d8ea53d389ba036bd5fcdea5ec0015f230660d748000),
(143,2723,0x1035d28efafb466beffe6f7739807a826c557af870401dde284f8b9f4b8a1be335d2e289d3e38b259c9c3c7124b9c4e3e3875de936034f47eeb86a0942d1e970d5d1c5584268e2aa107738aa0098f8b5bf063ca8a893e45fbf317cbd1d101bcdc2c9877ecb859be1eb8e169dee2647069e3e2627844c68e98905bfeeb07f6dc2dbf11e22602adf0eb70ef780aeaf03f7e1cb1b84a6150e677bc0775789b5fc47353d7b7c2f5cf61f6be26a2a5e6f13492edd3105e2dd6f8f5bcc4ce94d561a533669ab1e01b8891224056fbc14ea14c668789adbbec309ba01dc19f4a021c2d75e027bde23c2bdda888a8c487a5787d6ef10aaf1044caf0f9dde2134bac1cb85d9aeb00c8286807052df73b3055def11d1e879fc470503b314f49fc0670c12b58f74137db788f0056a4f0f97f3bde239439b38926a6aa5c9073fe2cf1ded671523d43df7cb89f6f380a472033d31ef1a19df8a9c10000),
(192,4596,0xde3c4ff18f39d3113cd366871de1ffb32138aad03408a0a90da1f05e563ef401d29974d3bdaecd1215ccb3bd061b875d5ee698e0b3b9999332e3397666f799677a1c30640cb6c9def2fcfe2288505fee3b6bc9551d4cab74ceaf255a9306e9385495604d892b5e4abf094c0f7a81f75010a97aee982d2808e94bdcade262db141b7c4c30cef43c7c34fcf1af6775da833f879dc8095f10d7c4d15515af8fefe2dbfc6f032353bcf9c63fe7fee2022f3ff019b8f49e1d37061a0ddfafc923995ddc4aee63578776bb987730eee1e1e2e2dcc3c5b95e361e2e1dc39b4e216121350b1c5878d595498b8b878774ecd75ddc3af1ae578866f4e262626361e25c2b461e31d5a6e1741f5b74e3ec107dee96ce1219a4071969e8ec74f6273f934b639fb3d1d91529b4d1d2d8696cc0df3d8e8ea68e8ec875bb765b0d2d8686cf4b61a66435e76d3449e9a5b02fe34b605cf069ebf65a65cca686a68061b6cf4f61b01b3e5b126aeccd165b0d96bb6b9e5cdb65a5b3cf3251b2d110eb6467969866e0d4d76c365a3b2d3d3d8688745b11c54ecb63a2563996bc378611ec0332d799a5a4cf5f3fd005d32f643fb732ff3ffc595e15ab56abb55d3876ad615ab67679d6ed5755bb455f9dddea1ce43fe776e302f047586c2f17b61674d98779878ae361c7458b8eb7056685d5f358bb3a3a3b01ea6db0d9ec33c142d9dcb676cc8ce3b096301289ead881536422d2b4d89b6d8e9e9e85d6392546cdc215a0c53336b518791b3d85092654ec055310372d32cad2054cb44b1173c3dc6cf44ea9d4cfd80000),
(192,3541,0xd261692e69ba65cea06a85d00d0191b250b9a4bc685d8e9ecc1533f13ba7b2bb40956aed5ba8ae0a916ed02a4e1d35d0a50f3e930ba6474c410a6216034b4d8c4b6968ed34c0067b2d1d9e7ec74a96139ec54ae9834471eb5e226b4888e8d9e88095afa5b4acc76ad88982d16318476daed4d0d853cbb0e68632cf16232d967ed75db2d80f983bf3b1bc40610565a855bf6ed5365af03b6b0ad799e5b162367b4ced327a024ad837972fd688fe8b634b9c01e9bc62d973c1b89ffc5c1b098f1788dd44d9a69a89a880e2d505a3a34cd3533157e73440ac030a37ba6a7a31d3f7df364b02fa4f9725bc4f7c7ca14fb7f8e641d3606da399b0fcb1e2ec5ea825da149d10a685b99fb6a6e123a1b8484213127aca6321e2b49c3ede7d3de93c54fc10ef4fa7edf4bbcfc3bd377f9343556b0a1cce69deb9ea7de4efb844292e83e90c9ba4c10cd08d74982781a55f730ef378fb71d97dcc374565e87cb4f1ac24bf7721435f1e6d8864b9b5f69213c51cfa546ebec0ce5a30f4e951beb607e1a3a23a8ee6a775e7f7de92cc9732bf0f257bae68fa4b7504d5b73a1d25b6e12f1cf8fbd43ff9347f5f6e849c631a87060647c85fbec5de04d0fdf4978000),
(112,2152,0x4447cf3dec6de59957de6ef7064f914313e5b789d203d275ff2f7d8ad90240d8f7a6d3f26794131cbc3eea249a9a7789a5aa08521a60d2c6993eae98534d871f7a813de9ba9a7f9a6e925d07d128dbe6a04bcc5c87ef789e49741f509dc7da4d07f4b0f14f051a8c250f6f65bb733edf63fef09125d07d536f8ef37dfb9d2e99425ef4edbe4bac6a6550f3e950aaa8855b5121d2a155510aa85c836cc50b9c4eb8a5df13c3aefcb48264bb55f5d207bca851fe3fc417de61830d83a4d6e9b9d3424cc342ef4eb3e4af9d8a11f7a753f2578ac77ca735072b73c92afbd2840507ea8418ef93ef4eefda797e17c63cbf1f28f2ef76605eb6dd22b686cf7a535fa27f47e7d6d8fe74eb2fe2cba9c88000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part93 : PathN TraceStep 814930 s835.trace s839.trace :=
  path_of_check group93 _ _ _ (by decide +kernel)

def group94 := groupData s839 3 [
(192,5487,0x3d5d0dcffefedef06e0c303224dc1b98e600e32dbbbd67aa351811e5bdbfc581c03c0080b794480f51dc840576549eee60216ccf17344e5bfa631717130c93ddf230ad10f6fa966c51609893d8b1453458a28b0fbbfb4552b3f6f713d145049e7b85310fa7538f2af636564e4e3debb9774a4f35e305dc4c4b9878b878b898b8788527bbf541d3fb8dcefb75c0dfef773bfdeeff7bbedd6fb7dbedeeff75bbd5dfefb7dccef77dbcdf6f89177bb9d5de6aeef7c52a6f799e0733c1dd6ff73cd6f8b3d37a59e5deef379bed5df6f377abbcdff33aa15db7854a85af1eef5771bede704ba36f33bfdeef77c7db3dc6f77fababb93af2de170d37c2033dcef8a35de1821cedcd6f37fb92ec2e2de80acf79bcdeef757785acb75bede6aef43c1696f4d5f2deeff7db9df993b6a97310123c8b7ebbcde802cf57577fbddc6f9a6de52fff2eff73bddff0779bedc17c40bbe0c0b9a11eb6f75799df9a2b17be0a5c003b17d00a59d7bae0f33c02ff01c69d6d5dcef77c2bc9428e2e677dbedfeaeef7459c9be34e141d3c0dd17bc09be6aa46f77c2431bcde9aa65bc2f4011aeec335bb00daf7babb9de6fb577bbf34b120e4ef0217b0342f4a177a277c1bbde16bd377ccf0375bf1369f54140b637dc00420ebc1bcdeeef81bb2f7269be16ce4dc6aeef81be2fbc1bbeddefc6899f0399ddefb577c1f0562c5f9cd0639c5126ff992eec26f37fbd3558dcea9a81ab4976a947a18500f601139b78552f6e01addda7d0f563c651c811e4826f39b53a9b1e0ead61de755bf0879ced3bbdf6f9a63a07d4966a75c7c99e8de6fba43e64ba34ec8f805d49d71f03404bec87bb70b05cb5dec98fe51ea1fc36a4ded8fcd25e70d4a94fd687d8ea73fa3eacf50f14d6c39142b789141219721e2c2a4b394f60a6524559250567ec6f915d81ee77d5acb692799185cc8006d9c5b23113c48c2dd8000),
(192,3740,0x3797c2303423ed48de5bd291babd87b91fde37bbe062870bbdc7ae816ecbdae65ff08489ed5ed6c5f7825ded64bea00bbfc65ed81ccbe7839a198651436513d53c34450722b00deb7e1dc513f08de91bbde31bd79a1adf0825bec2237d76adf765141d00b281ce5b9d52c94e1458cbb184e133ef9ecef099de7b0195adee87affb49a3751ebec5e58ddd57adc8bca9a6fb99eb9bcafc81ebac5ed989eb9eb81d2be1943a4cf4f7065b97ae69262f3202fb869d637dc40d8d48bade856f1a05dcef16e7cdde81fbbc3fb39aab788eccd579de239f70ef87787b17c935fce3c38e997d224210310a1c5e86fa24217903c311d0b7a5210e471dec9bb937b23232722f5ea5b58c54aa54b795cc4c4c4c3bd4b68689b3d5451a932bd4dbcf50d95369cdf8ea873f12f99d99b6779f37e3ea1f1f40907cb77bbef66f9f997f762eaef87cfb8fc38b2f0655dc8bd93919576f63e38b294c2e38b4ea1922d5cf51e77b8bbde6b3fa5e2efd99acfed6e2fc0d45f341a9299192563c1f34ddcacac8293cc8355c8631223a1ab670c9c807d4e4e4e5191a1f0b1d8f1c0fcb8f847cf527fc371c9ecd4a7edf8e4dea53fd97c72af54addd5f3543ab7d83c7c0f192f6fbacff4271911d42f01f17e240eb177717e7e145e6f3660000),
(125,2735,0x32fbdb8a289f679b32033b3b9c7c77191bc09ff4ff191bd0fa750f0caa4775521e9f93157dbf10e443cc8c7fa2f8e0dfcdd1a5e68a8ac39bd16b584e5462b98c6a957f33d79ea0c524c0e4be497a7dc6a53bfc9b43c0d71cc07be449e77853d0f7b3865651eb258cac838e8e38e6e8e394531f7e39a929d3f66a7ef9371ddecd4f9fb738eee2abec8f26f5dbc552c71d7b8cf065eae53ab8cf47c352b033d6fbf37eb21bbd07c3fac879de97b348d7f1de3c17e540cdc2f655dcb3c374e354b1a866dc63de443719a93bd53b7e1f1b9feaff585fdb3cf63da9a8086f15487f8be37027ffa6e36bd9a91fb23f3e2ea47f7c1f83b0dbf1bd59c468d479cc73e4d6943eb14b0a33c947ba961dfe92bea52c300767d62dedb8e809777b8e6f7b72af8ee39bd9dca7f7bf1cd07b4fc7f567a3e1b49f75c8c4a1c9e6f0e20725fdf07b07223d1caabf6f50e0a9dd19f83e590eccd93fa2f8e78000),
(126,2577,0xb8e6c7df640e658781cca83efb2f172bf9e50cf10e9872d7c7a97f8f7ef4c957c7a97f8f7ea992871d72cddf969a88afcb375cb4d25277efd72d1abbca195b962fb4e3c9fa5f8f7bfa278f10f50be5be3a55cb417e5abae3a57e5a0ae5abb8ce85df73fc317fe91e3c77f5b7438eb966efcb4d719fa38e8e890f23aa1bdf577567800f74e3cbfe46f8fc3d73cfdfc9e78a5f211741e5d215e6f5967fc7bc79ef40df2bd8c46b1518c6939550ad66b18ebfa502ff30fe2aba3e61f5557e0462988f355847e0469b144fbeac314a73fafcb5501d9e3f3fd1df2087b07d61e257cad9f21d95605c766ff10adfcb5cbeaf38ed43f13eb20fe37c7f31bae7f027c0bf2d763dfe20e355d0e3567c5246638e2cfe0bf94c6fedca5f50e592af885eff111572c95fe217af888b1557f67f2547db71cdff2efe4acf171cbbfccb9019fb1ff2548000),
(192,3996,0x7f25e3477753c1b83321f87d7981d3f594ade8ed3ddf8c37f93bf23befe30d7a0a43995f7b6dfef78a9f05fef6dafbde2f3e04cef7abfadbf2b29ebb8d17f9c3f2312dce27c487fa27f2287987addd35fe5d2dd501aabcdeae6f354068ebe180af862ef501dfe180af862ef501a3ff407e450ebbe7dc7d43995f0bcdfe184afa92e3271767265d7d497688da87be74f7d1a439fe9943eafaf3a26fcff55eefbbf137917bcfb92ea7baffad0718fbde6bd2807a8574e32cec67b8f99f5d02985e30e0ad454722348cb2757f70d542b7ecb8bb83790f89c50707be37c1f1c227c91ba0f83a291ed8e3842489cf91648e38df2451bcb2136b2cc59638a1104bf31d08a0f89d247091cf2b2d8a32b28f8e294af314cf32966ccd902733911383c8602eb258452446244913336bf163e0f101c8f0f0638406aa5934f4f0f510805c355a45d4612a85257a5ef27a452054a20bb2b334cd87632a15a71a51a81892f9a20dca52bda27c220e226a2cd9ba48472384ae20e135ca394ba65bea80323dd71301c5a248e3a2d882b7bee2b8605adcc3a98384e9f4ab0a504f6091c4294d154e0d6268a4be24d0b39a81d4485a248809448f8247c8f7c0a748c0bc59332d247c531904e0d46ab940ad239b449960e1a20c50bf2630a20b0c8d481cc2c2806ddaf2c849232c341425f02ea147c3e2dfa044c3a278000),
(122,2274,0x2194406942a003d6e7c53ad11bd8b238812a1dd87069f41660913400dc81bb74027074511ad26ccc42052a56d8332e591f0688e198ca759a27b47c5599fcaea003e7feb88e2022c4689e26070550c06deb78b11b602028603f3bdef1649beb78b7ee3d87f54dc18f51ffcaeffaf1ac8bc6fb95703b8fb1028908261151ae8d7009c72871edc9c56fd473418aedd46e997b5e681c7d9599a3e5bad4fdbad1b1918e429910bd717b8d5dc1a10eff9a7337253b13dccadfa7e6827622b6a34fde62beb5da43e10677d7510679fb9d571ba221f3a8c557a418aa8f6411dbd9f34e3de477cdb52a96cb7bbe680fcd47d73c8dc54adedf5433c08b568f7b68b66f1a0e12e16717021dbbb24683d373b192a2d28743195df5d8ce883b8f67cd0000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part94 : PathN TraceStep 2746675 s839.trace s842.trace :=
  path_of_check group94 _ _ _ (by decide +kernel)

def group95 := groupData s842 4 [
(192,4296,0x7d8ffc8d67c0fc5c089ae3dc1860571c4606a809b83730183fe2cf3b9018e062a17253aa4dc28ad30b08ccb9602b46f4681915fc4c985a97088af722330590e17ce05557e5b30d1d1d2f9546cd8ce81ba500b989e892dface90ad200a68678a5b7913b90a42e481ba80eac1fee97613c11c69715d9ff422a8e8ff7025f527960e8903a6858535a2d46e3317459384591ee585a7e65a9612f59eeb214b115845bcf3bf7efeb73f32feb72f3f375b7f05fd6dfcecb39fcfbfaebfadc199a19782fe6602b499b7f3afdf316706660657e7dfd695842d14ccc1809897cb5899d7cd099ac8b314afbec3afeb4b1d72f433306b6feb8b6c9965cb375b9b9f97adbf999e5a4bacd75f2d82165265b38f26b75b83585de04d66717922c715fd76b4b1d305fcbcfd60088cdce34ee0cfd616d135b7f370669cd967df2ebd04715f12bb679221776ccd6ebb30c94666b9e267ae4cbd1cbbe21233b008d72eb75d97add717b2099baed66788bf935dacccd1c9ced66766ebb017801039460d6bc692dfa8b1679b97a37b06681280111bb66179c369669cd2e3217de028da5eb9d9b7f5dac0228f2a05a232f0019f06716f52f68e5e6e0be274b30eb172b7dd0b9816e35d9a20b2c9d1cc2f4800273f59ae00000a35b96732ce0d6335c8bdd85d6868d79f9baecccdd75fcc00f917c9097c5634dfcbd02e0a5f30a977158b60bfaccf1a189e2be5bd7977cbdf1a17cfa14c0b72d617f33414e1a408c974d838000),
(179,3197,0x57c1673be5dda7c9fee3c0ccf4582b6da29a28b052781e241f77ce36adc79c6eb059960dc37a4aa4c0dd1bbf506e0e63f006d3183f2b1b562f6269fc486d0efa3e47f724a0b052c9cd919c04605517f59bc65733c1ff3719162f8469fc0c640e9e3e5ff727d39bc87d8f127a2cc00658d302016fc661660d63199fc68d51a1175f241ab62f146bfac8d4d65f1d8bad27a035127db8d4c3b99709f13dd2b5e7c099b33424ab38cdabed64d59cee8da034fd84366c5f48d3f591b20c05f1c18127458d5bb18303748111b93c2c0389598cefa0b96d66bb5b7ee5cfb71ce49dff4e398650127b80e71b606dc0e6c8bdf9a5f137fe223981a2bdfbddd00b8c968ca5afeb73706cd81cd20cb50d532df723504f3f790d21874a5fc1fc046a58be4b13c01a83b25ff6e80b1628bd01f55015033eb03efdd7a059c3bb6156ad0fb98e1113f8d1c0c33fc11c162f6069f103820be00ea565fe00e1d14828ee71406bd20b94471be339b36be327fd0067dfc3d96b8520058e7f649f41831832fc11dbd4ab596b7f4a3b1f04ffe3c3adcf5bdc8750000),
(142,2566,0xdb5efb6711bb38ec51aa44b7911a3a32b5abcde21ce933eb0f2194ffc4c3c71221463b7d1223e3910c3db8910a5df2a46d475778e3417823b2f2a5eb0eb1cafdb8eafc2f134fd983a41a11f1bfbbf5372663c8576bf8359aed9e5456d37d8f898f58698cbfef8693a76ffab4695ddbc03322660559b08e7c8fed6199abd2bbfbc466ec9fa6addd2f3f4b2471b49fae4f793fe8bd7dbe0e0211bb51131a18a5dcbd4c5f50ebeb79537f423a9d3c1b8757f04e5a20753c2fc68eab17e862189cc3ac1b2be1689feafaf5bbadf700d5e252afbcc2ce778afbcdf30e0121fbb1be2a3ef23798c3ef8de6c2bfc406f417eba777d81be0c65ff4fc0dc90eeaa85f2293e778932e953a246a5caf9ef89363d342b06e351a6319aaf9a663cef9d61fbaa543d61f5f99f6f0ff430fbc7a1311df719e9fc01edd27da7aef3c01a7fd63f0080000),
(192,4863,0x3bc34ac5fe189b0690ef97b7dd4278323e271f43bcf1ed1fe3fc7378e58f37abfc1e7d8efade432432ff14559263056cf71f97cd51b833e296af8a9cf8a58b37eab45fbbe9d87f160a76af8ebdfc583e7216b3f17abeccfdaf77e922a6ba7128a6ab6736baaba2aaca247d2a93a95b30fcf2c78c98d2ca6963c45042b0a4a104963b5e4e36ee3267672632d36c9e9553726a597956f3fa604d4262992d65a495d36e9c42ff928aae40b86a4c7163179c059a859685425b33e183cb712929d0bb87565e152a2b2d05b7b07d56e62f2c220c8d19e02992ab65d5a4d6cbc4f208423d3b88edd45a085c26e1318352d0f3aac352e29a0c194c4a0011a3e875ada0b80858cda4b9c52f1a16e7f8ca46482b59217f836d2b026b916e10bc7bbedbff46e2c7816225019a0446b892dcd70b6ed2dfbaaa3f8bec96fd08bf92fb86698094b10723e4fa3d6d14cf54f6a8aa8b14d364afae9b53d14952859ce9a6c5aa292c4cf6e927f5d0b49850b65af7553d3667aa9a6878e67ad4d8b3498fcb6a72c54b7397014b90e3ae3828137a14d5396b16ab53d92e434b5e9628ae7b02d395aa0b250cf45540d72c5ae5b201722ecd0b8026dc166d4d68b5ea5ad46b865ac7d53d035c8b33183c45cb2176ab6e16a7a847ba34570a692d7d33dab3351517c20a6b695422c0a5adc93d564ba05321c50b74ce5e0842fffa06eca82bcb51aaa51363558ede26ba1a52a4b02596e421670ea633d0548d31582b4d52d8771e7956b497f60b5179b34a6c573d05ac1942f101c22343565c86f1932d5407b115cbbb63ab943281f9a1cff31a5a28cd1cfcb0ac561e5952c16ad004998b5865031c58a42e8000),
(192,3327,0x171cc7b17ec0805e31b0bcda96545ab05e40bbb1604a84fa2cd8602ca8234b0d019a17fba53416b38a926ad82d241c19d01a6c5feab40fc61af97964a6b90bee9b4bd50472b948d34cf5f09e92ffa0781d51e8817241dab25f43673249e1b783dfb1d297fac45af8aec0e3cb18e1b2797b6628080ea2a2904143ed35386ac5d2a9ea7a679cbf5aad91b92f5c417c76a8eeac5f29506d605a9a3d91585da3ffed11b31a3b75182f117aa6a582f44d90bce8aaac7155a71b05ac14456896b27b35d09c12268f6a23d11d8113b2da2f3f40750086c85fea8282c284d6e007b61a1ab57ed19b6b758b45ad526b2b481813c5259ec79963dc35e4f9cbf098c12c5e802105a11d0ec8aa5160b89191778d4b25fe70a4bcc842f0139203bde55b49896a6049f806b494d26d17900437343de0de082ac4539050ad36a94de5c53645eca2ffcf184c4d51b37bc72949fdf7d3cf351025eebda132c87befdf6d627ff6fa006d91f99d603bee1c4f90b4fd789a3e396cf05f2a9339edf519980d8a9f8902cc2697b3728c8a669641dc688ce49488f295c3f4da6e6f956504d9c83387339cfb0000),
(192,3733,0xccb49a5bc42ccf64b9c6ef051389c118ab408193259e5e8e55fbfa06ff660339d60266717f3046dee4a2c251b56892af2e8f3f3acc36d28ccce0de6926742b582fb928a51b32abf755e35dac331199a21086dbfa17f2d1ca2e79ad6682ff936d88d1c86c7ede74d306adf6f6cad0c1957f0127570abe4ca0dab05edc828dc9322ef826037198cbcc372400f960d0ca278421c9c9e6df342e408757ccb0a565997cafa88edfde0c5ab14a97dfb4a24b64868a7335fac15f8cad0311a757dc92c5ea4d5a52314e4ee8216b9338b869999d5e6473aadde84cc3cc8eb3060b285b0665b174697dee3c022295336510a4aa5772fa17c20b71d3a9d214d9c59ae277ff4bd775b999599999593accbcbcbcccacbc8caccbf9195979597997af14e980b475e597959582e9d1c999917f2b2efe465eb2f66640e54a2d979c5977b273726fddc17733286f73adc9c80ccf2c14ce65fba2940593a09900ad3d326617f1adc93007f70ccaeb2682b474c973c8f2ab283946b32425590119cd96566178a0276b08c5e4ba5e6c25dbf917f2ef66877caee0c82f3429f6e850b005822f9658d5e73727304f60b9d68c497be0fa050749595bd9382e9811790005b1f28ad8dcc3dc65df11a32b05317e4df5641a967ac2e0ae5e68000),
(192,3464,0xc2002acb159b6417f9a0bace497ad10ab99142575b216af4655f038618d8bcc057a7651372ef6b00b9639bdba3332892b24314c8716460cac82ed17332306589639e18c9c11722f8c1d902a2e5c5183202c1261b8b22f33acbd96e9958fd262405e0091af2be5d86c02a0bc98315ceee617aa6389fa82567d521772dcb1274af2ad1fd65e4c3b2f30bdf86e9cdbd92231a75b925694bf301c11f4c07057ef49327010361eda104eaf9d8bd433babc0406e2d3965ffc26905ec0d3a3ca99a74656519ecb976e617fd9969bb7ee8564fe396f1797542f4e16e675ec96f0a528b0486821ad16ccf749985794654e477c457d2f92a5dc1979035863572cb2f01504d16803cf5bb23017fe1a65b637a7c81a17d662030e4bdb0692ae9058cf53a0bccfe336b7cdb179408c7e31e562916fb7c11ebc62a383191d94bc9ab0c86511e8101c45e5a869708cb83bb3bb80bf2841c35b2328bc50e1ac5e99102c89d8d50d9d0311a59c3c6d8e5c9503c9d66565915550aa2ae940de1b9004317ee97f3ff8885ee59b8d82edf0dd1f6501de3ea93bab72eb7f28dd2d65392ec97b43a9e2acc6c584a46d0d299cdc7cca388fb43f29a48000),
(192,3025,0x4d1af58beb841b80282be3dd2d610f22864a917e40b50d41eb1e792d15e7be52fc0c40c6bdf0c1471c4c744dd7db06dacb15d5903eaed2f38899582f63e61aa87b222d660ad396c2ca63096603b0440a371cbda958c82059d12a7fb78c3bf0b49f39fccc4d9cf91685f89454d1c935d4fd9f1e05986e078a211425740858375105cf6b4dfd6e75e2cd4c510f894b294ba242c95cc0c37f0043bf7e6f950e56613bef5b9d6975b52e60803846baf1aa1a456c36491a6feb6f3d8ac2a9cfbd7ebbcd96913b6826eea22acfbfa741d0a9fc018b30ee57dd0d82d0a094485b51172598fdd28af9e012f6315964ee06c0e7ae512e72b3f5c0f257cf661002af6612d6eca219a55780413b2158288d4171c164eb07c195aa232a4da82759a378c338202434f6a301cdfbfb4daac12c54ca202ce10cb28244a6a62b095ec88512048635dad25de165c18acc0da006a415088e89119fac230d6b4f00811228cac790b81b4d9bc7e34335a495b551a3cf3ef602ec1ac23096dff085e4c9320000),
(192,3202,0x6c0d5b3008abc9141b8f9dd68fbd1acbc414d48789bbb9215b36f65e5107d6c8d75ecbbcaae72b5d8e4cdc7e68bf9643bde771391acbda2798b288a21ea89dcacd26376cbbf7b1c9dfbce92bb72e5b174ab90df24bb24f56be5bb425c4503f3c7cdcbcbc9d69ac89c9cbcd264869925c742c3d73c9762a6796386f3c160973ce55ecb115b5fbd7af9a805d25d8b58f616c8b68b7b586c424d2979c0513766367970c8baf220cb8264a3a45ac72ee20b312ee260c9497724722f8e6119e4995d89eb983354a4f6432df6b073a25946c1117b2466f3965ad32b9eb33720bc229415373d00ce8316bc5139c80e30d0600ae8c3adadcabd7d9de6f5dd072348f7e044196d6b1f19a688afa85c9b21cb7372db3b197daeebb26e895ba13c26438fe10ab625b28385b9ef4d04fcea1605fc0375b273332f0a4c96f90a0d2524ecf6888ccd613608e85584c30c598730d0a71f5b94376b6665ded6934c598e5a905eddea6f67772c858e4458d8cd94e6f5ecd361c4a4dc46842460683a459a10e7eec264e6e5015c5dd6bdc71ecfeb20922150c0000),
(178,2865,0x25da32e5ea1e54668e728328575a889a1d1f1188b99c3785924ff01fa4e35ac56ba5aa83428d92d0feb179955265e9a3992900580d258444c0565397ddb2b3aee48fcc2ecbff5b9727761ca35998fcc30e5e2b368001b43dabe370bd204e6002b469b05fc5ccbdbf2108420c57ea5e90aa6ddb25fa00e000d20bfd4420f2ae8d118fac0997fb9b1a0958caa1728d6b2ed2a9dacbf79a5ebd54711281990afe9fb21b7eeeb71dd0a675a5fea238be28c6a6f65e6b85a6ef885acaedfcdc7ca1f2eb87a1e1ed3d52dd3393e598824105b936290b99a17b50b9a54109055ec5cda5e1931094bf39dc216730bbe0a72bc5e20d4a05c7d4413a82f9a4f41c9e1659af62d3dce1661b7a8dd6a7a2433466648b45e8776cc2eb543faf121997d311f1b0c17d80d2b29ee38e81667dc9b0d9ee336f174b248535fb0341b3267accdc9bc5d989a42651e4b1bc082d7174be188a9982493a246e510f2fdbe30e64bfc8769488e4dffb55ac0000),
(192,3846,0x19b5ed73dd5f7f24b9267f7ffd7c754feffeca144d44d5f7ff40657e30c8cebf5faea0b2729b3fb8b2cc4c198fe60cd5cbc7abf258f0f2f145087e4b1d1cbc47e4b17cbc59164adfcb2f24a081bed78b312ffbff93945c9081661e8203f7ff0f6cddfe7e9f3f32fe7eb0b4d330a942a9306b759833f35fdd5466966639799fb8e636e823cafeee5e4ae4e49cbcdc15f3f69f7952c0d32397904adf2f21f7b84a5fccd9faeaedd6a60cb3e6f94f6aa092acee6f9fab7f2f06af9fab572f1bf94cdaef62f3e698e5e382efaae8f9fb1fb4b4108f5f38059fdc15f2f1ace13caf9fb0d26c5ef4263f9416d7f06b736fcbc905015204e3d77b8f9fbd7360719651682675f9790f4b3bf9fb23c9b2bda436cad1cccc02503012b8f760025bcc9a6b0d5eff3f734e55f6b6868d3e3cd49e9a1b3f5b2c167be5c2dbf53adcacccacbbd7b5856bf2c75af5ecacbafbd0e31f2df245465e69785b581f2456579bacbd93ab9708e48aaf5a51eb400a4e48c5963737f7442c90c8f9642dadc6ccbd8f80dd651c8165c9eb955981d232f24e833472316392302e4656657b0f03cd8b9e5d6005afbb9c45a7235b8e6831c91e0173edd2f5ed6e406212d5961306b0ecb2efc92319b92662b924b94afa65175c9999059a9965d053195975c924b93ab9244b8bf2488000),
(192,3521,0x57d848424160c2b65eb0b303e1c920f94757ea0774655e2f16b0d2df233679578bc2a668afe58f998e5fdc79357596e6fe4eb0569655c333dd74b31f2ee494c828afeb09e2cbcb2f9c133327599392724b2d619001d966e496b1460c7c7b737b372cf6b08cdd6403e656f5ed1c92fb4bd21a66e4eb0bb265988d41472d65fbb99786aa7b4c06b057c7b59a2fde3b0e536d6b7b2ef6417348dcc07a3925ce682fb46a905fc84b1650d9564be49886e61f7ad4e617e215e3926135fc8382c02c4b2038ac76fbf1adc91262fd2bfc3daf9260f8e56ff745b7ad326b34b9942fcc5c9edb59cbcdca6f58724c030c7f21a20ce832c5dbf5f79645ed6d72020e69631af7b7ba62641cb7c906c4b5867b5ddcbd664e516070acb5dd661c9e437a7f01f1ddc05fd045977b32f65e50a5f164e7635e2bc85b84c91830dc33bf74bc8a28ed8fbea0041020d8269ff242f82699208e3189fa010746e3886c795ec6d617fcb37826e5e3d885e54ea9cd2f0e272be315ce49e6fde24adfe018e6ad3deb131eed68cbba7bb59fb800f76aac81ee442d24b41b054bad6af9f00a90167bb4e31f35fbb4e32af1eed37f3ec57c41392216b103118cb20e5801ac8000),
(192,3644,0x6bff74c8cd2fccaa386c7bb4ce77eed33ef9db217e318f76a0b01320af76a03241c643aeaf76ac1710813b17f86a57bb51eac61b4c60bd5bf6b4b78e3dbde09a4315b32f17ff87a0af76a911d9fa735d665e48aae7bf5cb2fa2d39e36082d807af9778207f1b0bc53e4e873aecb33585888fdda8613fcbecd79a1f635d2117495b42f901d79291eeaa96debc660817397972fc9e30c0af80571fcec9966686b337437fedfceaa3ceafde22d1479ea7ef11147992d14f151e0a2dba3c46baf05f3628598e8f4b5be6fd9e73dffa19e4b510a3ca793323559d6675f33b5f35b8e15668932d686b2090a2d81b9f4a0b9f0e3f35cdb34ad214788cfd6ba3c5e8b8e8f1a3f835d66b8aee3fe0d770bdbff835e0bff09cebfc2f5e9d1f9679a52cddf47e34797d235cdd693f9bff391b5727dc043e060345b3ea693efdeafe7226c378e8fb05f18d8bc01e8a3e69bf7b3efe6953abe6c68bf82ff536bf70d63ea6c7ef418c178517a5fb8081e20bf38280bbad6eafa9b7551fa77e99e519ede075b7b31be7d4981c4fc94cd2566476ba0f83e9cc622f607318d2579737272b31c81aa8ca4c62be5f935a9539b302d984aa4c1c80c39c9bd6c98cc63eb098cc5ecc263245e1319244b898c0000),
(192,3141,0x3aa341098c2cd2538e7ab3ca4bc4c5ed9a5feeae7f9be62a1749d02d656d046c02f4c03edf316b6516126898b2cc730636288cccd33ab2dc940433a06118ce63317ef6a98cd7e3ceb71d4b35d0917b5bfcd00b28d93a332f0673e13435ce606bcd4bf939659c9898babf42c019bd81ca2fb584d71145c71fac3e1205f28a21e263ab8d798e8268d980fcce71cc764bfd15d0fdcc70f7c388a2d7dff5e0f01a636b2fe46b0be0b0c886ca65b917cf625e054368f745c34c356263e629ad9d5318592dd5009bcc60014e6646b45d8daf1c9c965039dac2b2c068dd1661139898c2bcda862632e462b8e1a6c5e8d1018ee8820e237127f05bef98dc64658c15cf8498c9bbae5ac2f1aa84c6dd1846656c8cac192d3c7f2d63fbc8d65bbf590d9dacb73a37b06e451217891672636afbd98898db69eb2dee16b59531d8d664931d5ed462ba263caf1b823fcaa43de9f3d6acd37ed0118d72a73597469985e704d9660f23798e8fe6762f37ba63a0ae0964c7aff372a5bef7039efbdc07f3e6dee002811d6b31bdc9819688000),
(192,3469,0x7b482d6637b913f6b179709bb7b92ba6e287e27c108b1efbdc60bdd021e8dee2fe063c6f716fd13e84d31bdc72957585fac5f48c6d1bdc55e06ac63eb5d00e2f66eadee0fe048b173e990fe8be5aca8139f2ce57421d5bdb4dece2ec11acbbef6d0fcbb76d4ab7b6991e05c92f70e42f50f561b3a51ea92a82f126c76686b7b68f2dbb7b62cb0d17dedab2dbd64dfc8c9bef6d748290980473ac2f455f09037f0698161778ff05f14725f6f87e69c83c0e8a5dafe83fc60ccf5bfd4bc3e284bec30b01a2eb6c32b5d7fce3fd4d86a359831b0d0db3bbfd0813ae2fdfbec3eaffa5fd4bd84cc300ed0eabc0d5b0fbd595f7bf7d6b4c4ddfc20dbbf955bb9b0f0a99df35d5ef1c57dc8ea73f2f3f9bf84223f41ecfe8458b9eefdc3fe6d882bf70fcd884341b101140b0763f84277ec3bcdfc2175fd04f7df1fd5d879ec00b58e678e556e75eaf54cf62f666381e3a2929dd43796b31af6b089a92cddf33dbd153133db641587dea570ca43245ecba966b99d19038de62670cd5799b9b39417404d13c53387b467a7338cb2cbd604e94ce2d8e5feabc73377b50099af0a4bf566eea9448702fefde67cd3361358f4004d899b0000),
(164,2804,0x3fc0ed18f81f7ae6e99abdac39a66ac580323703add08d31cce232b20e1349c24d3965e4ba9336b6b0a340267ba71b150692454202734b91ba6775ba93daaf54cf235993d599e497de607d92997a533cae3bbaa67841b01484705e55e5ab6b037b388ae899f3e1aba3c2c6c5ed026899f0b23497a533f201029f34cfe0be21b50b9410a8ea9a0879a9a0c67638e047abdf3406e56f33f5dbd4cf89b02c90a565f4a67e10f1ccf811efbc4d8724e66bbd52b6e75789a0133f4bcf33f5ac166dd33e241b799eb818d133e1cf8c5f74cfb56f92739fb17bc347f416a50f33e55538f7c93a2a36354e1037cfec6a8fd83e3477add1be51ed6ab307cdbf8261be4e4bba5216cfe4721add6f94185a6bf10ff5bbe502e276adf22e83ab2bc5be46c5ffe4d60f297df224290b3df7c858bcdaa68df20af113c32cc6f90578d75f537c830c06db8df1e34fe6df1e0c79fa6c4746bcbf878c398dfef6ea7ffdabbf3620000),
(192,3818,0x7cd850d7d7cd8900fb5fe04e582b97c7dd7fc4e31997fd7ff89c64a84f6dfe270d5cbda7f89c52f81fe483eb7fc20bddff138999eb7f5bc3edffc4e5259e9d2e5e46865adfbaff138be5e33970a7e9f5b97cfc8fd8e56a7c902fe420d9c902f967f9b92072bd964ab5c9d0feeb33d50c7478b91febf607777240d7a83166845a3920565045d6e4818c7d69cbcdcfefbd9254e9723f57bef400f7391f9fc25bbf91fa35b7b1c8fdabe730128f61c8fd0995facf23fd7b597b7c9001f27c886fa7c8fdabe2130f311a7a7c8fefe213ee723fbe4a2f63c8feb5ace7f92e47f0c7e6e47f8bd7b57c421cdeed12259c38c17e02678db60fe87b88affb1a01d8d4e6c37246e6b2ddd3f8c6416a0d39bdd9e7df4210e3dda0fdb1021747bb42b2f7f7687db7c4131f313abf1053f7696ff882b57bb4dfc083d7f769c97c873f882b2c82fea89dbf88284e5afe72dd65e1fc69867fa67fcd6baa8cb5f47a5fe828710937afe412fba1c3aa5f8e7c7897ee8fbbd95eddf4166a9802bc413c5ebce4d0b9a27c352fe8ccbc4f856b1cfcbd8cbfdcf937cbfdd1e78e5fee84cf64315e4bf812ffaf9c53c09803db83ab300578fbc50d70f4a606b1fbfef837b747da7be0cdd9cfbea52f6a6066bf7ef2607abe7118bd99df982acb66af8c982783f0ec0000),
(141,3014,0x1ec66075bd62c5df9af37ce1ff75f0ec6edeb1bfe715cb585df2a737ce2a6eb89a1efe1fe1d81684deb7c3acf7abd8bd7bd3bbf0eb58bdfbd067ab398abbf7ac3a45c802e1deac516a3f778c7ff847dfcd01aacc06397345fbff7ffeb117b04f37f8a57fab36093e64749eebfeb14b7fe75baccbf14ca1c67b9f55fe83fd932a700dd99959026a4bc36132c73cffb89962ca2339275be702d532cbecd2e8a1a265d5b0ef34cbf47ce0b532ff03e705fc2997fc7fce0bf90996febdf38346b6f7b2f9c1bbb32ef8ff0850b5f2bf9c17c1f08528c8bfc57f67394c7f6739ff9ddf262149fdb87f973d0ff4bffbdb366c135c76744c8166b9c7f4a644ff8d79cc8cecef54a23d513737c673b5325d5ff1aa2cbee7d056f617497f3d59c477bfe7aa3f2b26a990f5be828eef9e9bc0fa0a3daf9ea3bb320f03cf51fbd66415484781321fc2f3d4397ffedef3d458bff1c9f09e7a87fd9e7c7f80c94d7a31e96949fd37d34c518ca324792f69b38ee21f85ff8f2efb05ff9e3ff1e60000),
(107,2327,0x2b609aa35eafd7eee741c7fafe2f31e739be97263b9e375b931d65377bde98eb828f74e4c60186abd4f3e37dff26375bcf8cf931b579f1bf25c98cf6f9fb6e4c6fd179f08e4c6ff33f9f08fe5a049f22f3e11478cbf678c307dfffc7e0e8e5ff1afff014de8df5fec2f59bbff5f3f5a618e745b3934dc8b3a5fafa5cd7b54c3d64b9e63988f83fafb77f26bb9e8feabc9af7d93aa62ddff3d512234dee7f357bf062597fbdbcf54e629f1be7aa7315fd379ea9f26c7ec4f3d458bdb3d7ade7a8ccbe0bdb7b2f9bcf4c51897838e3b6fce6092b8ede9fe7be9a79679f1f3327fa5fff92df9f61b36045f34d8131fafaf47ebfcd5fafc1cdab7f275acb7b0374a6863d8eea969ce93bb343741e2687fca3f5fa3d7c2bdf69fafd1ee29fa9f276fed1f3e60000),
(96,2256,0x3e4effe98f3e61b05afb3a360bd9b062fe479da31e7695e46bff1cee3fedb5664ffebf40db7ffc73c99f71ff4539ec85fd01ff453efb20fc9bfe8a71f484c5fcbd5f463ba3cfe6fe8c8e97f4a15822ffd285fdfff463bf4007e43e8c7fe33e8007f463fddfa003fae7e8c7f83f4001b0cafc1b3e6cad1ff5fa226a4ffafd0fe06d560ef2e89a8bf79721f03ff575fdff6277290fe97ffafee6c1f3f4badd66ae54470f7dbfa431cdd3d39a2d7f64e7c0fa43357fc8426c57bffe420f6ff4875ffe424ee4d23c0f41bb6c1fadfa0dff6772a75787afec3fa4495f0bbf81f4897b5f0f536064bcde1e97ffc85fcdff692783faefa89a79e04be4cef21846dfbc853ebbc861edaef214df4ffed2613c48bf83e5dff693bfa73fee448000),
(39,1006,0x6c2f3f43add657d262e113bbf4992caee78f75ffe437ff39fd269e17fc877fd75e846fd3fd269f1fe84436125faf8ffe88371ffdeb972ac5ad2559cdffa1abddffbd77fe7affd0cfe7ffbd793f27adcdd5f49bb99f7b1fa4e1ce8bd77d270e823fa7fa4e6bd02ffd7bf49c2ccaf40bffa0fe936f6de817ccbd945e1fc698000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem part95 : PathN TraceStep 3016775 s842.trace s846.trace :=
  path_of_check group95 _ _ _ (by decide +kernel)


set_option maxRecDepth 16384 in
theorem certified : GreedyDecimal.seq 91066148 = 273198744 := by
  have path : PathN TraceStep 91066148 s0.trace s846.trace := (path_append (path_append (path_append (path_append (path_append (path_append part0 (path_append part1 part2)) (path_append part3 (path_append part4 part5))) (path_append (path_append part6 (path_append part7 part8)) (path_append part9 (path_append part10 part11)))) (path_append (path_append (path_append part12 (path_append part13 part14)) (path_append part15 (path_append part16 part17))) (path_append (path_append part18 (path_append part19 part20)) (path_append part21 (path_append part22 part23))))) (path_append (path_append (path_append (path_append part24 (path_append part25 part26)) (path_append part27 (path_append part28 part29))) (path_append (path_append part30 (path_append part31 part32)) (path_append part33 (path_append part34 part35)))) (path_append (path_append (path_append part36 (path_append part37 part38)) (path_append part39 (path_append part40 part41))) (path_append (path_append part42 (path_append part43 part44)) (path_append part45 (path_append part46 part47)))))) (path_append (path_append (path_append (path_append (path_append part48 (path_append part49 part50)) (path_append part51 (path_append part52 part53))) (path_append (path_append part54 (path_append part55 part56)) (path_append part57 (path_append part58 part59)))) (path_append (path_append (path_append part60 (path_append part61 part62)) (path_append part63 (path_append part64 part65))) (path_append (path_append part66 (path_append part67 part68)) (path_append part69 (path_append part70 part71))))) (path_append (path_append (path_append (path_append part72 (path_append part73 part74)) (path_append part75 (path_append part76 part77))) (path_append (path_append part78 (path_append part79 part80)) (path_append part81 (path_append part82 part83)))) (path_append (path_append (path_append part84 (path_append part85 part86)) (path_append part87 (path_append part88 part89))) (path_append (path_append part90 (path_append part91 part92)) (path_append part93 (path_append part94 part95)))))))
  have start : s0.trace = beginState := by
    unfold SmallState.trace beginState
    congr
    funext k
    by_cases h : k<9
    · simpa [dueAt,h] using (by decide : ∀ i : Fin 9, s0.pending i = 1) ⟨k,h⟩
    · simp [dueAt,h]
  rw [start] at path
  have listed : ∀ d, 0 < s846.trace.frontier d → (d,s846.trace.frontier d) ∈ finalEntries := by
    intro d hd
    by_cases h : d ∈ s846.fronts.map Prod.fst
    · exact (by decide +kernel : ∀ d∈s846.fronts.map Prod.fst, (d,s846.trace.frontier d) ∈ finalEntries) d h
    · exact (hd.ne' (lookup_absent _ _ h)).elim
  exact endpoint_of_path path (by decide) listed le_rfl

end GreedyWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362623.main) :=
  GreedyDecimal.disproof_of_evaluation GreedyWitness.certified
