import OMAStatements.S_oeis_a282166

-- Credit: @RoaringRagnar
-- Every directed adjacent pair occurs at most once. Relative to a per-pair
-- cost of 17, their total saving is at most 616, regardless of word length.

open OMA.S_oeis_a282166

namespace TrailBound

def saving (b : ℕ) (p : ℕ × ℕ) : ℕ :=
  if 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2 then b - (p.1 + p.2) else 0

def capacity (b : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range b) ×ˢ (Finset.range b), saving b p

theorem total_saving (b : ℕ) (es : List (ℕ × ℕ)) (hn : es.Nodup) :
    (es.map (saving b)).sum ≤ capacity b := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_le_sum_of_ne_zero
  intro p _ hp
  unfold saving at hp
  split at hp
  · simp only [Finset.mem_product, Finset.mem_range]
    constructor <;> omega
  · contradiction

theorem walk_bound (b x : ℕ) (xs : List ℕ) (hv : valid (x :: xs)) :
    b * xs.length + x + 1 ≤ 2*(x :: xs).sum + ((pairs (x :: xs)).map (saving b)).sum := by
  induction xs generalizing x with
  | nil =>
    have hx := hv.1 x List.mem_cons_self
    simp [pairs]
    omega
  | cons y ys ih =>
    have hx := hv.1 x List.mem_cons_self
    have hy := hv.1 y (List.mem_cons_of_mem _ List.mem_cons_self)
    have he : pairs (x :: y :: ys) = (x,y) :: pairs (y :: ys) := rfl
    obtain ⟨hp, hn, hd⟩ := hv
    rw [he] at hn hd
    have hxy := hn (x,y) List.mem_cons_self
    have vt : valid (y :: ys) :=
      ⟨fun z hz => hp z (List.mem_cons_of_mem _ hz),
       fun p h => hn p (List.mem_cons_of_mem _ h), (List.nodup_cons.mp hd).2⟩
    have h := ih y vt
    simp only [he, List.length_cons, List.sum_cons, List.map_cons, Nat.mul_succ]
    simp only [List.sum_cons] at h
    have hs : saving b (x,y) = b-(x+y) := by simp [saving, hx, hy, hxy]
    rw [hs]
    omega

theorem lower_bound (b : ℕ) (x : ℕ) (xs : List ℕ) (hv : valid (x :: xs)) :
    b * xs.length + 2 ≤ 2 * (x :: xs).sum + capacity b := by
  have h := walk_bound b x xs hv
  have hcap := total_saving b _ hv.2.2
  have hx := hv.1 x List.mem_cons_self
  omega

set_option maxRecDepth 10000 in
theorem length127 (w : List ℕ) (hv : valid w) (hl : w.length = 127) : 764 ≤ w.sum := by
  cases w with
  | nil => simp at hl
  | cons x xs =>
    have h := lower_bound 17 x xs hv
    have hcap : capacity 17 = 616 := by decide
    simp only [List.length_cons] at hl
    rw [hcap, show xs.length = 126 by omega] at h
    omega

/-- Visit each neighbor v of 1 in turn. At v, traverse the selected edges
to larger neighbors in both directions, then return to 1. -/
private def attainingWord : List ℕ :=
  1 :: (List.range 15).flatMap fun i =>
    let v := i + 2
    let neighbors := (List.range 17).filter fun w =>
      v < w && (v + w < 17 || (v + w == 17 && v ≤ 7))
    v :: neighbors.flatMap (fun w => [w,v]) ++ [1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem minimum127 : IsLeast (sums 127) 764 := by
  constructor
  · refine ⟨attainingWord, by decide, ?_, ?_⟩
    · unfold valid
      decide
    · exact_mod_cast (show attainingWord.sum = 764 by decide)
  · rintro s ⟨w, hw, hv, rfl⟩
    exact_mod_cast length127 w hv hw

end TrailBound


private theorem cutoff127 : IsGreatest {t : ℕ | threshold t ≤ 127} 14 := by
  constructor
  · norm_num [threshold]
  · intro t ht
    change threshold t ≤ 127 at ht
    by_contra! h
    have hl : (15 : ℚ) ≤ t := by exact_mod_cast h
    have hsign : (-1 : ℚ) ≤ (-1 : ℚ)^t := by
      rcases neg_one_pow_eq_or ℚ t with h | h <;> norm_num [h]
    unfold threshold at ht
    nlinarith [sq_nonneg ((t : ℚ) - 15)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282166.main) := by
  intro conjecture
  have claimed := conjecture 127 (by decide) 14 (by simpa using cutoff127)
  have bound := TrailBound.minimum127.2 claimed.1
  norm_num [prediction] at bound
