import OMAStatements.S_oeis_a146123

namespace A146123Research
open OMA.S_oeis_a146123

private abbrev window (n r c k : ℕ) :=
  Finset.univ.filter (fun p : Fin n × Fin n =>
    r ≤ p.1.val ∧ p.1.val < r + k ∧ c ≤ p.2.val ∧ p.2.val < c + k)

private lemma common_interval {u v n k : ℕ} (hu : u < n) (hv : v < n)
    (huv : u ≤ v + 1) (hvu : v ≤ u + 1) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ r, r + k ≤ n ∧ r ≤ u ∧ u < r + k ∧ r ≤ v ∧ v < r + k := by
  exact ⟨min (min u v) (n-k), by omega⟩

/-- Every admissible board is binary. Two equal adjacent entries occur together in
a block of sum four, so the only squares they can take are zero and one. -/
theorem binary {n : ℕ} (hn : 5 ≤ n) (x : Fin n → Fin n → ℕ)
    (hs : ∀ i j, IsSquare (x i j)) (hb : BlockSums (n-3) 4 x)
    (he : ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2)
    (p : Fin n × Fin n) : x p.1 p.2 = 0 ∨ x p.1 p.2 = 1 := by
  obtain ⟨q, hadj, hsame⟩ := he p
  have hcoords : p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1 ∧
      p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1 := by
    rcases hadj with ⟨e,h|h⟩ | ⟨e,h|h⟩ <;> rw [e] <;> omega
  have hpq : p ≠ q := by
    rintro rfl
    rcases hadj with ⟨_, h|h⟩ | ⟨_, h|h⟩ <;> omega
  obtain ⟨r,hr,hrp,hpr,hrq,hqr⟩ := common_interval p.1.isLt q.1.isLt
    hcoords.1 hcoords.2.1 (k := n-3) (by omega) (by omega)
  obtain ⟨c,hc,hcp,hpc,hcq,hqc⟩ := common_interval p.2.isLt q.2.isLt
    hcoords.2.2.1 hcoords.2.2.2 (k := n-3) (by omega) (by omega)
  have hp : p ∈ window n r c (n-3) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrp,hpr,hcp,hpc⟩
  have hq : q ∈ window n r c (n-3) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrq,hqr,hcq,hqc⟩
  have sub : ({p,q} : Finset _) ⊆ window n r c (n-3) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hp
    · exact hq
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : Fin n × Fin n => x t.1 t.2)
    sub (fun _ _ _ => Nat.zero_le _)
  change (∑ t ∈ ({p,q} : Finset _), x t.1 t.2) ≤ _ at bound
  rw [hb r c hr hc] at bound
  simp [hpq, hsame] at bound
  obtain ⟨a,ha⟩ := hs p.1 p.2
  by_cases h : a ≤ 1
  · interval_cases a <;> simp_all
  · have hh : 2*2 ≤ a*a := Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma four_cells (r c : Fin 4) : (window 5 r c 2).card = 4 := by
  revert r c
  decide

private lemma has_neighbor (p : Fin 5 × Fin 5) : ∃ q, Adj p q := by
  revert p
  unfold Adj
  decide

/-- The unique admissible five-by-five board consists entirely of ones. -/
theorem first_term : a 5 = 1 := by
  let B := {x : Fin 5 → Fin 5 → ℕ // (∀ i j, IsSquare (x i j)) ∧ BlockSums 2 4 x ∧
    ∀ p : Fin 5 × Fin 5, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2}
  have one_blocks : BlockSums (n := 5) 2 4 (fun _ _ => 1) := by
    intro r c hr hc
    simpa using four_cells ⟨r,by omega⟩ ⟨c,by omega⟩
  let oneBoard : B := ⟨fun _ _ => 1, (fun _ _ => ⟨1,rfl⟩), one_blocks, fun p => by
    obtain ⟨q,hq⟩ := has_neighbor p
    exact ⟨q,hq,rfl⟩⟩
  have unique (z : B) : z = oneBoard := by
    apply Subtype.ext
    funext i j
    change z.val i j = 1
    let r := min i.val 3
    let c := min j.val 3
    have hr : r + 2 ≤ 5 := by dsimp [r]; omega
    have hc : c + 2 ≤ 5 := by dsimp [c]; omega
    have hp : (i,j) ∈ window 5 r c 2 := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [r,c]
      omega
    have bits := binary (n := 5) (by decide) z.val z.property.1 z.property.2.1 z.property.2.2
    rcases bits (i,j) with zero | one
    · have lt := Finset.sum_lt_sum (s := window 5 r c 2)
          (f := fun p => z.val p.1 p.2) (g := fun _ => 1)
          (fun p _ => by rcases bits p with h|h <;> omega)
          ⟨(i,j),hp,by simp [zero]⟩
      have total := z.property.2.1 r c hr hc
      change (∑ p ∈ window 5 r c 2, z.val p.1 p.2) = 4 at total
      rw [total] at lt
      simp [four_cells (⟨r,by omega⟩ : Fin 4) (⟨c,by omega⟩ : Fin 4)] at lt
    · exact one
  let : Nonempty B := ⟨oneBoard⟩
  let : Subsingleton B := ⟨fun x y => (unique x).trans (unique y).symm⟩
  exact Nat.card_unique (α := B)

#print axioms binary
#print axioms first_term
end A146123Research
