import Mathlib

namespace A146123Compression

abbrev Point (n : ℕ) := Fin n × Fin n

def border (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < 3 ∨ n-3 ≤ i.val

def retainedRows {n : ℕ} (s : Finset (Point n)) := border n ∪ s.image Prod.fst
def retainedCols {n : ℕ} (s : Finset (Point n)) := border n ∪ s.image Prod.snd

/-- Reinsert omitted rows and columns, preserving the order of all retained lines. -/
def axes {n : ℕ} (A B : Finset (Fin n)) :
    (Fin A.card × Fin B.card) ↪ Point n :=
  (A.orderEmbOfFin rfl).toEmbedding.prodMap (B.orderEmbOfFin rfl).toEmbedding

noncomputable def compress {n : ℕ} (s : Finset (Point n)) :
    Finset (Fin (retainedRows s).card × Fin (retainedCols s).card) :=
  let f := axes (retainedRows s) (retainedCols s)
  s.preimage f f.injective.injOn

/-- Reinserting the empty lines recovers the exact original board. -/
theorem expand_compress {n : ℕ} (s : Finset (Point n)) :
    (compress s).map (axes (retainedRows s) (retainedCols s)) = s := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_preimage (hf := (axes (retainedRows s) (retainedCols s)).injective.injOn)).mp hu
  · intro hp
    have hr : p.1 ∈ retainedRows s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have hc : p.2 ∈ retainedCols s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    let i := ((retainedRows s).orderIsoOfFin rfl).symm ⟨p.1,hr⟩
    let j := ((retainedCols s).orderIsoOfFin rfl).symm ⟨p.2,hc⟩
    have e : axes (retainedRows s) (retainedCols s) (i,j) = p := by
      apply Prod.ext
      · exact congrArg Subtype.val (((retainedRows s).orderIsoOfFin rfl).apply_symm_apply ⟨p.1,hr⟩)
      · exact congrArg Subtype.val (((retainedCols s).orderIsoOfFin rfl).apply_symm_apply ⟨p.2,hc⟩)
    exact Finset.mem_map.mpr ⟨(i,j),(Finset.mem_preimage (hf := (axes (retainedRows s) (retainedCols s)).injective.injOn)).mpr (e ▸ hp),e⟩

/-- Each representation retains exactly the border and the nonempty lines.
This condition prevents the same board from being counted under two shapes. -/
def Codes {n : ℕ} (P : Finset (Point n) → Prop) :=
  (A : Finset (Fin n)) × (B : Finset (Fin n)) ×
    {m : Finset (Fin A.card × Fin B.card) //
      retainedRows (m.map (axes A B)) = A ∧ retainedCols (m.map (axes A B)) = B ∧
      P (m.map (axes A B))}

def expand {n : ℕ} {P : Finset (Point n) → Prop} (code : Codes P) : {s // P s} :=
  ⟨code.2.2.val.map (axes code.1 code.2.1), code.2.2.property.2.2⟩

theorem expand_bijective {n : ℕ} (P : Finset (Point n) → Prop) :
    Function.Bijective (expand (P := P)) := by
  constructor
  · rintro ⟨A,B,m,hm⟩ ⟨A',B',m',hm'⟩ eq
    have boards : m.map (axes A B) = m'.map (axes A' B') := congrArg Subtype.val eq
    obtain rfl : A = A' := hm.1.symm.trans ((congrArg retainedRows boards).trans hm'.1)
    obtain rfl : B = B' := hm.2.1.symm.trans ((congrArg retainedCols boards).trans hm'.2.1)
    obtain rfl : m = m' := Finset.map_injective _ boards
    rfl
  · rintro ⟨s,hs⟩
    let A := retainedRows s
    let B := retainedCols s
    have h : (compress s).map (axes A B) = s := expand_compress s
    refine ⟨⟨A,B,compress s, ?_, ?_, ?_⟩, Subtype.ext h⟩
    · rw [h]
    · rw [h]
    · rwa [h]

theorem count_codes {n : ℕ} (P : Finset (Point n) → Prop) :
    Nat.card {s // P s} = Nat.card (Codes P) :=
  (Nat.card_congr (Equiv.ofBijective _ (expand_bijective P))).symm

#print axioms expand_compress
#print axioms count_codes
end A146123Compression
