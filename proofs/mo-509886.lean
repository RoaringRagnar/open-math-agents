import OMAStatements.S_mo_509886

open CategoryTheory CategoryTheory.Limits

namespace SiftedDirectProof

private theorem hom_eq_of_rank {C : Type*} [Category C]
    (endo : ∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X) {X Y : C} (e : X = Y) (f : X ⟶ Y) :
    f = eqToHom e := by
  subst Y
  simpa using endo X f

/-- A sifted diagram in a direct category with finitely many objects has a colimit. -/
theorem hasColimit_of_finite_direct {C J : Type*} [Category C] [Finite C]
    [Category J] [IsSifted J] (rank : C → ℕ)
    (rise : ∀ {X Y : C}, (X ⟶ Y) → X ≠ Y → rank X < rank Y)
    (endo : ∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X) (F : J ⥤ C) : HasColimit F := by
  classical
  let : Nonempty J := IsSifted.nonempty
  let : Functor.Final (Functor.diag J) := inferInstance
  have hfin : (Set.range F.obj).Finite := Set.toFinite _
  have hne : (Set.range F.obj).Nonempty := ⟨_, ⟨Classical.arbitrary J, rfl⟩⟩
  obtain ⟨_, ⟨j₀, rfl⟩, hmax⟩ := Set.exists_max_image (Set.range F.obj) rank hfin hne
  let P := fun j : J => StructuredArrow (j, j₀) (Functor.diag J)
  let pick : ∀ j : J, P j := fun j =>
    Classical.choice ((Functor.Final.out (F := Functor.diag J) (j, j₀)).is_nonempty)
  have obj_eq (j : J) (t : P j) : F.obj t.right = F.obj j₀ := by
    by_contra h
    exact (not_lt_of_ge (hmax _ ⟨t.right, rfl⟩)) (rise (F.map t.hom.2) (Ne.symm h))
  let leg (j : J) (t : P j) : F.obj j ⟶ F.obj j₀ :=
    F.map t.hom.1 ≫ eqToHom (obj_eq j t)
  have leg_const (j : J) (t t' : P j) : leg j t = leg j t' := by
    let : IsConnected (P j) := Functor.Final.out (F := Functor.diag J) (j, j₀)
    apply constant_of_preserves_morphisms (leg j) _ t t'
    intro X Y f
    have w : X.hom.1 ≫ f.right = Y.hom.1 := congrArg (fun h => h.1) (StructuredArrow.w f)
    change F.map X.hom.1 ≫ eqToHom (obj_eq j X) = F.map Y.hom.1 ≫ eqToHom (obj_eq j Y)
    rw [← w, F.map_comp, Category.assoc,
      hom_eq_of_rank endo ((obj_eq j X).trans (obj_eq j Y).symm) (F.map f.right)]
    simp
  let α (j : J) : F.obj j ⟶ F.obj j₀ := leg j (pick j)
  let c : Cocone F :=
    { pt := F.obj j₀
      ι :=
        { app := α
          naturality := by
            intro j k f
            let t : P j := StructuredArrow.mk (f ≫ (pick k).hom.1, (pick k).hom.2)
            change F.map f ≫ α k = α j ≫ 𝟙 _
            rw [Category.comp_id, show α j = leg j t from leg_const j (pick j) t]
            change F.map f ≫ (F.map (pick k).hom.1 ≫ _) = F.map (f ≫ (pick k).hom.1) ≫ _
            simp [Functor.map_comp, Category.assoc] } }
  have α₀ : α j₀ = 𝟙 _ := endo _ _
  refine HasColimit.mk ⟨c,
    { desc := fun s => s.ι.app j₀
      fac := ?_
      uniq := ?_ }⟩
  · intro s j
    change leg j (pick j) ≫ s.ι.app j₀ = s.ι.app j
    have e : F.map (pick j).hom.2 = eqToHom (obj_eq j (pick j)).symm :=
      hom_eq_of_rank endo _ _
    have w₀ := s.w (pick j).hom.2
    have w₁ := s.w (pick j).hom.1
    change (F.map (pick j).hom.1 ≫ eqToHom (obj_eq j (pick j))) ≫ s.ι.app j₀ = _
    rw [Category.assoc, ← w₀, e]
    simpa [Category.assoc] using w₁
  · intro s m hm
    have h := hm j₀
    change α j₀ ≫ m = s.ι.app j₀ at h
    simpa [α₀] using h


end SiftedDirectProof

/-- Source: https://mathoverflow.net/a/518120. The colimit point is an
object of maximal degree in the image. Siftedness makes the cocone leg obtained
from any cospan into that object independent of the choice of cospan. -/
theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  intro C _ _ _ rank rise endo J _ _ F
  exact SiftedDirectProof.hasColimit_of_finite_direct rank (fun {X Y} f h => rise f h) endo F
