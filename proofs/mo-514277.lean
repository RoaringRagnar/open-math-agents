import OMAStatements.S_mo_514277

namespace OMA.Loop4.Antihole

def adjacent (u v : Fin 9) : Prop := u ≠ v ∧ u + 1 ≠ v ∧ v + 1 ≠ u

instance : DecidableRel adjacent := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u + 1 ≠ v ∧ v + 1 ≠ u))

def G : SimpleGraph (Fin 9) where
  Adj := adjacent
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def augmentedAdj (u v : Fin 9) : Prop :=
  adjacent u v ∨ ((u = 0 ∧ v = 8 ∨ u = 8 ∧ v = 0) ∧ u ≠ v)

def augmented : SimpleGraph (Fin 9) where
  Adj := augmentedAdj
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inl ⟨h.1.symm, h.2.2, h.2.1⟩
    · rcases h.1 with h₁ | h₁
      · exact Or.inr ⟨Or.inr ⟨h₁.2, h₁.1⟩, h.2.symm⟩
      · exact Or.inr ⟨Or.inl ⟨h₁.2, h₁.1⟩, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1 rfl) (fun h => h.2 rfl)⟩

instance : DecidableRel augmented.Adj := fun u v =>
  inferInstanceAs (Decidable
    (adjacent u v ∨ ((u = 0 ∧ v = 8 ∨ u = 8 ∧ v = 0) ∧ u ≠ v)))

theorem augmented_eq : augmented = G ⊔ SimpleGraph.edge 0 8 := by
  ext u v
  change augmentedAdj u v ↔ adjacent u v ∨ (SimpleGraph.edge (0 : Fin 9) 8).Adj u v
  simp only [augmentedAdj, SimpleGraph.edge_adj]

def branch : Fin 7 → Finset (Fin 9) :=
  ![{0}, {2}, {4}, {6}, {8}, {1, 5}, {3, 7}]

private theorem branchesNonempty : ∀ i, (branch i).Nonempty := by decide +kernel

private theorem branchesAreCliques : ∀ i (u : Fin 9), u ∈ branch i →
    ∀ v : Fin 9, v ∈ branch i → u ≠ v → augmented.Adj u v := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem branchesSeparate : ∀ i j, i ≠ j → ∀ x : Fin 9,
    x ∈ branch i → x ∉ branch j := by decide +kernel

private def hasBranchEdge (i j : Fin 7) : Bool :=
  (List.ofFn fun x : Fin 9 => x).any fun x =>
    (List.ofFn fun y : Fin 9 => y).any fun y =>
      decide (x ∈ branch i ∧ y ∈ branch j ∧ augmented.Adj x y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem hasBranchEdgeChecked : ∀ i j, i ≠ j → hasBranchEdge i j = true := by
  decide +kernel

private theorem branchesHaveEdge : ∀ i j, i ≠ j →
    ∃ x : Fin 9, x ∈ branch i ∧ ∃ y : Fin 9, y ∈ branch j ∧ augmented.Adj x y := by
  intro i j hij
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp (hasBranchEdgeChecked i j hij)
  obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hx
  have h : x ∈ branch i ∧ y ∈ branch j ∧ augmented.Adj x y := of_decide_eq_true hy
  exact ⟨x, h.1, y, h.2⟩

theorem augmentedHasSeven : 7 ∈ OMA.S_mo_514277.cliqueMinorOrders augmented := by
  refine ⟨branch, ?_, ?_⟩
  · intro i
    obtain ⟨w, hw⟩ := branchesNonempty i
    let : Nonempty (branch i : Set (Fin 9)) := ⟨⟨w, hw⟩⟩
    refine ⟨?_⟩
    intro u v
    rcases eq_or_ne u v with he | he
    · exact he ▸ SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      exact branchesAreCliques i u.val u.property v.val v.property
        (fun h => he (Subtype.ext h))
  · intro i j hij
    refine ⟨Finset.disjoint_left.mpr ?_, branchesHaveEdge i j hij⟩
    intro x hx
    exact branchesSeparate i j hij x hx

theorem addedEdgeHasSeven :
    7 ∈ OMA.S_mo_514277.cliqueMinorOrders (G ⊔ SimpleGraph.edge 0 8) :=
  augmented_eq ▸ augmentedHasSeven

end OMA.Loop4.Antihole

namespace OMA.Loop4.Antihole

open scoped BigOperators

private theorem successor_injective : Function.Injective (fun x : Fin 9 => x + 1) := by
  intro x y
  exact (show ∀ x y : Fin 9, x + 1 = y + 1 → x = y by decide +kernel) x y

private theorem successor_ne : ∀ x : Fin 9, x ≠ x + 1 := by decide +kernel

private theorem cliqueCardBound (s : Finset (Fin 9))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) : s.card ≤ 4 := by
  have hdisj : Disjoint s (s.image (fun x : Fin 9 => x + 1)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hshift
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hshift
    have hadj : adjacent y (y + 1) := h y hy (y + 1) hx (successor_ne y)
    exact hadj.2.1 rfl
  have htotal : (s ∪ s.image (fun x : Fin 9 => x + 1)).card ≤ 9 := by
    simpa using Finset.card_le_univ (s ∪ s.image (fun x : Fin 9 => x + 1))
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ successor_injective] at htotal
  omega

private theorem minorOrderUpper (k : ℕ)
    (hk : k ∈ OMA.S_mo_514277.cliqueMinorOrders G) : k ≤ 6 := by
  obtain ⟨B, hconn, hbranch⟩ := hk
  have hn : ∀ i, ∃ x, x ∈ B i := by
    intro i
    obtain ⟨x⟩ := (hconn i).nonempty
    exact ⟨x.val, x.property⟩
  choose pick hpick using hn
  let singles : Finset (Fin k) := Finset.univ.filter (fun i => (B i).card = 1)
  have hsmall {i : Fin k} (hi : i ∈ singles) : (B i).card ≤ 1 :=
    Nat.le_of_eq (Finset.mem_filter.mp hi).2
  have huniq : Set.InjOn pick (singles : Set (Fin k)) := by
    intro i _ j _ heq
    by_contra hij
    exact Finset.disjoint_left.mp (hbranch i j hij).1 (hpick i) (heq ▸ hpick j)
  have hsingles : singles.card ≤ 4 := by
    rw [← Finset.card_image_of_injOn huniq]
    apply cliqueCardBound
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha, b, hb, hab⟩ := (hbranch i j (fun hij => hxy (congrArg pick hij))).2
    rw [show pick i = a from Finset.card_le_one.mp (hsmall hi) _ (hpick i) _ ha,
      show pick j = b from Finset.card_le_one.mp (hsmall hj) _ (hpick j) _ hb]
    exact hab
  have htotal : (∑ i, (B i).card) ≤ 9 := by
    rw [← Finset.card_biUnion (s := Finset.univ)
      (fun i _ j _ hij => (hbranch i j hij).1)]
    simpa using Finset.card_le_univ (Finset.univ.biUnion B)
  have hsum : 2 * k ≤ (∑ i, (B i).card) + singles.card := by
    calc
      2 * k = ∑ _i : Fin k, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i, ((B i).card + if (B i).card = 1 then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        have hpos := Finset.card_pos.mpr ⟨pick i, hpick i⟩
        split <;> omega
      _ = (∑ i, (B i).card) + singles.card := by
        rw [Finset.sum_add_distrib]
        simp only [singles, Finset.card_eq_sum_ones, Finset.sum_filter]
  omega

private theorem adjacentInTriple : ∀ a b c : Fin 9,
    a ≠ b → a ≠ c → b ≠ c → adjacent a b ∨ adjacent a c ∨ adjacent b c := by
  decide +kernel

private theorem fourNotColorable : ¬ G.Colorable 4 := by
  rintro ⟨C⟩
  let fiber (c : Fin 4) : Finset (Fin 9) := Finset.univ.filter (fun x => C x = c)
  have hb (c : Fin 4) : (fiber c).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp h
    have ha' : C a = c := (Finset.mem_filter.mp ha).2
    have hb' : C b = c := (Finset.mem_filter.mp hb).2
    have hd' : C d = c := (Finset.mem_filter.mp hd).2
    rcases adjacentInTriple a b d hab had hbd with h | h | h
    · exact C.valid h (ha'.trans hb'.symm)
    · exact C.valid h (ha'.trans hd'.symm)
    · exact C.valid h (hb'.trans hd'.symm)
  have htotal : 9 = ∑ c, (fiber c).card := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise (f := (C : Fin 9 → Fin 4))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
  have h8 : (∑ c, (fiber c).card) ≤ 8 := by
    calc
      _ ≤ ∑ _c : Fin 4, (2 : ℕ) := Finset.sum_le_sum (fun c _ => hb c)
      _ = 8 := by decide
  omega

end OMA.Loop4.Antihole

namespace OMA.Loop4.Antihole

open SimpleGraph
open OMA.S_mo_514277 (cliqueMinorOrders)

private theorem baseBranchAvoidsZero : ∀ i : Fin 6, (0 : Fin 9) ∉ branch i.succ := by
  decide +kernel

private theorem augmentedAdj_of_ne_zero {x y : Fin 9} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : augmented.Adj x y) : G.Adj x y := by
  change augmentedAdj x y at h
  rcases h with h | ⟨h | h, _⟩
  · exact h
  · exact (hx h.1).elim
  · exact (hy h.2).elim

private theorem baseHasSix : 6 ∈ cliqueMinorOrders G := by
  refine ⟨fun i => branch i.succ, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := branchesNonempty i.succ
    let : Nonempty (branch i.succ : Set (Fin 9)) := ⟨⟨x, hx⟩⟩
    refine ⟨?_⟩
    intro u v
    rcases eq_or_ne u v with he | he
    · exact he ▸ Reachable.rfl
    · apply Adj.reachable
      have hu : u.val ≠ 0 := fun h => baseBranchAvoidsZero i (h ▸ u.property)
      have hv : v.val ≠ 0 := fun h => baseBranchAvoidsZero i (h ▸ v.property)
      exact augmentedAdj_of_ne_zero hu hv (branchesAreCliques i.succ u.val u.property
        v.val v.property (fun h => he (Subtype.ext h)))
  · intro i j hij
    have hs : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    refine ⟨Finset.disjoint_left.mpr (fun x hx => branchesSeparate i.succ j.succ hs x hx), ?_⟩
    obtain ⟨x, hx, y, hy, hadj⟩ := branchesHaveEdge i.succ j.succ hs
    have hx' : x ≠ 0 := fun h => baseBranchAvoidsZero i (h ▸ hx)
    have hy' : y ≠ 0 := fun h => baseBranchAvoidsZero j (h ▸ hy)
    exact ⟨x, hx, y, hy, augmentedAdj_of_ne_zero hx' hy' hadj⟩

private theorem mapMinor {A B : SimpleGraph (Fin 9)} (φ : A →g B)
    (hφ : Function.Injective φ) {k : ℕ} (h : k ∈ cliqueMinorOrders A) :
    k ∈ cliqueMinorOrders B := by
  obtain ⟨C, hC, hadj⟩ := h
  refine ⟨fun i => (C i).image φ, ?_, ?_⟩
  · intro i
    have hm : Set.MapsTo φ (C i : Set (Fin 9)) ((C i).image φ : Set (Fin 9)) :=
      fun _ hx => Finset.mem_image_of_mem φ hx
    have hs : Function.Surjective (SimpleGraph.induceHom φ hm) := by
      intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact Connected.map (SimpleGraph.induceHom φ hm) hs (hC i)
  · intro i j hij
    obtain ⟨hdisj, x, hx, y, hy, hxy⟩ := hadj i j hij
    refine ⟨Finset.disjoint_left.mpr ?_, φ x, Finset.mem_image_of_mem _ hx,
      φ y, Finset.mem_image_of_mem _ hy, φ.map_rel' hxy⟩
    intro z hzi hzj
    obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp hzi
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hzj
    have hab := hφ (ha'.trans hb'.symm)
    exact Finset.disjoint_left.mp hdisj ha (hab.symm ▸ hb)

private theorem rotatePreserves : ∀ t x y : Fin 9, augmentedAdj x y →
    adjacent (x + t) (y + t) ∨
    ((x + t = t ∧ y + t = t + 8 ∨ x + t = t + 8 ∧ y + t = t) ∧ x + t ≠ y + t) := by
  unfold augmentedAdj
  decide +kernel

private theorem rotateInjective : ∀ t x y : Fin 9, x + t = y + t → x = y := by
  decide +kernel

private def rotation (t : Fin 9) : augmented →g (G ⊔ SimpleGraph.edge t (t + 8)) where
  toFun x := x + t
  map_rel' := by
    intro x y h
    change adjacent (x + t) (y + t) ∨ (SimpleGraph.edge t (t + 8)).Adj (x + t) (y + t)
    rw [SimpleGraph.edge_adj]
    exact rotatePreserves t x y h

private theorem nonedgeOrientation : ∀ u v : Fin 9, u ≠ v → ¬ adjacent u v →
    v = u + 8 ∨ u = v + 8 := by
  decide +kernel

private theorem allAddedEdgesHaveSeven (u v : Fin 9) (hne : u ≠ v) (hn : ¬ G.Adj u v) :
    7 ∈ cliqueMinorOrders (G ⊔ SimpleGraph.edge u v) := by
  rcases nonedgeOrientation u v hne hn with e | e
  · subst v
    exact mapMinor (rotation u) (rotateInjective u) augmentedHasSeven
  · subst u
    rw [SimpleGraph.edge_comm]
    exact mapMinor (rotation v) (rotateInjective v) augmentedHasSeven

private def deletionColor (v u : Fin 9) : Fin 4 :=
  ⟨((((u.val + 9 - v.val) % 9 - 1) / 2) % 4), by omega⟩

private theorem deletionColorValid : ∀ v x y : Fin 9, x ≠ v → y ≠ v →
    adjacent x y → deletionColor v x ≠ deletionColor v y := by
  decide +kernel

private theorem fourAfterDeletion (v : Fin 9) :
    (G.induce {u | u ≠ v}).Colorable 4 :=
  ⟨Coloring.mk (fun x => deletionColor v x.val)
    (fun {x y} h => deletionColorValid v x.val y.val x.property y.property h)⟩

private theorem deletionDecreases (v : Fin 9) :
    (G.induce {u | u ≠ v}).chromaticNumber < G.chromaticNumber := by
  exact (chromaticNumber_le_iff_colorable.mpr (fourAfterDeletion v)).trans_lt
    (lt_of_not_ge (fun h => fourNotColorable (chromaticNumber_le_iff_colorable.mp h)))

theorem witness :
    ∃ (n h : ℕ) (H : SimpleGraph (Fin n)),
      (∃ u v, u ≠ v ∧ ¬ H.Adj u v) ∧
      (∀ v : Fin n, (H.induce {u : Fin n | u ≠ v}).chromaticNumber < H.chromaticNumber) ∧
      IsGreatest (cliqueMinorOrders H) h ∧
      ∀ u v, u ≠ v → ¬ H.Adj u v →
        ∃ h' ∈ cliqueMinorOrders (H ⊔ SimpleGraph.edge u v), h < h' := by
  refine ⟨9, 6, G, ⟨0, 8, ?_⟩, deletionDecreases, ⟨baseHasSix, ?_⟩, ?_⟩
  · change (0 : Fin 9) ≠ 8 ∧ ¬ adjacent 0 8
    decide +kernel
  · intro k hk
    exact minorOrderUpper k hk
  · intro u v hne hn
    exact ⟨7, allAddedEdgesHaveSeven u v hne hn, by decide⟩

end OMA.Loop4.Antihole

theorem OMA.solution : type_of% @OMA.S_mo_514277.main :=
  OMA.Loop4.Antihole.witness
