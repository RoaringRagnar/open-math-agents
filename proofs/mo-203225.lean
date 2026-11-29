import OMAStatements.S_mo_203225

open OMA.S_mo_203225

private def expand : Dir → PairStep
  | .east => (true,true)
  | .north => (true,false)
  | .west => (false,false)
  | .south => (false,true)

private lemma inv_left (s : PairStep) : expand (collapse s) = s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private def facePoint (p : Point) : Point := (p.1+p.2+1,p.1-p.2)

private lemma even_eq {p q : Point} : liftPoint p = liftPoint q ↔ p=q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [liftPoint,Prod.mk.injEq]
  omega

private lemma odd_eq {p q : Point} : facePoint p = facePoint q ↔ p=q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [facePoint,Prod.mk.injEq]
  omega

private lemma disjoint (p q : Point) : liftPoint p ≠ facePoint q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  intro e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [liftPoint,facePoint] at e1 e2
  omega

private lemma fine_midpoint (p : Point) (s : PairStep) :
    ((liftPoint p).1+sign s.1,(liftPoint p).2) = facePoint (markedSquare p (collapse s)) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [liftPoint,sign,facePoint,markedSquare,collapse] <;> omega

private lemma endpoint (p : Point) (s : PairStep) :
    fineStep (liftPoint p) s = liftPoint (advance p (collapse s)) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [liftPoint,sign,fineStep,advance,collapse] <;> omega

private lemma even_mem (q p : Point) (b : Bool) (ss : List PairStep) :
    liftPoint q ∈ fineVisits b (liftPoint p) ss ↔ q ∈ vertices b p (ss.map collapse) := by
  induction ss generalizing p with
  | nil => cases b <;> simp [fineVisits,vertices,even_eq]
  | cons s ss ih =>
    simp only [fineVisits,fine_midpoint,endpoint,List.map_cons,vertices,List.mem_cons,even_eq,ih]
    simp [disjoint]

private lemma odd_mem (q p : Point) (b : Bool) (ss : List PairStep) :
    facePoint q ∈ fineVisits b (liftPoint p) ss ↔ q ∈ squares p (ss.map collapse) := by
  induction ss generalizing p with
  | nil => cases b <;> simp [fineVisits,squares,Ne.symm (disjoint _ _)]
  | cons s ss ih =>
    simp only [fineVisits,fine_midpoint,endpoint,List.map_cons,squares,List.mem_cons,odd_eq,ih]
    simp [Ne.symm (disjoint _ _)]

private lemma simple (p : Point) (b : Bool) (ss : List PairStep) :
    (fineVisits b (liftPoint p) ss).Nodup ↔
      (vertices b p (ss.map collapse)).Nodup ∧ (squares p (ss.map collapse)).Nodup := by
  induction ss generalizing p with
  | nil => cases b <;> simp [fineVisits,vertices,squares]
  | cons s ss ih =>
    simp only [fineVisits,fine_midpoint,endpoint,List.map_cons,vertices,squares,List.nodup_cons,
      List.mem_cons,disjoint,false_or,even_mem,odd_mem,ih]
    tauto

theorem OMA.solution : type_of% @OMA.S_mo_203225.main := by
  have right (d : Dir) : collapse (expand d)=d := by cases d <;> rfl
  have left (ss : List PairStep) : (ss.map collapse).map expand=ss := by simp [List.map_map,Function.comp_def,inv_left]
  have back (ds : List Dir) : (ds.map expand).map collapse=ds := by simp [List.map_map,Function.comp_def,right]
  refine ⟨⟨fun a b h => by simpa [left] using congrArg (List.map expand) h,fun b => ⟨_,back b⟩⟩,?_⟩
  intro p ss
  refine ⟨?_,fun b => simple p b ss⟩
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => simp only [List.foldl_cons,List.map_cons,endpoint,ih]
