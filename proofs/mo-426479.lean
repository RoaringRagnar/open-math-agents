import OMAStatements.S_mo_426479

open OMA.S_mo_426479 Finset
private theorem in_words {n : ℕ} {w : List Move} : w ∈ words n ↔ w.length=n := by
  constructor
  · rintro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    simp
  · rintro rfl
    exact mem_image.mpr ⟨w.get, mem_univ _, List.ofFn_get w⟩
private theorem in_loop {n : ℕ} {w : List Move} : w ∈ loops n ↔ w.length=n ∧ pos w=0 := by
  simp [loops,in_words]
private theorem in_first {n : ℕ} {w : List Move} : w ∈ first n ↔
    (w.length=n ∧ pos w=0) ∧ ∀ j, 1≤j → j<n → pos (w.take j)≠0 := by
  classical
  simp [first,in_loop]
private theorem p_append (a b : List Move) : pos (a++b)=pos a+pos b := by simp [pos]
private theorem first_len {j k : ℕ} {a b c d : List Move}
    (ha : a ∈ first (j+1)) (hc : c ∈ first (k+1)) (h : a++b=c++d) : j=k := by
  obtain ⟨⟨la,za⟩,fa⟩ := in_first.mp ha
  obtain ⟨⟨lc,zc⟩,fc⟩ := in_first.mp hc
  rcases lt_trichotomy j k with lt|eq|gt
  · have t := congrArg (List.take (j+1)) h
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega)] at t
    exact False.elim (fc _ (by omega) (by omega) (t ▸ za))
  · exact eq
  · have t := congrArg (List.take (k+1)) h
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (l:=c) (by omega)] at t
    exact False.elim (fa _ (by omega) (by omega) (t.symm ▸ zc))
private theorem renewal (n : ℕ) : (loops (n+1)).card =
    ∑ j ∈ range (n+1), (first (j+1)).card * (loops (n-j)).card := by
  classical
  let pieces := (range (n+1)).sigma (fun j => first (j+1) ×ˢ loops (n-j))
  suffices h : pieces.card = (loops (n+1)).card by simpa [pieces,card_sigma] using h.symm
  apply card_bij (fun u _ => u.2.1 ++ u.2.2)
  · rintro ⟨j,a,b⟩ hu
    rcases mem_sigma.mp hu with ⟨hj,hab⟩
    rcases mem_product.mp hab with ⟨ha,hb⟩
    obtain ⟨⟨la,za⟩,_⟩ := in_first.mp ha
    obtain ⟨lb,zb⟩ := in_loop.mp hb
    change j ∈ range (n+1) at hj
    change a.length=j+1 at la
    change b.length=n-j at lb
    have := mem_range.mp hj
    exact in_loop.mpr ⟨by simp [la,lb]; omega, by simp [p_append,za,zb]⟩
  · rintro ⟨j,a,b⟩ hu ⟨k,c,d⟩ hv eq
    rcases mem_product.mp (mem_sigma.mp hu).2 with ⟨ha,hb⟩
    rcases mem_product.mp (mem_sigma.mp hv).2 with ⟨hc,hd⟩
    change a ∈ first (j+1) at ha
    change c ∈ first (k+1) at hc
    obtain rfl := first_len ha hc eq
    have la := (in_first.mp ha).1.1
    have lc := (in_first.mp hc).1.1
    change a++b=c++d at eq
    have t := congrArg (List.take (j+1)) eq
    rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)] at t
    subst c
    have e : b=d := List.append_cancel_left eq
    subst d
    rfl
  · intro w hw
    obtain ⟨lw,zw⟩ := in_loop.mp hw
    let cuts := (Icc 1 (n+1)).filter fun j => pos (w.take j)=0
    have last : n+1 ∈ cuts := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,by simpa [List.take_of_length_le lw.le] using zw⟩
    let r := cuts.min' ⟨_,last⟩
    obtain ⟨hr,zr⟩ := mem_filter.mp (cuts.min'_mem ⟨_,last⟩)
    change r ∈ Icc 1 (n+1) at hr
    change pos (w.take r)=0 at zr
    obtain ⟨rpos,rle⟩ := mem_Icc.mp hr
    have hfirst : w.take r ∈ first (r-1+1) := by
      apply in_first.mpr
      refine ⟨⟨by simp [List.length_take,lw,min_eq_left rle]; omega,zr⟩,?_⟩
      intro j jpos jlt z
      have hj : j ∈ cuts := mem_filter.mpr ⟨mem_Icc.mpr ⟨jpos,by omega⟩,by simpa [List.take_take,min_eq_left (show j≤r by omega)] using z⟩
      have : r≤j := cuts.min'_le j hj
      omega
    have tail : w.drop r ∈ loops (n-(r-1)) := by
      apply in_loop.mpr
      refine ⟨by simp [lw]; omega,?_⟩
      have := congrArg pos (List.take_append_drop r w)
      rw [p_append,zr,zero_add,zw] at this
      exact this
    exact ⟨⟨r-1,w.take r,w.drop r⟩,mem_sigma.mpr ⟨mem_range.mpr (show r-1<n+1 by omega),mem_product.mpr ⟨hfirst,tail⟩⟩,List.take_append_drop r w⟩

private abbrev Directions (n : ℕ) := Fin n → Fin 3
private abbrev Box (n : ℕ) := Fin (n+1) × Fin (n+1)
private def frequency {n} (f : Directions n) (a : Fin 3) : Fin (n+1) :=
  ⟨(univ.filter fun i => f i=a).card, by have h := card_le_univ (univ.filter fun i => f i=a); simpa using Nat.lt_succ_of_le h⟩
private def hist {n} (f : Directions n) : Box n := (frequency f 1,frequency f 2)
private def fiber {n} (b : Box n) := univ.filter fun f : Directions n => hist f=b
private def weave {n} (f g : Directions n) := List.ofFn fun i => (f i,g i)
private theorem sum_offsets {n} (f : Directions n) :
    ∑ i, offset (f i) = (((hist f).1.val : ℤ), ((hist f).2.val : ℤ)) := by
  apply Prod.ext
  · simp [Prod.fst_sum,offset,hist,frequency]
  · simp [Prod.snd_sum,offset,hist,frequency]
private theorem loop_lower (n : ℕ) : 9^n ≤ (n+1)^2 * (loops n).card := by
  classical
  let pairs := (univ : Finset (Box n)).sigma fun b => fiber b ×ˢ fiber b
  have inj : pairs.card ≤ (loops n).card := by
    apply card_le_card_of_injOn (fun x => weave x.2.1 x.2.2)
    · rintro ⟨b,f,g⟩ h
      obtain ⟨hf,hg⟩ := mem_product.mp (mem_sigma.mp h).2
      have hf' : hist f=b := (mem_filter.mp hf).2
      have hg' : hist g=b := (mem_filter.mp hg).2
      apply in_loop.mpr
      refine ⟨by simp [weave],?_⟩
      simp only [pos,weave,List.map_ofFn,List.sum_ofFn,Function.comp_apply,delta]
      rw [sum_sub_distrib,sum_offsets,sum_offsets,hf',hg',sub_self]
    · rintro ⟨b,f,g⟩ h ⟨c,u,v⟩ k eq
      have e := List.ofFn_injective eq
      have ef : f=u := funext fun i => congrArg Prod.fst (congrFun e i)
      have eg : g=v := funext fun i => congrArg Prod.snd (congrFun e i)
      obtain rfl := ef
      obtain rfl := eg
      have fb : hist f=b := (mem_filter.mp (mem_product.mp (mem_sigma.mp h).2).1).2
      have fc : hist f=c := (mem_filter.mp (mem_product.mp (mem_sigma.mp k).2).1).2
      congr 1
      exact fb.symm.trans fc
  have totals : (3:ℕ)^n = ∑ b : Box n, (fiber b).card := by
    have e := card_eq_sum_card_fiberwise (f:=@hist n) (s:=univ) (t:=univ) (by simp [Set.MapsTo])
    simpa [fiber] using e
  have cs := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (Box n))) (f:=fun b => (fiber b).card)
  rw [← totals] at cs
  have mass : pairs.card = ∑ b : Box n, (fiber b).card^2 := by simp [pairs,card_sigma,pow_two]
  rw [←mass] at cs
  have sz : (univ : Finset (Box n)).card = (n+1)^2 := by simp [pow_two]
  rw [sz] at cs
  calc
    9^n = (3^n)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ _ := cs.trans (Nat.mul_le_mul_left _ inj)

private abbrev height (w : List Move) := (pos w).1
private theorem cut_exists (w : List Move) : ∃ r, r≤w.length ∧
    ∀ j, j≤w.length → height (w.take r) ≤ height (w.take j) := by
  obtain ⟨r,hr,hm⟩ := exists_min_image (range (w.length+1)) (fun j => height (w.take j)) (by simp)
  exact ⟨r,by simpa [Nat.lt_succ_iff] using hr,fun j hj => hm j (mem_range.mpr (by omega))⟩
private noncomputable def cut (w : List Move) := (cut_exists w).choose
private theorem rotated {w : List Move} (zw : pos w=0) :
    pos (w.rotate (cut w))=0 ∧ ∀ i, i ≤ w.length → 0 ≤ height ((w.rotate (cut w)).take i) := by
  let r := cut w
  have ⟨hr,hm⟩ := (cut_exists w).choose_spec
  change r ≤ w.length at hr
  change ∀ j, j ≤ w.length → height (w.take r) ≤ height (w.take j) at hm
  change pos (w.rotate r)=0 ∧ _
  have decomp := congrArg pos (List.take_append_drop r w)
  rw [p_append,zw] at decomp
  have hd : height (w.take r)+height (w.drop r)=0 := congrArg Prod.fst decomp
  rw [List.rotate_eq_drop_append_take hr,p_append,add_comm,decomp]
  refine ⟨rfl,?_⟩
  intro i hi
  by_cases small : i≤(w.drop r).length
  · rw [List.take_append_of_le_length small]
    have fact := congrArg (fun x : List Move => height x) (List.take_add (l:=w) (i:=r) (j:=i))
    change height (w.take (r+i)) = height ((w.take r)++(w.drop r).take i) at fact
    simp only [height,p_append,Prod.fst_add] at fact
    have bound := hm (r+i) (by simp only [List.length_drop] at small; omega)
    change (pos (w.take r)).1 ≤ (pos (w.take (r+i))).1 at bound
    change 0 ≤ (pos ((w.drop r).take i)).1
    omega
  · rw [List.take_append,List.take_of_length_le (by omega : (w.drop r).length ≤ i),List.take_take]
    let k := min (i-(w.drop r).length) r
    have hk : k ≤ w.length := (min_le_right _ r).trans hr
    have bound := hm k hk
    change 0 ≤ (pos (w.drop r ++ w.take k)).1
    rw [p_append,Prod.fst_add]
    change (pos (w.take r)).1+(pos (w.drop r)).1=0 at hd
    change (pos (w.take r)).1 ≤ (pos (w.take k)).1 at bound
    omega
private def east : Move := (1,0)
private def west : Move := (0,1)
private def surround (w : List Move) := east :: (w ++ [west])
private theorem boxed {n w} (h : w ∈ loops n) : surround (w.rotate (cut w)) ∈ first (n+2) := by
  obtain ⟨lw,zw⟩ := in_loop.mp h
  obtain ⟨zr,hr⟩ := rotated zw
  let u := w.rotate (cut w)
  have lu : u.length=n := by simpa [u] using lw
  have ze : delta east=(1,0) := by decide
  have zt : delta west=(-1,0) := by decide
  apply in_first.mpr
  refine ⟨⟨by simp [surround,lw],?_⟩,?_⟩
  · change delta east + pos (u++[west])=0
    rw [p_append,show pos u=0 from zr,zero_add]
    simp [pos,ze,zt]
  · intro j hj hlt eq
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    change pos (east :: ((u++[west]).take i))=0 at eq
    rw [List.take_append_of_le_length (by omega : i≤u.length)] at eq
    change delta east + pos (u.take i)=0 at eq
    have q := congrArg Prod.fst eq
    rw [ze] at q
    change 1+(pos (u.take i)).1=0 at q
    have bound := hr i (by omega)
    change 0 ≤ (pos (u.take i)).1 at bound
    omega
private theorem first_lower (n : ℕ) : (loops n).card ≤ (n+1)*(first (n+2)).card := by
  have h : (loops n).card ≤ (range (n+1) ×ˢ first (n+2)).card := by
    apply card_le_card_of_injOn (fun w => (cut w,surround (w.rotate (cut w))))
    · intro w hw
      have hr := (cut_exists w).choose_spec.1
      change cut w ≤ w.length at hr
      have lw := (in_loop.mp hw).1
      exact mem_product.mpr ⟨mem_range.mpr (show cut w<n+1 by omega),boxed hw⟩
    · intro a ha b hb eq
      have e := congrArg Prod.fst eq
      have f := congrArg Prod.snd eq
      change cut a=cut b at e
      change surround (a.rotate (cut a))=surround (b.rotate (cut b)) at f
      rw [e] at f
      apply List.rotate_injective (cut b)
      simpa [surround] using f
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_426479.main := by
  refine ⟨renewal, fun n => ⟨?_,?_⟩⟩
  · calc
      9^n ≤ (n+1)^2*(loops n).card := loop_lower n
      _ ≤ (n+1)^2*((n+1)*(first (n+2)).card) := Nat.mul_le_mul_left _ (first_lower n)
      _ = _ := by ring
  · classical
    have h : first n ⊆ words n := fun w hw => in_words.mpr (in_first.mp hw).1.1
    have c : (words n).card=9^n := by
      rw [words,card_image_of_injective _ List.ofFn_injective]
      simp [Fintype.card_prod]
    exact (card_le_card h).trans_eq c
