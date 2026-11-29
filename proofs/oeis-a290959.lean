import OMAStatements.S_oeis_a290959

open OMA.S_oeis_a290959 Finset Matrix
open scoped BigOperators
namespace FerrersProof
private abbrev P := ℕ × ℕ
private def rect (r c : ℕ) := range r ×ˢ range c
private abbrev lower (s : Finset P) := IsLowerSet (s : Set P)
private theorem rect_mem {r c : ℕ} {p : P} : p ∈ rect r c ↔ p.1<r ∧ p.2<c := by
  simp [rect]
private theorem rect_lower (r c : ℕ) : lower (rect r c) := by
  intro p q le h
  obtain ⟨x,y⟩ := rect_mem.mp h
  exact rect_mem.mpr ⟨lt_of_le_of_lt le.1 x,lt_of_le_of_lt le.2 y⟩
private theorem rect_card (r c : ℕ) : (rect r c).card = r*c := by simp [rect]

private def cells (n : ℕ) := (boardBox n).filter (fun p => (p.1+1)*(p.2+1) ≤ n)
private abbrev Cell (n : ℕ) := ↥(cells n)
private theorem inCells {n} {p : P} : p ∈ cells n ↔ (p.1+1)*(p.2+1) ≤ n := by
  simp only [cells,boardBox,mem_filter,mem_product,mem_range,and_iff_right_iff_imp]
  intro h
  have a : p.1+1 ≤ (p.1+1)*(p.2+1) := Nat.le_mul_of_pos_right _ (by omega)
  have b : p.2+1 ≤ (p.1+1)*(p.2+1) := Nat.le_mul_of_pos_left _ (by omega)
  omega
private theorem bounded {s : Finset P} (h : lower s) {p : P} (hp : p ∈ s) :
    (p.1+1)*(p.2+1) ≤ s.card := by
  rw [← rect_card]
  apply card_le_card
  intro q hq
  obtain ⟨a,b⟩ := rect_mem.mp hq
  exact h (show q ≤ p from ⟨by omega,by omega⟩) hp
private theorem shape_iff {n} {s : Finset P} :
    s ∈ diagrams n ↔ s.card=n ∧ lower s := by
  classical
  simp only [diagrams,mem_filter,mem_powersetCard]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨size,lo⟩
    refine ⟨⟨?_,size⟩,lo⟩
    intro p hp
    have inc : p ∈ cells n := inCells.mpr (size ▸ bounded lo hp)
    exact (mem_filter.mp inc).1
private theorem allCells {n} (s : Shape n) : s.val ⊆ cells n := by
  obtain ⟨size,lo⟩ := shape_iff.mp s.property
  exact fun p hp => inCells.mpr (size ▸ bounded lo hp)

private def incidence (n : ℕ) : Matrix (Shape n) (Cell n) ℚ :=
  Matrix.of fun s p => if p.val ∈ s.val then 1 else 0
private def liftW {n} (w : Cell n → ℚ) (p : P) := if h : p ∈ cells n then w ⟨p,h⟩ else 0
private theorem sumCells {n} (s : Shape n) (w : Cell n → ℚ) :
    (incidence n).mulVec w s = ∑ p ∈ s.val, liftW w p := by
  classical
  change (∑ p : Cell n, (if p.val ∈ s.val then (1:ℚ) else 0)*w p) = _
  have castw (p : Cell n) : w p = liftW w p.val := by simp [liftW,p.property]
  simp_rw [castw]
  rw [← Finset.sum_subtype (s:=cells n) (p:=fun p => p∈cells n) (by simp)
    (fun p => (if p ∈ s.val then (1:ℚ) else 0)*liftW w p)]
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  congr 1
  ext p
  simp only [mem_filter]
  exact and_iff_right_of_imp (fun hp => allCells s hp)

private theorem gram (n : ℕ) : intersectionRank n = (incidence n).rank := by
  classical
  have h : (Matrix.of fun p q : Shape n => ((p.val ∩ q.val).card:ℚ)) =
      incidence n * (incidence n).transpose := by
    ext s u
    change _ = (incidence n).mulVec (fun p => incidence n u p) s
    rw [sumCells]
    change ((s.val ∩ u.val).card:ℚ) = _
    have term (p : P) (hp : p ∈ s.val) :
        liftW (fun c => incidence n u c) p = if p ∈ u.val then 1 else 0 := by
      simp [liftW,allCells s hp,incidence]
    rw [Finset.sum_congr rfl term]
    simp
  unfold intersectionRank
  rw [h,Matrix.rank_self_mul_transpose]

-- A weight in the incidence kernel sums to zero on every n-cell diagram.
private def balanced (n : ℕ) (w : P → ℚ) :=
  ∀ s : Finset P, s.card=n → lower s → ∑ p ∈ s, w p = 0

private theorem kernel_balanced {n} (w : LinearMap.ker (incidence n).mulVecLin) :
    balanced n (liftW w.val) := by
  intro s size lo
  let μ : Shape n := ⟨s,shape_iff.mpr ⟨size,lo⟩⟩
  have hz := congrFun (LinearMap.mem_ker.mp w.property) μ
  exact (sumCells μ w.val).symm.trans hz

private theorem swapBalanced {n w} (hw : balanced n w) :
    balanced n (fun p => w p.swap) := by
  intro s size lo
  let flip := (Equiv.prodComm ℕ ℕ).toEmbedding
  have lowerFlip : lower (s.map flip) := by
    intro q p pq h
    obtain ⟨v,hv,ev⟩ := mem_map.mp h
    have back : p.swap ∈ s := lo (show p.swap ≤ v by
      cases v with | mk a b =>
        change (b,a)=q at ev; subst q; exact ⟨pq.2,pq.1⟩) hv
    exact mem_map.mpr ⟨p.swap,back,by rfl⟩
  simpa [flip,Finset.sum_map] using hw (s.map flip) (by simpa using size) lowerFlip

private theorem exchange {n w} (hw : balanced n w) {s : Finset P} (size : s.card=n)
    (lo : lower s) {p q : P} (hp : p∈s) (hq : q∉s)
    (last : ∀ z ∈ s, p ≤ z → z=p)
    (first : ∀ z : P, z≤q → z≠q → z∈s ∧ z≠p) : w p = w q := by
  have hq' : q∉s.erase p := fun h => hq (mem_of_mem_erase h)
  have ls : lower (insert q (s.erase p)) := by
    intro u z zu hu
    rcases mem_insert.mp hu with rfl | hu
    · by_cases eq : z=u
      · exact mem_insert.mpr (Or.inl eq)
      · obtain ⟨hz,ne⟩ := first z zu eq
        exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨ne,hz⟩))
    · obtain ⟨ne,hu0⟩ := mem_erase.mp hu
      have nz : z≠p := by
        rintro rfl
        exact ne (last u hu0 zu)
      exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨nz,lo zu hu0⟩))
  have size' : (insert q (s.erase p)).card=n := by
    rw [card_insert_of_notMem hq',card_erase_of_mem hp]
    have := Finset.card_pos.mpr ⟨p,hp⟩
    omega
  have h1 := hw _ size' ls
  rw [sum_insert hq'] at h1
  have h2 := sum_erase_add s w hp
  have h3 := hw _ size lo
  linarith

private def hook (r c : ℕ) := rect 1 c ∪ rect r 1
private theorem hook_mem {r c} {p : P} : p∈hook r c ↔ p.1=0 ∧ p.2<c ∨ p.1<r ∧ p.2=0 := by
  simp only [hook,mem_union,rect_mem,Nat.lt_one_iff]
private theorem hook_lower (r c) : lower (hook r c) := by
  simpa [lower,hook] using (rect_lower 1 c).union (rect_lower r 1)
private theorem hook_card {r c : ℕ} (hr : 0<r) (hc : 0<c) : (hook r c).card+1=r+c := by
  have common : rect 1 c ∩ rect r 1 = rect 1 1 := by
    ext p
    simp only [mem_inter,rect_mem]
    omega
  have eq := card_union_add_card_inter (rect 1 c) (rect r 1)
  rw [common,rect_card,rect_card,rect_card] at eq
  change (rect 1 c ∪ rect r 1).card+1=r+c
  omega

private theorem hookEdge {n w} (_hn : 4≤n) (hw : balanced n w) {j : ℕ}
    (hj : 2≤j) (lt : j+2≤n) : w (0,j)=w (1,1) := by
  let r := n-j
  have hr : 2≤r := by dsimp [r]; omega
  have sz := hook_card (r:=r) (c:=j+1) (by omega) (by omega)
  apply exchange hw (s:=hook r (j+1)) (by dsimp [r] at *; omega) (hook_lower ..)
  · exact hook_mem.mpr (Or.inl ⟨rfl,by simp⟩)
  · simp [hook_mem]
  · rintro ⟨x,y⟩ mem le
    simp only [hook_mem] at mem
    change 0 ≤ x ∧ j ≤ y at le
    apply Prod.ext <;> simp_all <;> omega
  · rintro ⟨x,y⟩ le ne
    change x≤1 ∧ y≤1 at le
    simp only [ne_eq,Prod.mk.injEq] at ne ⊢
    rw [hook_mem]
    omega

private theorem endEdge {n w} (hn : 4≤n) (hw : balanced n w) :
    w (0,n-1)=w (1,0) := by
  apply exchange hw (s:=rect 1 n) (by simp [rect_card]) (rect_lower ..)
  · exact rect_mem.mpr ⟨by simp,by dsimp;omega⟩
  · simp [rect_mem]
  · rintro ⟨x,y⟩ mem le
    change 0≤x ∧ n-1≤y at le
    obtain ⟨hx,hy⟩ := rect_mem.mp mem
    apply Prod.ext <;> dsimp at * <;> omega
  · rintro ⟨x,y⟩ le ne
    change x≤1 ∧ y≤0 at le
    simp only [ne_eq,Prod.mk.injEq] at ne ⊢
    rw [rect_mem]; dsimp; omega

private def padded (r c e : ℕ) := rect r c ∪ rect 1 (c+e)
private theorem padMem {r c e} {p : P} :
    p∈padded r c e ↔ p.1<r ∧ p.2<c ∨ p.1=0 ∧ p.2<c+e := by
  simp only [padded,mem_union,rect_mem,Nat.lt_one_iff]
private theorem padLower (r c e) : lower (padded r c e) := by
  simpa [lower,padded] using (rect_lower r c).union (rect_lower 1 (c+e))
private theorem padCard {r c e : ℕ} (hr : 0<r) : (padded r c e).card=r*c+e := by
  have common : rect r c ∩ rect 1 (c+e) = rect 1 c := by
    ext p
    simp only [mem_inter,rect_mem]
    omega
  have eq := card_union_add_card_inter (rect r c) (rect 1 (c+e))
  rw [common,rect_card,rect_card,rect_card] at eq
  unfold padded
  omega

private theorem innerEdge {n w} (hw : balanced n w) {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (inside : (x+1)*(y+1)≤n) : w (x,y) = w (1,1) := by
  let e := n-(x+1)*(y+1)
  have total : (x+1)*(y+1)+e=n := by dsimp [e]; omega
  have split : (x+1)*(y+1) = x*(y+1)+(y+1) := Nat.succ_mul .. 
  have two : 2 ≤ x*(y+1) := by
    have := Nat.le_mul_of_pos_left (y+1) hx
    omega
  have hn : 4≤n := by omega
  trans w (0,y+1+e)
  · apply exchange hw (s:=padded (x+1) (y+1) e) (by rw [padCard (by omega),total]) (padLower ..)
    · exact padMem.mpr (Or.inl ⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩)
    · simp [padMem]; omega
    · rintro ⟨a,b⟩ hz le
      have hh := padMem.mp hz
      change x≤a ∧ y≤b at le
      apply Prod.ext <;> dsimp at * <;> omega
    · rintro ⟨a,b⟩ le ne
      change a≤0 ∧ b≤y+1+e at le
      simp only [ne_eq,Prod.mk.injEq] at ne ⊢
      rw [padMem]; dsimp; omega
  · exact hookEdge hn hw (by omega) (by omega)

private theorem zero_kernel {n w} (hn : 4≤n) (hw : balanced n w)
    (h1 : w (0,1)=0) (h2 : w (1,0)=0) (h3 : w (1,1)=0) :
    ∀ p ∈ cells n, w p=0 := by
  have hswap := swapBalanced hw
  have nonzero (p : P) (inside : p∈cells n) (nz : p≠(0,0)) : w p=0 := by
    rcases p with ⟨x,y⟩
    have lim := inCells.mp inside
    simp only [Prod.mk.injEq,ne_eq] at nz
    dsimp at lim
    by_cases ex : x=0
    · subst x
      by_cases one : y=1
      · simpa [one] using h1
      by_cases last : y=n-1
      · rw [last,endEdge hn hw,h2]
      have hr := hookEdge hn hw (j:=y) (by omega) (by simpa using (show y+2≤n by simp at lim; omega))
      exact hr.trans h3
    · by_cases ey : y=0
      · subst y
        by_cases one : x=1
        · simpa [one] using h2
        by_cases last : x=n-1
        · subst x
          exact (endEdge hn hswap).trans h1
        have hr := hookEdge hn hswap (j:=x) (by omega) (by simp at lim; omega)
        exact hr.trans h3
      · exact (innerEdge hw (by omega) (by omega) lim).trans h3
  intro p hp
  by_cases nz : p≠(0,0)
  · exact nonzero p hp nz
  · obtain rfl := not_ne_iff.mp nz
    have size : (rect 1 n).card=n := by simp [rect_card]
    have lo := rect_lower 1 n
    have hz := hw _ size lo
    rw [sum_eq_single (0,0)] at hz
    · exact hz
    · intro b hb ne
      apply nonzero b _ ne
      exact inCells.mpr (size ▸ bounded lo hb)
    · intro h
      exact (h (rect_mem.mpr ⟨by simp,by dsimp; omega⟩)).elim

private theorem topEnd {n} (hn : 2≤n) {s : Finset P} (size : s.card=n) (lo : lower s) :
    (0,n-1)∈s ↔ (1,0)∉s := by
  have cardrow : (rect 1 n).card=n := by simp [rect_card]
  constructor
  · intro hend
    have sub : rect 1 n ⊆ s := by
      rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := rect_mem.mp h
      apply lo (a:=(0,n-1)) _ hend
      exact ⟨by dsimp at *;omega,by dsimp at *;omega⟩
    have eq := eq_of_subset_of_card_le sub (size.trans cardrow.symm).le
    rw [← eq]
    simp [rect_mem]
  · intro hnear
    have sub : s ⊆ rect 1 n := by
      rintro ⟨x,y⟩ h
      have xz : x=0 := by
        by_contra! ne
        exact hnear (lo (show (1,0)≤(x,y) from ⟨by omega,Nat.zero_le _⟩) h)
      subst x
      have bound := bounded lo h
      rw [size] at bound
      simp at bound
      exact rect_mem.mpr ⟨by simp,by dsimp;omega⟩
    have eq := eq_of_subset_of_card_le sub (cardrow.trans size.symm).le
    rw [eq]
    exact rect_mem.mpr ⟨by simp,by dsimp;omega⟩

private theorem bottomEnd {n} (hn : 2≤n) {s : Finset P} (size : s.card=n) (lo : lower s) :
    (n-1,0)∈s ↔ (0,1)∉s := by
  let flip := (Equiv.prodComm ℕ ℕ).toEmbedding
  have mem (p : P) : p∈s.map flip ↔ p.swap∈s := by
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact hq
    · exact fun h => mem_map.mpr ⟨p.swap,h,rfl⟩
  have lo' : lower (s.map flip) := by
    intro a b le ha
    exact (mem b).mpr (lo (show b.swap ≤ a.swap from ⟨le.2,le.1⟩) ((mem a).mp ha))
  simpa only [mem,Prod.swap_prod_mk] using topEnd hn (s:=s.map flip) (by simpa using size) lo'

private def weight (n : ℕ) (v : Fin 3 → ℚ) (p : P) : ℚ :=
  v 2 + (if p=(0,1) then v 0 else 0) + (if p=(n-1,0) then v 0 else 0) +
    (if p=(1,0) then v 1 else 0) + (if p=(0,n-1) then v 1 else 0) -
    (if p=(0,0) then n*v 2+v 0+v 1 else 0)

private theorem weight_balanced {n} (hn : 4≤n) (v : Fin 3 → ℚ) : balanced n (weight n v) := by
  intro s size lo
  have root : (0,0)∈s := by
    have pos : 0<s.card := by omega
    obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
    exact lo (show (0,0)≤p from ⟨Nat.zero_le _,Nat.zero_le _⟩) hp
  have top := topEnd (by omega : 2≤n) size lo
  have bot := bottomEnd (by omega : 2≤n) size lo
  simp only [weight,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,size,Finset.sum_ite_eq',
    root,if_true]
  by_cases h : (0,1)∈s <;> by_cases g : (1,0)∈s <;> simp_all

private def weights (n : ℕ) : (Fin 3 → ℚ) →ₗ[ℚ] (Cell n → ℚ) where
  toFun v p := weight n v p.val
  map_add' a b := by
    funext p
    simp only [weight,Pi.add_apply,mul_add]
    split_ifs <;> ring
  map_smul' t a := by
    funext p
    simp only [weight,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

private theorem lift_weight {n} (v : Fin 3 → ℚ) (p : P) (hp : p∈cells n) :
    liftW (weights n v) p = weight n v p := by simp [liftW,hp,weights]
private def toKernel {n : ℕ} (hn : 4≤n) :
    (Fin 3 → ℚ) →ₗ[ℚ] LinearMap.ker (incidence n).mulVecLin :=
  (weights n).codRestrict _ (by
    intro v
    apply LinearMap.mem_ker.mpr
    funext μ
    change (incidence n).mulVec (weights n v) μ = 0
    rw [sumCells,Finset.sum_congr rfl (fun p hp => lift_weight v p (allCells μ hp))]
    exact weight_balanced hn v μ.val (shape_iff.mp μ.property).1 (shape_iff.mp μ.property).2)

private def readW {n} (w : Cell n → ℚ) : Fin 3 → ℚ :=
  ![liftW w (0,1)-liftW w (1,1), liftW w (1,0)-liftW w (1,1),liftW w (1,1)]

private theorem atThree {n} (hn : 4≤n) (v : Fin 3 → ℚ) :
    liftW (weights n v) (0,1)=v 2+v 0 ∧ liftW (weights n v) (1,0)=v 2+v 1 ∧
    liftW (weights n v) (1,1)=v 2 := by
  have l : 1<n-1 := by omega
  have h1 : (0,1)∈cells n := inCells.mpr (by dsimp; omega)
  have h2 : (1,0)∈cells n := inCells.mpr (by dsimp; omega)
  have h3 : (1,1)∈cells n := inCells.mpr (by dsimp; omega)
  rw [lift_weight v _ h1,lift_weight v _ h2,lift_weight v _ h3]
  simp [weight,ne_of_lt l,ne_of_lt (lt_trans (by decide : 0<1) l)]

private theorem recovered {n} (hn : 4≤n) (v : Fin 3 → ℚ) :
    readW ((toKernel hn v).val) = v := by
  have hh := atThree hn v
  change readW (weights n v) = v
  funext i
  fin_cases i <;> simp [readW,hh.1,hh.2.1,hh.2.2]

private theorem kernelDim {n} (hn : 4≤n) :
    Module.finrank ℚ (LinearMap.ker (incidence n).mulVecLin) = 3 := by
  have inj : Function.Injective (toKernel hn) :=
    fun a b eq => (recovered hn a).symm.trans ((congrArg (fun x => readW x.val) eq).trans (recovered hn b))
  have surj : Function.Surjective (toKernel hn) := by
    intro w
    let v := readW w.val
    refine ⟨v,?_⟩
    let z := w-toKernel hn v
    have rz : readW z.val = 0 := by
      have diff (p : P) : liftW z.val p=liftW w.val p-liftW (weights n v) p := by
        by_cases mem : p∈cells n
        · simp [liftW,mem,z,toKernel]
        · simp [liftW,mem]
      have hh := atThree hn v
      funext i
      fin_cases i <;> simp [readW,diff,hh.1,hh.2.1,hh.2.2] <;> simp [v,readW] <;> ring
    have h1 := congrFun rz 0
    have h2 := congrFun rz 1
    have h3 := congrFun rz 2
    change liftW z.val (0,1)-liftW z.val (1,1)=0 at h1
    change liftW z.val (1,0)-liftW z.val (1,1)=0 at h2
    change liftW z.val (1,1)=0 at h3
    have all := zero_kernel hn (kernel_balanced z) (by linarith) (by linarith) h3
    apply Subtype.ext
    funext p
    have setting := all p.val p.property
    have cancel : w.val p-(toKernel hn v).val p=0 := by
      simpa [liftW,p.property,z] using setting
    exact (sub_eq_zero.mp cancel).symm
  have eqv := LinearEquiv.ofBijective (toKernel hn) ⟨inj,surj⟩
  rw [← eqv.finrank_eq]
  simp

/-- The admissible cells give the summatory divisor function. Exactly
three independent column relations occur at every size at least four. -/
theorem rank_formula {n : ℕ} (hn : 4≤n) :
    intersectionRank n + 3 = (cells n).card := by
  classical
  have eq := LinearMap.finrank_range_add_finrank_ker (incidence n).mulVecLin
  rw [kernelDim hn] at eq
  rw [gram]
  simpa [Matrix.rank] using eq

private theorem cellIncrement (n : ℕ) : (cells (n+1)).card=(cells n).card+(n+1).divisors.card := by
  classical
  let shell := (cells (n+1)).filter (fun p => (p.1+1)*(p.2+1)=n+1)
  have shellMem (p : P) : p∈shell ↔ (p.1+1)*(p.2+1)=n+1 := by
    simp [shell,inCells,and_iff_right_of_imp (fun e : (p.1+1)*(p.2+1)=n+1 => e.le)]
  let shift : P ↪ P := ⟨fun p => (p.1+1,p.2+1),by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    simpa using eq⟩
  have image : shell.map shift = (n+1).divisorsAntidiagonal := by
    ext q
    rw [mem_map,Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(shellMem p).mp hp,by omega⟩
    · rintro ⟨prod,_⟩
      rcases q with ⟨a,b⟩
      change a*b=n+1 at prod
      cases a with
      | zero => simp at prod
      | succ a =>
        cases b with
        | zero => simp at prod
        | succ b => exact ⟨(a,b),(shellMem _).mpr prod,rfl⟩
  have shellSize : shell.card=(n+1).divisors.card := by
    rw [← card_map shift, image, ← Nat.map_div_right_divisors,card_map]
  have dis : Disjoint (cells n) shell := by
    rw [Finset.disjoint_left]
    intro p hp hs
    have := inCells.mp hp
    have := (shellMem p).mp hs
    omega
  have union : cells n ∪ shell = cells (n+1) := by
    ext p
    rw [mem_union,inCells,shellMem,inCells]
    omega
  rw [← union,Finset.card_union_of_disjoint dis,shellSize]

theorem corrected {n : ℕ} (hn : 4≤n) :
    intersectionRank (n+1) - intersectionRank n = (n+1).divisors.card := by
  have a := rank_formula hn
  have b := rank_formula (n:=n+1) (by omega)
  have c := cellIncrement n
  omega

end FerrersProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290959.main) := by
  intro claim
  have bad := (FerrersProof.corrected (n:=4) (by decide)).symm.trans (claim 4 (by decide))
  exact (show (5:ℕ).divisors.card ≠ (6:ℕ).divisors.card by decide +kernel) bad
