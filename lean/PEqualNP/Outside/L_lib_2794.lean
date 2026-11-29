import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2794_aux

namespace Grid2793
abbrev Grid (m : ℕ) := Fin m × Fin m

def adjacentIndex {m : ℕ} (a b : Fin m) :=
  a.val+1 = b.val ∨ b.val+1 = a.val

def adj {m : ℕ} (v w : Grid m) :=
  (v.1 = w.1 ∧ adjacentIndex v.2 w.2) ∨ (v.2 = w.2 ∧ adjacentIndex v.1 w.1)

theorem adjSwap {m : ℕ} (v w : Grid m) : adj v.swap w.swap ↔ adj v w := by
  exact or_comm

def intervalIndex {m s : ℕ} (a : Fin (m/s)) (t : Fin s) : Fin m :=
  ⟨a.val*s+t.val, by
    calc
      a.val*s+t.val < (a.val+1)*s := by rw [Nat.add_mul,one_mul]; exact Nat.add_lt_add_left t.isLt _
      _ ≤ (m/s)*s := Nat.mul_le_mul_right _ a.isLt
      _ ≤ m := Nat.div_mul_le_self _ _⟩

def span {m s : ℕ} (a : Fin (m/s)) : Finset (Fin m) :=
  Finset.univ.image (intervalIndex a)

theorem intervalInject {m s : ℕ} (a : Fin (m/s)) : Function.Injective (intervalIndex a) := by
  intro i j eq
  apply Fin.ext
  have val := congrArg Fin.val eq
  change a.val*s+i.val = a.val*s+j.val at val
  omega

theorem spanCard {m s : ℕ} (a : Fin (m/s)) : (span a).card = s := by
  rw [span,Finset.card_image_of_injective _ (intervalInject a),Finset.card_univ,Fintype.card_fin]

theorem spanMem {m s : ℕ} {a : Fin (m/s)} {i : Fin m} :
    i ∈ span a ↔ a.val*s ≤ i.val ∧ i.val < (a.val+1)*s := by
  rw [show (a.val+1)*s = a.val*s+s by rw [Nat.add_mul,one_mul]]
  constructor
  · intro hi
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp hi
    have v := congrArg Fin.val e
    change a.val*s+t.val = i.val at v
    have := t.isLt
    omega
  · rintro ⟨lo,hi⟩
    let t : Fin s := ⟨i.val-a.val*s,by omega⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,Fin.ext ?_⟩
    change a.val*s+(i.val-a.val*s) = i.val
    omega

theorem convexSpan {m s : ℕ} (a : Fin (m/s)) {i j k : Fin m}
    (hi : i ∈ span a) (hj : j ∈ span a) (ij : i ≤ k) (jk : k ≤ j) :
    k ∈ span a := by
  change i.val ≤ k.val at ij
  change k.val ≤ j.val at jk
  exact spanMem.mpr ⟨(spanMem.mp hi).1.trans ij,jk.trans_lt (spanMem.mp hj).2⟩

theorem spanDisjoint {m s : ℕ} {a b : Fin (m/s)} (ne : a ≠ b) :
    Disjoint (span a) (span b) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨loA,hiA⟩ := spanMem.mp hi
  obtain ⟨loB,hiB⟩ := spanMem.mp hj
  rcases lt_or_gt_of_ne ne with ab | ba
  · exact (not_le_of_gt hiA) ((Nat.mul_le_mul_right s ab).trans loB)
  · exact (not_le_of_gt hiB) ((Nat.mul_le_mul_right s ba).trans loA)

def badInTile {m s : ℕ} (D : Finset (Grid m)) (a : Grid (m/s)) :=
  D ∩ ((span a.1) ×ˢ (span a.2))

theorem badDisjoint {m s : ℕ} (D : Finset (Grid m)) {a b : Grid (m/s)} (ne : a ≠ b) :
    Disjoint (badInTile D a) (badInTile D b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,q⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hx).2
  obtain ⟨p',q'⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hy).2
  have e1 : a.1 = b.1 := by
    by_contra h
    exact Finset.disjoint_left.mp (spanDisjoint h) p p'
  have e2 : a.2 = b.2 := by
    by_contra h
    exact Finset.disjoint_left.mp (spanDisjoint h) q q'
  exact ne (Prod.ext e1 e2)

theorem tileSparse {m s q : ℕ} (D : Finset (Grid m)) (small : D.card < (s-q+1)*(m/s)^2) :
    ∃ a : Grid (m/s), (badInTile D a).card < s-q+1 := by
  classical
  by_contra no
  let tiles : Finset (Grid (m/s)) := Finset.univ
  have pair : (tiles : Set (Grid (m/s))).PairwiseDisjoint (badInTile D) :=
    fun _ _ _ _ ne => badDisjoint D ne
  have coverage : tiles.biUnion (badInTile D) ⊆ D := by
    intro x hx
    obtain ⟨a,ma,mx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp mx).1
  have card : (tiles.biUnion (badInTile D)).card = ∑ a ∈ tiles, (badInTile D a).card :=
    Finset.card_biUnion pair
  have lower : (∑ _ ∈ tiles, (s-q+1)) ≤ ∑ a ∈ tiles, (badInTile D a).card :=
    Finset.sum_le_sum (fun a _ => le_of_not_gt (fun ha => no ⟨a,ha⟩))
  have size : tiles.card = (m/s)^2 := by simp [tiles,Fintype.card_prod,Fintype.card_fin,pow_two]
  rw [Finset.sum_const_nat (fun _ _ => rfl), size, Nat.mul_comm] at lower
  exact (not_le_of_gt small) (lower.trans (card.symm ▸ Finset.card_le_card coverage))

theorem chooseClean {α β : Type*} [DecidableEq α] (Q : Finset α) (B : Finset β)
    (f : β → α) (n s : ℕ) (qc : Q.card = s) (ns : n ≤ s)
    (few : B.card < s-n+1) (room : B.image f ⊆ Q) :
    ∃ R : Finset α, R.card = n ∧ R ⊆ Q ∧ Disjoint R (B.image f) := by
  classical
  have im := Finset.card_image_le (s:=B) (f:=f)
  have size : n ≤ (Q \ B.image f).card := by
    rw [Finset.card_sdiff_of_subset room,qc]
    omega
  obtain ⟨R,sub,sz⟩ := Finset.exists_subset_card_eq size
  refine ⟨R,sz,sub.trans Finset.sdiff_subset,Finset.disjoint_left.mpr ?_⟩
  intro i iR iB
  exact (Finset.mem_sdiff.mp (sub iR)).2 iB

theorem tileClean {m s q : ℕ} (D : Finset (Grid m)) (qs : q ≤ s) (small : D.card < (s-q+1)*(m/s)^2) :
    ∃ a : Grid (m/s), ∃ rows cols : Finset (Fin m), rows.card=q ∧ cols.card=q ∧
      rows ⊆ span a.1 ∧ cols ⊆ span a.2 ∧
      (∀ i ∈ rows, ∀ j ∈ span a.2, (i,j) ∉ D) ∧
      ∀ j ∈ cols, ∀ i ∈ span a.1, (i,j) ∉ D := by
  obtain ⟨a,few⟩ := tileSparse D small
  let B := badInTile D a
  have proj1 : B.image Prod.fst ⊆ span a.1 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).1
  have proj2 : B.image Prod.snd ⊆ span a.2 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).2
  obtain ⟨R,rc,rs,rd⟩ := chooseClean (span a.1) B Prod.fst q s (spanCard a.1) qs few proj1
  obtain ⟨C,cc,cs,cd⟩ := chooseClean (span a.2) B Prod.snd q s (spanCard a.2) qs few proj2
  refine ⟨a,R,C,rc,cc,rs,cs,?_,?_⟩
  · intro i ri j js ij
    have b : (i,j) ∈ B := Finset.mem_inter.mpr ⟨ij,Finset.mem_product.mpr ⟨rs ri,js⟩⟩
    exact Finset.disjoint_left.mp rd ri (Finset.mem_image_of_mem _ b)
  · intro j cj i is ij
    have b : (i,j) ∈ B := Finset.mem_inter.mpr ⟨ij,Finset.mem_product.mpr ⟨is,cs cj⟩⟩
    exact Finset.disjoint_left.mp cd cj (Finset.mem_image_of_mem _ b)

theorem lineEdge {m : ℕ} (L : Finset (Fin m)) (v : Fin m → Prop)
    (convex : ∀ a b c, a ∈ L → b ∈ L → a ≤ c → c ≤ b → c ∈ L)
    {i j : Fin m} (il : i ∈ L) (jl : j ∈ L) (yes : v i) (no : ¬v j) :
    ∃ a ∈ L, ∃ b ∈ L, v a ∧ ¬v b ∧ adjacentIndex a b := by
  classical
  by_contra absent
  have localEq (a b : Fin m) (ha : a ∈ L) (hb : b ∈ L) (step : a.val+1 = b.val) : v a ↔ v b := by
    constructor <;> intro on <;> by_contra off
    · exact absent ⟨a,ha,b,hb,on,off,Or.inl step⟩
    · exact absent ⟨b,hb,a,ha,on,off,Or.inr step⟩
  have globalEq (d : ℕ) (a b : Fin m) (ha : a ∈ L) (hb : b ∈ L) (step : b.val = a.val+d) : v a ↔ v b := by
    induction d generalizing a with
    | zero =>
      have e : b = a := Fin.ext (by omega)
      simp [e]
    | succ d ih =>
      let c : Fin m := ⟨a.val+1,by have := b.isLt; omega⟩
      have cl : c ∈ L := convex a b c ha hb (by change a.val ≤ a.val+1; omega)
        (by change a.val+1 ≤ b.val; omega)
      exact (localEq a c ha cl rfl).trans (ih c cl (by change b.val = (a.val+1)+d; omega))
  rcases le_total i.val j.val with le | le
  · exact no ((globalEq (j.val-i.val) i j il jl (by omega)).mp yes)
  · exact no ((globalEq (i.val-j.val) j i jl il (by omega)).mpr yes)

theorem largeParity {m : ℕ} (I : Finset (Fin m)) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ i ∈ J, ∀ j ∈ J, i.val % 2 = j.val % 2 := by
  let E := I.filter (fun i => i.val % 2 = 0)
  let O := I.filter (fun i => i.val % 2 ≠ 0)
  have split' : E.card + O.card = I.card := Finset.card_filter_add_card_filter_not
    (s:=I) (p:=fun i => i.val % 2 = 0)
  by_cases large : O.card ≤ E.card
  · refine ⟨E,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  · refine ⟨O,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj
    have ni := (Finset.mem_filter.mp hi).2
    have nj := (Finset.mem_filter.mp hj).2
    omega

def hasMatching {m : ℕ} (D S : Finset (Grid m)) (q : ℕ) :=
  ∃ e : ℕ, q ≤ 6*e ∧ ∃ ends : Bool × Fin e → Grid m,
    Function.Injective ends ∧
    (∀ p, ends p ∉ D ∧ (ends p ∈ S ↔ p.1 = true)) ∧
    ∀ p t, adj (ends p) (ends t) ↔ p.2 = t.2 ∧ p.1 ≠ t.1

theorem rowMatching {m q : ℕ} (D S : Finset (Grid m)) (I : Finset (Fin m))
    (large : q ≤ 3*I.card)
    (each : ∀ i ∈ I, ∃ a b : Fin m,
      (i,a) ∉ D ∧ (i,b) ∉ D ∧ (i,a) ∈ S ∧ (i,b) ∉ S ∧ adjacentIndex a b) :
    hasMatching D S q := by
  classical
  obtain ⟨J,sub,sz,par⟩ := largeParity I
  let ix := J.equivFin.symm
  let R (j : Fin J.card) : Fin m := (ix j).val
  have inj : Function.Injective R := fun _ _ e => ix.injective (Subtype.ext e)
  have ri (j : Fin J.card) : R j ∈ I := sub (ix j).property
  choose A B aD bD aS bS ab using fun j => each (R j) (ri j)
  let pair (p : Bool × Fin J.card) : Grid m := (R p.2,if p.1 then A p.2 else B p.2)
  have signs (p : Bool × Fin J.card) : pair p ∉ D ∧ (pair p ∈ S ↔ p.1 = true) := by
    obtain ⟨b,j⟩ := p
    cases b
    · simp [pair,bD,bS]
    · simp [pair,aD,aS]
  refine ⟨J.card,by omega,pair,?_,signs,?_⟩
  · intro p t eq
    have one : p.2 = t.2 := inj (congrArg Prod.fst eq)
    have two : p.1 = t.1 := by
      have eq' : p.1 = true ↔ t.1 = true := (signs p).2.symm.trans (eq ▸ (signs t).2)
      exact Bool.eq_iff_iff.mpr eq'
    exact Prod.ext two one
  · intro p t
    constructor
    · intro near
      have same : p.2 = t.2 := by
        rcases near with h | h
        · exact inj h.1
        · obtain ⟨_,h⟩ := h
          have e := par (R p.2) (ix p.2).property (R t.2) (ix t.2).property
          change adjacentIndex (R p.2) (R t.2) at h
          unfold adjacentIndex at h
          omega
      refine ⟨same,?_⟩
      intro sameBool
      have eq := Prod.ext sameBool same
      subst t
      rcases near with ⟨_,h⟩ | ⟨_,h⟩ <;> unfold adjacentIndex at h <;> omega
    · rintro ⟨same,ne⟩
      obtain ⟨bp,i⟩ := p
      obtain ⟨bt,j⟩ := t
      change i = j at same
      subst j
      left
      refine ⟨rfl,?_⟩
      have ok := ab i
      cases bp <;> cases bt <;> simp [pair,adjacentIndex] at ok ne ⊢
      · exact ok.symm
      · exact ok

theorem transposeMatching {m q : ℕ} {D S : Finset (Grid m)}
    (hh : hasMatching (D.image Prod.swap) (S.image Prod.swap) q) :
    hasMatching D S q := by
  obtain ⟨e,he,b,inj,rs,adjacent⟩ := hh
  have inImage (W : Finset (Grid m)) (v : Grid m) : v ∈ W.image Prod.swap ↔ v.swap ∈ W := by
    constructor
    · intro hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      simpa using ha
    · intro hv
      exact Finset.mem_image.mpr ⟨v.swap,hv,Prod.swap_swap v⟩
  refine ⟨e,he,fun p => (b p).swap,?_,?_,?_⟩
  · intro p t eq
    exact inj (by simpa using congrArg Prod.swap eq)
  · intro p
    have eq := rs p
    rwa [inImage D,inImage S] at eq
  · intro p t
    exact (adjSwap (b p) (b t)).trans (adjacent p t)

section Marks
variable {m : ℕ} (R C : Finset (Fin m)) (S : Finset (Grid m))

def onRow (i : Fin m) := C.filter (fun j => (i,j) ∈ S)

def mixed : Finset (Fin m) :=
  R.filter (fun i => (∃ j ∈ C, (i,j) ∈ S) ∧ (∃ j ∈ C, (i,j) ∉ S))

theorem rowCount :
    ((R ×ˢ C) ∩ S).card = ∑ i ∈ R, (onRow C S i).card := by
  let F (i : Fin m) := ({i} : Finset (Fin m)) ×ˢ onRow C S i
  have pair : (R : Set (Fin m)).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x h h'
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp h).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp h').1))
  have dom : R.biUnion F = (R ×ˢ C) ∩ S := by
    apply Finset.ext
    rintro ⟨i,j⟩
    simp only [F,onRow,Finset.mem_biUnion,Finset.mem_product,
      Finset.mem_singleton,Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨p,hp,e,hj,hs⟩
      exact ⟨⟨e.symm ▸ hp,hj⟩,e.symm ▸ hs⟩
    · rintro ⟨⟨ir,jc⟩,ij⟩
      exact ⟨i,ir,rfl,jc,ij⟩
  rw [← dom,Finset.card_biUnion pair]
  simp [F]

theorem fullRow (q : ℕ) (qc : C.card=q) (few : 3*(mixed R C S).card < q)
    (many : q^2 ≤ 3*((R ×ˢ C) ∩ S).card) :
    ∃ i ∈ R, ∀ j ∈ C, (i,j) ∈ S := by
  classical
  by_contra no
  have onZero (i : Fin m) (ir : i ∈ R) (off : i ∉ mixed R C S) :
      (onRow C S i).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro ⟨j,jm⟩
    obtain ⟨jc,js⟩ := Finset.mem_filter.mp jm
    have ne : ∃ t ∈ C, (i,t) ∉ S := by
      by_contra no'
      exact no ⟨i,ir,fun t tc => by by_contra ts; exact no' ⟨t,tc,ts⟩⟩
    exact off (Finset.mem_filter.mpr ⟨ir,⟨j,jc,js⟩,ne⟩)
  have same : (∑ i ∈ mixed R C S, (onRow C S i).card) =
      ∑ i ∈ R, (onRow C S i).card := Finset.sum_subset (Finset.filter_subset _ _) onZero
  have ub : ((R ×ˢ C) ∩ S).card ≤ (mixed R C S).card * q := by
    rw [rowCount,← same]
    calc
      _ ≤ ∑ _ ∈ mixed R C S, q := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.card_filter_le _ _).trans_eq qc
      _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
  have hlt : 3*(mixed R C S).card*q < q*q := Nat.mul_lt_mul_of_pos_right few (by omega)
  have hu : 3*((R ×ˢ C) ∩ S).card ≤ 3*(mixed R C S).card*q := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ub
  rw [pow_two] at many
  omega

theorem mixedCompl : mixed R C Sᶜ = mixed R C S := by
  apply Finset.ext
  intro i
  simp only [mixed,Finset.mem_filter,Finset.mem_compl,not_not, and_comm]

theorem markSplit (q : ℕ) (rc : R.card=q) (cc : C.card=q) :
    ((R ×ˢ C) ∩ S).card + ((R ×ˢ C) ∩ Sᶜ).card = q^2 := by
  have fi (P : Finset (Grid m)) : (R ×ˢ C).filter (fun a => a ∈ P) = (R ×ˢ C) ∩ P := by
    apply Finset.ext
    intro a
    exact Finset.mem_filter.trans Finset.mem_inter.symm
  have co : ((R ×ˢ C).filter (fun a => a ∉ S)) = (R ×ˢ C) ∩ Sᶜ := by
    apply Finset.ext
    intro a
    simp
  rw [← fi,← co,Finset.card_filter_add_card_filter_not,Finset.card_product,rc,cc,pow_two]

end Marks

theorem tileMatching {m s q : ℕ} (D S : Finset (Grid m)) (a : Grid (m/s))
    (R C : Finset (Fin m)) (rc : R.card=q) (cc : C.card=q)
    (rsub : R ⊆ span a.1) (csub : C ⊆ span a.2)
    (cleanR : ∀ i ∈ R, ∀ j ∈ span a.2, (i,j) ∉ D)
    (cleanC : ∀ j ∈ C, ∀ i ∈ span a.1, (i,j) ∉ D)
    (lower : q^2 ≤ 3*((R ×ˢ C) ∩ S).card)
    (upper : 3*((R ×ˢ C) ∩ S).card ≤ 2*q^2) :
    hasMatching D S q := by
  classical
  by_cases many : q ≤ 3*(mixed R C S).card
  · apply rowMatching D S (mixed R C S) many
    intro i im
    obtain ⟨ir,⟨j,jc,yes⟩,⟨k,kc,no⟩⟩ := Finset.mem_filter.mp im
    obtain ⟨b,hb,c,hc,bs,cs,edge⟩ := lineEdge (span a.2) (fun j => (i,j) ∈ S)
      (fun _ _ _ => convexSpan a.2) (csub jc) (csub kc) yes no
    exact ⟨b,c,cleanR i ir b hb,cleanR i ir c hc,bs,cs,edge⟩
  · have few : 3 * (mixed R C S).card < q := lt_of_not_ge many
    obtain ⟨i,ir,on⟩ := fullRow R C S q cc few lower
    have split' := markSplit R C S q rc cc
    have lower' : q^2 ≤ 3*((R ×ˢ C) ∩ Sᶜ).card := by omega
    have few' : 3 * (mixed R C Sᶜ).card < q := by rwa [mixedCompl]
    obtain ⟨k,kr,off⟩ := fullRow R C Sᶜ q cc few' lower'
    apply transposeMatching
    apply rowMatching (D.image Prod.swap) (S.image Prod.swap) C (by omega)
    intro j jc
    obtain ⟨b,hb,c,hc,bs,cs,edge⟩ := lineEdge (span a.1) (fun i => (i,j) ∈ S)
      (fun _ _ _ => convexSpan a.1) (rsub ir) (rsub kr) (on j jc) (Finset.mem_compl.mp (off j jc))
    have img (M : Finset (Grid m)) (t : Fin m) :
        (j,t) ∈ M.image Prod.swap ↔ (t,j) ∈ M := by
      constructor
      · intro w
        obtain ⟨p,hp,he⟩ := Finset.mem_image.mp w
        exact (show p = (t,j) from by simpa using congrArg Prod.swap he) ▸ hp
      · intro w
        exact Finset.mem_image.mpr ⟨(t,j),w,rfl⟩
    exact ⟨b,c,fun w => cleanC j jc b hb ((img D b).mp w),fun w => cleanC j jc c hc ((img D c).mp w),
      (img S b).mpr bs,fun w => cs ((img S c).mp w),edge⟩

theorem fixedSites {m s q : ℕ} (qs : q ≤ s) (D : Finset (Grid m))
    (small : D.card < (s-q+1)*(m/s)^2) :
    ∃ rows cols : Finset (Fin m), rows.card=q ∧ cols.card=q ∧ Disjoint (rows ×ˢ cols) D ∧
      ∀ S : Finset (Grid m), q^2 ≤ 3*((rows ×ˢ cols) ∩ S).card →
        3*((rows ×ˢ cols) ∩ S).card ≤ 2*q^2 → hasMatching D S q := by
  obtain ⟨a,R,C,rc,cc,rs,cs,cr,cl⟩ := tileClean D qs small
  refine ⟨R,C,rc,cc,Finset.disjoint_left.mpr ?_,fun S => tileMatching D S a R C rc cc rs cs cr cl⟩
  intro z hz hD
  obtain ⟨r,c⟩ := Finset.mem_product.mp hz
  exact cr z.1 r z.2 (cs c) hD

end Grid2793

namespace Tree2875
def subAt {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j : Fin N) : Finset (Fin N) :=
  match hop : op j with
  | Sum.inl _ => {j}
  | Sum.inr (a, b) =>
    have ha : a.val < j.val := (hdag j a b hop).1
    have hb : b.val < j.val := (hdag j a b hop).2
    insert j (subAt op hdag a ∪ subAt op hdag b)
termination_by j.val

lemma subAt_inl {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j : Fin N) (z : K) (h : op j = Sum.inl z) :
    subAt op hdag j = {j} := by
  rw [subAt]; split <;> simp_all

lemma subAt_inr {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j a b : Fin N) (h : op j = Sum.inr (a, b)) :
    subAt op hdag j = insert j (subAt op hdag a ∪ subAt op hdag b) := by
  rw [subAt]; split <;> simp_all

lemma subAt_self {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j : Fin N) : j ∈ subAt op hdag j := by
  cases hop : op j with
  | inl z => rw [subAt_inl op hdag j z hop]; simp
  | inr p => rw [subAt_inr op hdag j p.1 p.2 hop]; simp

lemma subAt_le {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ j : Fin N, j.val = m → ∀ k ∈ subAt op hdag j, k.val ≤ j.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm k hk
    cases hop : op j with
    | inl z =>
      rw [subAt_inl op hdag j z hop, Finset.mem_singleton] at hk
      subst hk; exact le_rfl
    | inr p =>
      rw [subAt_inr op hdag j p.1 p.2 hop, Finset.mem_insert, Finset.mem_union] at hk
      have hlt := hdag j p.1 p.2 hop
      rcases hk with rfl | hka | hkb
      · exact le_rfl
      · have := ih p.1.val (by omega) p.1 rfl k hka; omega
      · have := ih p.2.val (by omega) p.2 rfl k hkb; omega

lemma subAt_down {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ j : Fin N, j.val = m → ∀ p ∈ subAt op hdag j,
      ∀ a b, op p = Sum.inr (a, b) → a ∈ subAt op hdag j ∧ b ∈ subAt op hdag j := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm p hp a b hop_p
    cases hop : op j with
    | inl z =>
      rw [subAt_inl op hdag j z hop, Finset.mem_singleton] at hp
      subst hp; rw [hop] at hop_p; cases hop_p
    | inr pr =>
      rw [subAt_inr op hdag j pr.1 pr.2 hop] at hp ⊢
      have hlt := hdag j pr.1 pr.2 hop
      simp only [Finset.mem_insert, Finset.mem_union] at hp ⊢
      rcases hp with rfl | hpa | hpb
      · rw [hop] at hop_p; cases hop_p
        exact ⟨Or.inr (Or.inl (subAt_self op hdag a)), Or.inr (Or.inr (subAt_self op hdag b))⟩
      · have ⟨ha, hb⟩ := ih pr.1.val (by omega) pr.1 rfl p hpa a b hop_p
        exact ⟨Or.inr (Or.inl ha), Or.inr (Or.inl hb)⟩
      · have ⟨ha, hb⟩ := ih pr.2.val (by omega) pr.2 rfl p hpb a b hop_p
        exact ⟨Or.inr (Or.inr ha), Or.inr (Or.inr hb)⟩

lemma subAt_trans {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ x : Fin N, x.val = m → ∀ y : Fin N, x ∈ subAt op hdag y →
      subAt op hdag x ⊆ subAt op hdag y := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hxm y hxy k hk
    cases hop : op x with
    | inl z =>
      rw [subAt_inl op hdag x z hop, Finset.mem_singleton] at hk
      subst hk; exact hxy
    | inr p =>
      rw [subAt_inr op hdag x p.1 p.2 hop, Finset.mem_insert, Finset.mem_union] at hk
      have hlt := hdag x p.1 p.2 hop
      have ⟨ha, hb⟩ := subAt_down op hdag y.val y rfl x hxy p.1 p.2 hop
      rcases hk with rfl | hka | hkb
      · exact hxy
      · exact ih p.1.val (by omega) p.1 rfl y ha hka
      · exact ih p.2.val (by omega) p.2 rfl y hb hkb

lemma subAt_parent_in {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ j : Fin N, j.val = m → ∀ i ∈ subAt op hdag j, i ≠ j →
      ∃ p ∈ subAt op hdag j, ∃ a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm i hi hij
    cases hop : op j with
    | inl z =>
      rw [subAt_inl op hdag j z hop, Finset.mem_singleton] at hi
      exact absurd hi hij
    | inr pr =>
      rw [subAt_inr op hdag j pr.1 pr.2 hop] at hi ⊢
      have hlt := hdag j pr.1 pr.2 hop
      simp only [Finset.mem_insert, Finset.mem_union] at hi
      rcases hi with rfl | hia | hib
      · exact absurd rfl hij
      · by_cases hia' : i = pr.1
        · exact ⟨j, by simp, pr.1, pr.2, hop, Or.inl hia'⟩
        · obtain ⟨p, hp, a, b, hop_p, hab⟩ := ih pr.1.val (by omega) pr.1 rfl i hia hia'
          exact ⟨p, by simp [hp], a, b, hop_p, hab⟩
      · by_cases hib' : i = pr.2
        · exact ⟨j, by simp, pr.1, pr.2, hop, Or.inr hib'⟩
        · obtain ⟨p, hp, a, b, hop_p, hab⟩ := ih pr.2.val (by omega) pr.2 rfl i hib hib'
          exact ⟨p, by simp [hp], a, b, hop_p, hab⟩

open Classical in
lemma tree_props {K : Type*} {N : ℕ} (hN : 0 < N) (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      (if i.val + 1 = N then 0 else 1)) :
    let hdag2 := fun j a b h => ⟨(hdag j a b h).1, (hdag j a b h).2.1⟩
    let sub := subAt op hdag2
    (∀ j : Fin N, (Finset.univ.filter (fun i : Fin N => ∃ p a b,
      op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ sub j ↔ p ∉ sub j))).card ≤ 1) ∧
    (∀ i j : Fin N, sub i ⊆ sub j ∨ sub j ⊆ sub i ∨ Disjoint (sub i) (sub j)) ∧
    (∀ j a b : Fin N, op j = Sum.inr (a, b) → Disjoint (sub a) (sub b)) ∧
    (sub ⟨N - 1, by omega⟩ = Finset.univ) := by
  intro hdag2 sub
  have hpar_uniq : ∀ i p1 p2 : Fin N,
      (∃ a b, op p1 = Sum.inr (a, b) ∧ (i = a ∨ i = b)) →
      (∃ a b, op p2 = Sum.inr (a, b) ∧ (i = a ∨ i = b)) → p1 = p2 := by
    intro i p1 p2 h1 h2
    have hc := hpar i
    have hle1 : (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card ≤ 1 := by
      split_ifs at hc <;> omega
    exact Finset.card_le_one.mp hle1
      p1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p1, h1⟩)
      p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p2, h2⟩)
  have hpar_ex : ∀ i : Fin N, i.val + 1 < N → ∃ p : Fin N, ∃ a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) := by
    intro i hi
    have hc := hpar i
    rw [if_neg (by omega)] at hc
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card by omega)
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  have hbd_le : ∀ j : Fin N, (Finset.univ.filter (fun i : Fin N => ∃ p a b,
      op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ sub j ↔ p ∉ sub j))).card ≤ 1 := by
    intro j
    have hsub1 : Finset.univ.filter (fun i : Fin N => ∃ p a b,
        op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ sub j ↔ p ∉ sub j)) ⊆ {j} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      obtain ⟨p, a, b, hop_p, hiab, hiff⟩ := hi
      have hi_in : i ∈ sub j := by
        by_contra hi_out
        have hp_in : p ∈ sub j := by
          by_contra hp_out; exact hi_out (hiff.mpr hp_out)
        have ⟨ha, hb⟩ := subAt_down op hdag2 j.val j rfl p hp_in a b hop_p
        rcases hiab with rfl | rfl
        · exact hi_out ha
        · exact hi_out hb
      have hp_out : p ∉ sub j := hiff.mp hi_in
      by_contra hij
      obtain ⟨q, hq_in, a', b', hop_q, hiab'⟩ := subAt_parent_in op hdag2 j.val j rfl i hi_in hij
      have hpq : p = q := hpar_uniq i p q ⟨a, b, hop_p, hiab⟩ ⟨a', b', hop_q, hiab'⟩
      exact hp_out (hpq ▸ hq_in)
    exact le_trans (Finset.card_le_card hsub1) (by simp)
  have hlam : ∀ i j : Fin N, sub i ⊆ sub j ∨ sub j ⊆ sub i ∨ Disjoint (sub i) (sub j) := by
    intro i j
    by_cases hne : (sub i ∩ sub j).Nonempty
    · obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (sub i ∩ sub j) Fin.val hne
      have hki : k ∈ sub i := (Finset.mem_inter.mp hk_mem).1
      have hkj : k ∈ sub j := (Finset.mem_inter.mp hk_mem).2
      by_cases h1 : k = i
      · subst h1; exact Or.inl (subAt_trans op hdag2 k.val k rfl j hkj)
      · by_cases h2 : k = j
        · subst h2; exact Or.inr (Or.inl (subAt_trans op hdag2 k.val k rfl i hki))
        · exfalso
          obtain ⟨p1, hp1, a1, b1, hop1, hab1⟩ := subAt_parent_in op hdag2 i.val i rfl k hki h1
          obtain ⟨p2, hp2, a2, b2, hop2, hab2⟩ := subAt_parent_in op hdag2 j.val j rfl k hkj h2
          have hp12 : p1 = p2 := hpar_uniq k p1 p2 ⟨a1, b1, hop1, hab1⟩ ⟨a2, b2, hop2, hab2⟩
          have hp1_in : p1 ∈ sub i ∩ sub j := Finset.mem_inter.mpr ⟨hp1, hp12 ▸ hp2⟩
          have hle := hk_max p1 hp1_in
          have hlt := hdag p1 a1 b1 hop1
          rcases hab1 with rfl | rfl <;> omega
    · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)))
  have hdisj : ∀ j a b : Fin N, op j = Sum.inr (a, b) → Disjoint (sub a) (sub b) := by
    intro j a b hop
    have hlt := hdag j a b hop
    rcases hlam a b with hab | hba | hd
    · exfalso
      have ha_in : a ∈ sub b := hab (subAt_self op hdag2 a)
      obtain ⟨p, hp, a', b', hop_p, hiab'⟩ := subAt_parent_in op hdag2 b.val b rfl a ha_in hlt.2.2
      have hpj : p = j := hpar_uniq a p j ⟨a', b', hop_p, hiab'⟩ ⟨a, b, hop, Or.inl rfl⟩
      have hple := subAt_le op hdag2 b.val b rfl p hp
      rw [hpj] at hple; omega
    · exfalso
      have hb_in : b ∈ sub a := hba (subAt_self op hdag2 b)
      obtain ⟨p, hp, a', b', hop_p, hiab'⟩ := subAt_parent_in op hdag2 a.val a rfl b hb_in hlt.2.2.symm
      have hpj : p = j := hpar_uniq b p j ⟨a', b', hop_p, hiab'⟩ ⟨a, b, hop, Or.inr rfl⟩
      have hple := subAt_le op hdag2 a.val a rfl p hp
      rw [hpj] at hple; omega
    · exact hd
  have hroot : sub ⟨N - 1, by omega⟩ = Finset.univ := by
    have hup : ∀ d : ℕ, ∀ i : Fin N, N - 1 - i.val = d → i ∈ sub ⟨N - 1, by omega⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hid
        by_cases hlast : i.val + 1 = N
        · have heq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact subAt_self op hdag2 _
        · obtain ⟨p, a, b, hop_p, hiab⟩ := hpar_ex i (by omega)
          have hlt := hdag p a b hop_p
          have hip : i.val < p.val := by rcases hiab with rfl | rfl <;> omega
          have hp_in : p ∈ sub ⟨N - 1, by omega⟩ := ih (N - 1 - p.val) (by omega) p rfl
          have ⟨ha, hb⟩ := subAt_down op hdag2 (N - 1) ⟨N - 1, by omega⟩ rfl p hp_in a b hop_p
          rcases hiab with rfl | rfl
          · exact ha
          · exact hb
    ext i; simp only [Finset.mem_univ, iff_true]
    exact hup (N - 1 - i.val) i rfl
  exact ⟨hbd_le, hlam, hdisj, hroot⟩

inductive EvalTree (K Z : Type*) where
  | leaf (z : K) (rd : Bool → Z)
  | node (l r : EvalTree K Z) (mg : Z → Z → Z)

def EvalTree.size {K Z : Type*} : EvalTree K Z → ℕ
  | .leaf _ _ => 1
  | .node l r _ => l.size + r.size + 1

lemma EvalTree.size_pos {K Z : Type*} (t : EvalTree K Z) : 0 < t.size := by
  cases t <;> simp [EvalTree.size]

def EvalTree.leafCount {K Z : Type*} [DecidableEq K] : EvalTree K Z → K → ℕ
  | .leaf z' _, z => if z' = z then 1 else 0
  | .node l r _, z => l.leafCount z + r.leafCount z

def EvalTree.eval {K Z : Type*} : EvalTree K Z → (K → Bool) → Z
  | .leaf z rd, bits => rd (bits z)
  | .node l r mg, bits => mg (l.eval bits) (r.eval bits)

def EvalTree.opOf {K Z : Type*} : (t : EvalTree K Z) → Fin t.size → K ⊕ (Fin t.size × Fin t.size)
  | .leaf z _, _ => Sum.inl z
  | .node l r _, i =>
    if h1 : i.val < l.size then
      (l.opOf ⟨i.val, h1⟩).map id (fun p =>
        (⟨p.1.val, by dsimp [EvalTree.size]; omega⟩, ⟨p.2.val, by dsimp [EvalTree.size]; omega⟩))
    else if h2 : i.val < l.size + r.size then
      (r.opOf ⟨i.val - l.size, by omega⟩).map id (fun p =>
        (⟨p.1.val + l.size, by dsimp [EvalTree.size]; omega⟩,
         ⟨p.2.val + l.size, by dsimp [EvalTree.size]; omega⟩))
    else
      Sum.inr (⟨l.size - 1, by have := l.size_pos; dsimp [EvalTree.size]; omega⟩,
               ⟨l.size + r.size - 1, by have := l.size_pos; have := r.size_pos; dsimp [EvalTree.size]; omega⟩)

def EvalTree.readBitOf {K Z : Type*} [Inhabited Z] : (t : EvalTree K Z) → Fin t.size → Bool → Z
  | .leaf _ rd, _ => rd
  | .node l r _, i =>
    if h1 : i.val < l.size then l.readBitOf ⟨i.val, h1⟩
    else if h2 : i.val < l.size + r.size then r.readBitOf ⟨i.val - l.size, by omega⟩
    else fun _ => default

def EvalTree.mergeOf {K Z : Type*} [Inhabited Z] : (t : EvalTree K Z) → Fin t.size → Z → Z → Z
  | .leaf _ _, _ => fun _ _ => default
  | .node l r mg, i =>
    if h1 : i.val < l.size then l.mergeOf ⟨i.val, h1⟩
    else if h2 : i.val < l.size + r.size then r.mergeOf ⟨i.val - l.size, by omega⟩
    else mg

def EvalTree.evalVec {K Z : Type*} : (t : EvalTree K Z) → (K → Bool) → Fin t.size → Z
  | .leaf z rd, bits, _ => rd (bits z)
  | .node l r mg, bits, i =>
    if h1 : i.val < l.size then l.evalVec bits ⟨i.val, h1⟩
    else if h2 : i.val < l.size + r.size then r.evalVec bits ⟨i.val - l.size, by omega⟩
    else mg (l.eval bits) (r.eval bits)

lemma EvalTree.evalVec_root {K Z : Type*} (t : EvalTree K Z) (bits : K → Bool) :
    ∀ j : Fin t.size, j.val + 1 = t.size → t.evalVec bits j = t.eval bits := by
  cases t with
  | leaf z rd => intro j _; rfl
  | node l r mg =>
    intro j hj
    dsimp [EvalTree.size] at hj
    dsimp [EvalTree.evalVec, EvalTree.eval]
    rw [dif_neg (by omega), dif_neg (by omega)]

lemma EvalTree.evalVec_spec {K Z : Type*} [Inhabited Z] (t : EvalTree K Z) (bits : K → Bool) :
    ∀ j : Fin t.size, t.evalVec bits j =
      (t.opOf j).elim (fun z => t.readBitOf j (bits z))
        (fun p => t.mergeOf j (t.evalVec bits p.1) (t.evalVec bits p.2)) := by
  induction t with
  | leaf z rd => intro j; rfl
  | node l r mg ihl ihr =>
    intro j
    by_cases h1 : j.val < l.size
    · simp only [EvalTree.evalVec, EvalTree.opOf, EvalTree.readBitOf, EvalTree.mergeOf, dif_pos h1]
      have hsub := ihl ⟨j.val, h1⟩
      cases hop : l.opOf ⟨j.val, h1⟩ with
      | inl z =>
        rw [hop] at hsub
        simpa using hsub
      | inr p =>
        rw [hop] at hsub
        simp only [Sum.map_inr, Sum.elim_inr, id_eq, dif_pos p.1.isLt, dif_pos p.2.isLt] at hsub ⊢
        exact hsub
    · by_cases h2 : j.val < l.size + r.size
      · simp only [EvalTree.evalVec, EvalTree.opOf, EvalTree.readBitOf, EvalTree.mergeOf, dif_neg h1, dif_pos h2]
        have hsub := ihr ⟨j.val - l.size, by omega⟩
        cases hop : r.opOf ⟨j.val - l.size, by omega⟩ with
        | inl z =>
          rw [hop] at hsub
          simpa using hsub
        | inr p =>
          rw [hop] at hsub
          simp only [Sum.map_inr, Sum.elim_inr, id_eq] at hsub ⊢
          have hp1a : ¬ (p.1.val + l.size < l.size) := by omega
          have hp1b : p.1.val + l.size < l.size + r.size := by omega
          have hp2a : ¬ (p.2.val + l.size < l.size) := by omega
          have hp2b : p.2.val + l.size < l.size + r.size := by omega
          rw [dif_neg hp1a, dif_pos hp1b, dif_neg hp2a, dif_pos hp2b]
          have e1 : (⟨p.1.val + l.size - l.size, by omega⟩ : Fin r.size) = p.1 := Fin.ext (by dsimp; omega)
          have e2 : (⟨p.2.val + l.size - l.size, by omega⟩ : Fin r.size) = p.2 := Fin.ext (by dsimp; omega)
          rw [e1, e2]; exact hsub
      · simp only [EvalTree.evalVec, EvalTree.opOf, EvalTree.readBitOf, EvalTree.mergeOf, dif_neg h1, dif_neg h2, Sum.elim_inr]
        have hlpos := l.size_pos
        have hrpos := r.size_pos
        have h1' : l.size - 1 < l.size := by omega
        have h2a : ¬ (l.size + r.size - 1 < l.size) := by omega
        have h2b : l.size + r.size - 1 < l.size + r.size := by omega
        rw [dif_pos h1', dif_neg h2a, dif_pos h2b]
        rw [l.evalVec_root bits ⟨l.size - 1, h1'⟩ (by dsimp; omega)]
        rw [r.evalVec_root bits ⟨l.size + r.size - 1 - l.size, by omega⟩ (by dsimp; omega)]

lemma EvalTree.opOf_dag {K Z : Type*} (t : EvalTree K Z) :
    ∀ j a b, t.opOf j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b := by
  induction t with
  | leaf z rd => intro j a b h; simp [EvalTree.opOf] at h
  | node l r mg ihl ihr =>
    intro j a b h
    dsimp [EvalTree.opOf] at h
    by_cases h1 : j.val < l.size
    · rw [dif_pos h1] at h
      cases hop : l.opOf ⟨j.val, h1⟩ with
      | inl z => rw [hop] at h; simp at h
      | inr p =>
        rw [hop] at h; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨ha, hb, hne⟩ := ihl ⟨j.val, h1⟩ p.1 p.2 hop
        exact ⟨ha, hb, fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))⟩
    · by_cases h2 : j.val < l.size + r.size
      · rw [dif_neg h1, dif_pos h2] at h
        cases hop : r.opOf ⟨j.val - l.size, by omega⟩ with
        | inl z => rw [hop] at h; simp at h
        | inr p =>
          rw [hop] at h; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ⟨ha, hb, hne⟩ := ihr ⟨j.val - l.size, by omega⟩ p.1 p.2 hop
          dsimp at ha hb ⊢
          refine ⟨by omega, by omega, fun heq => hne (Fin.ext ?_)⟩
          have := congrArg Fin.val heq; dsimp at this; omega
      · rw [dif_neg h1, dif_neg h2] at h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hlpos := l.size_pos
        have hrpos := r.size_pos
        refine ⟨by dsimp; omega, by dsimp; omega, fun heq => ?_⟩
        have := congrArg Fin.val heq; dsimp at this; omega

open Classical in
lemma EvalTree.opOf_parent {K Z : Type*} (t : EvalTree K Z) :
    ∀ i : Fin t.size,
      (Finset.univ.filter (fun j => ∃ a b, t.opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      (if i.val + 1 = t.size then 0 else 1) := by
  induction t with
  | leaf z rd =>
    intro i
    have hi : i.val = 0 := by have := i.isLt; dsimp [EvalTree.size] at this; omega
    have hemp : Finset.univ.filter (fun j : Fin (EvalTree.leaf z rd).size =>
        ∃ a b, (EvalTree.leaf z rd).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = ∅ := by
      ext j; simp [EvalTree.opOf]
    rw [hemp, Finset.card_empty]; dsimp [EvalTree.size]; simp [hi]
  | node l r mg ihl ihr =>
    intro i
    have hlpos := l.size_pos
    have hrpos := r.size_pos
    let root : Fin (EvalTree.node l r mg).size := ⟨l.size + r.size, by dsimp [EvalTree.size]; omega⟩
    have hroot_op : (EvalTree.node l r mg).opOf root =
        Sum.inr (⟨l.size - 1, by dsimp [EvalTree.size]; omega⟩,
                 ⟨l.size + r.size - 1, by dsimp [EvalTree.size]; omega⟩) := by
      dsimp [EvalTree.opOf, root]
      rw [dif_neg (by omega), dif_neg (by omega)]
    by_cases hiro : i.val + 1 = (EvalTree.node l r mg).size
    · rw [if_pos hiro]
      have hemp : Finset.univ.filter (fun j => ∃ a b, (EvalTree.node l r mg).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, b, hop, hab⟩
        have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
        have hjlt := j.isLt
        rcases hab with rfl | rfl <;> omega
      rw [hemp]; rfl
    · rw [if_neg hiro]
      by_cases h1 : i.val < l.size
      · by_cases h1r : i.val + 1 = l.size
        · have hsing : Finset.univ.filter (fun j => ∃ a b, (EvalTree.node l r mg).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = {root} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨a, b, hop, hab⟩
              by_cases hj1 : j.val < l.size
              · exfalso
                dsimp [EvalTree.opOf] at hop; rw [dif_pos hj1] at hop
                cases hopl : l.opOf ⟨j.val, hj1⟩ with
                | inl z => rw [hopl] at hop; simp at hop
                | inr p =>
                  rcases p with ⟨pa, pb⟩
                  rw [hopl] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                  obtain ⟨rfl, rfl⟩ := hop
                  have hcard0 := ihl ⟨i.val, h1⟩
                  rw [if_pos h1r] at hcard0
                  have hmem : ⟨j.val, hj1⟩ ∈ Finset.univ.filter (fun j' => ∃ a' b', l.opOf j' = Sum.inr (a', b') ∧ (⟨i.val, h1⟩ = a' ∨ ⟨i.val, h1⟩ = b')) := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    refine ⟨pa, pb, hopl, ?_⟩
                    rcases hab with h | h
                    · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
                    · exact Or.inr (Fin.ext (by simpa using congrArg Fin.val h))
                  have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
                  omega
              · by_cases hj2 : j.val < l.size + r.size
                · exfalso
                  dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_pos hj2] at hop
                  cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
                  | inl z => rw [hopr] at hop; simp at hop
                  | inr p =>
                    rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                    obtain ⟨rfl, rfl⟩ := hop
                    rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
                · apply Fin.ext; dsimp [root]; have := j.isLt; dsimp [EvalTree.size] at this; omega
            · rintro rfl
              refine ⟨⟨l.size - 1, by dsimp [EvalTree.size]; omega⟩, ⟨l.size + r.size - 1, by dsimp [EvalTree.size]; omega⟩, hroot_op, Or.inl (Fin.ext (by dsimp; omega))⟩
          rw [hsing, Finset.card_singleton]
        · have hsub := ihl ⟨i.val, h1⟩
          rw [if_neg h1r] at hsub
          rw [← hsub]
          apply Finset.card_bij (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨a, b, hop, hab⟩ := hj
            by_contra hge
            by_cases hj2 : j.val < l.size + r.size
            · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_pos hj2] at hop
              cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
              | inl z => rw [hopr] at hop; simp at hop
              | inr p =>
                rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                obtain ⟨rfl, rfl⟩ := hop
                rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
            · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_neg hj2] at hop
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)⟩)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨a, b, hop, hab⟩ := hj
            have hj1 : j.val < l.size := by
              by_contra hge
              by_cases hj2 : j.val < l.size + r.size
              · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_pos hj2] at hop
                cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
                | inl z => rw [hopr] at hop; simp at hop
                | inr p =>
                  rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                  obtain ⟨rfl, rfl⟩ := hop
                  rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
              · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_neg hj2] at hop
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
                obtain ⟨rfl, rfl⟩ := hop
                rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
            dsimp [EvalTree.opOf] at hop; rw [dif_pos hj1] at hop
            cases hopl : l.opOf ⟨j.val, hj1⟩ with
            | inl z => rw [hopl] at hop; simp at hop
            | inr p =>
              rcases p with ⟨pa, pb⟩
              rw [hopl] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              refine ⟨pa, pb, rfl, ?_⟩
              rcases hab with h | h
              · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
              · exact Or.inr (Fin.ext (by simpa using congrArg Fin.val h))
          · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            obtain ⟨a', b', hopl, hab'⟩ := hj'
            refine ⟨⟨j'.val, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨a'.val, by dsimp [EvalTree.size]; omega⟩, ⟨b'.val, by dsimp [EvalTree.size]; omega⟩, ?_, ?_⟩
            · dsimp [EvalTree.opOf]; rw [dif_pos j'.isLt, hopl]; rfl
            · rcases hab' with h | h
              · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
              · exact Or.inr (Fin.ext (by simpa using congrArg Fin.val h))
      · have h2 : i.val < l.size + r.size := by have := i.isLt; dsimp [EvalTree.size] at this hiro; omega
        by_cases h2r : i.val + 1 = l.size + r.size
        · have hsing : Finset.univ.filter (fun j => ∃ a b, (EvalTree.node l r mg).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = {root} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨a, b, hop, hab⟩
              by_cases hj1 : j.val < l.size
              · exfalso
                have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
                rcases hab with rfl | rfl <;> omega
              · by_cases hj2 : j.val < l.size + r.size
                · exfalso
                  dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_pos hj2] at hop
                  cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
                  | inl z => rw [hopr] at hop; simp at hop
                  | inr p =>
                    rcases p with ⟨pa, pb⟩
                    rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                    obtain ⟨rfl, rfl⟩ := hop
                    have hcard0 := ihr ⟨i.val - l.size, by omega⟩
                    rw [if_pos (by dsimp; omega)] at hcard0
                    have hmem : ⟨j.val - l.size, by omega⟩ ∈ Finset.univ.filter (fun j' => ∃ a' b', r.opOf j' = Sum.inr (a', b') ∧ (⟨i.val - l.size, by omega⟩ = a' ∨ ⟨i.val - l.size, by omega⟩ = b')) := by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      refine ⟨pa, pb, hopr, ?_⟩
                      rcases hab with h | h
                      · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
                      · exact Or.inr (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
                    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
                    omega
                · apply Fin.ext; dsimp [root]; have := j.isLt; dsimp [EvalTree.size] at this; omega
            · rintro rfl
              refine ⟨⟨l.size - 1, by dsimp [EvalTree.size]; omega⟩, ⟨l.size + r.size - 1, by dsimp [EvalTree.size]; omega⟩, hroot_op, Or.inr (Fin.ext (by dsimp; omega))⟩
          rw [hsing, Finset.card_singleton]
        · have hsub := ihr ⟨i.val - l.size, by omega⟩
          rw [if_neg (by dsimp; omega)] at hsub
          rw [← hsub]
          apply Finset.card_bij (fun j hj => ⟨j.val - l.size, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨a, b, hop, hab⟩ := hj
            have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
            have hjge : ¬ (j.val < l.size) := by rcases hab with rfl | rfl <;> omega
            by_cases hj2 : j.val < l.size + r.size
            · omega
            · exfalso
              dsimp [EvalTree.opOf] at hop; rw [dif_neg hjge, dif_neg hj2] at hop
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)⟩)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨a, b, hop, hab⟩ := hj
            have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
            have hjge : ¬ (j.val < l.size) := by rcases hab with rfl | rfl <;> omega
            have hj2 : j.val < l.size + r.size := by
              by_contra hge2
              dsimp [EvalTree.opOf] at hop; rw [dif_neg hjge, dif_neg hge2] at hop
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
            dsimp [EvalTree.opOf] at hop; rw [dif_neg hjge, dif_pos hj2] at hop
            cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
            | inl z => rw [hopr] at hop; simp at hop
            | inr p =>
              rcases p with ⟨pa, pb⟩
              rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              refine ⟨pa, pb, rfl, ?_⟩
              rcases hab with h | h
              · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
              · exact Or.inr (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
          · intro j1 hj1 j2 hj2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            obtain ⟨a1, b1, hop1, hab1⟩ := hj1
            obtain ⟨a2, b2, hop2, hab2⟩ := hj2
            have hlt1 := (EvalTree.node l r mg).opOf_dag j1 a1 b1 hop1
            have hlt2 := (EvalTree.node l r mg).opOf_dag j2 a2 b2 hop2
            have hv1 : l.size ≤ j1.val := by rcases hab1 with rfl | rfl <;> omega
            have hv2 : l.size ≤ j2.val := by rcases hab2 with rfl | rfl <;> omega
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            obtain ⟨a', b', hopr, hab'⟩ := hj'
            refine ⟨⟨j'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨a'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ⟨b'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ?_, ?_⟩
            · dsimp [EvalTree.opOf]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have heq : (⟨j'.val + l.size - l.size, by omega⟩ : Fin r.size) = j' := Fin.ext (by dsimp; omega)
              rw [heq, hopr]; rfl
            · rcases hab' with h | h
              · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
              · exact Or.inr (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))

open Classical in
lemma EvalTree.opOf_freq {K Z : Type*} [DecidableEq K] (t : EvalTree K Z) (z : K) :
    (Finset.univ.filter (fun j : Fin t.size => t.opOf j = Sum.inl z)).card = t.leafCount z := by
  induction t with
  | leaf z' rd =>
    dsimp [EvalTree.leafCount, EvalTree.opOf]
    by_cases h : z' = z
    · subst h
      have h1 : (Finset.univ.filter (fun _ : Fin (EvalTree.leaf z' rd).size => True)).card = 1 := by
        rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
      simpa using h1
    · simp [h]
  | node l r mg ihl ihr =>
    dsimp [EvalTree.leafCount]
    let S := Finset.univ.filter (fun j : Fin (EvalTree.node l r mg).size => (EvalTree.node l r mg).opOf j = Sum.inl z)
    let SL := S.filter (fun j => j.val < l.size)
    let SR := S.filter (fun j => ¬ (j.val < l.size))
    have hsplit : S.card = SL.card + SR.card := by
      have hd : Disjoint SL SR := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [SL, SR, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext j; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
      by_cases h : j.val < l.size <;> simp [h]
    rw [← ihl, ← ihr]
    change S.card = _
    rw [hsplit]
    congr 1
    · apply Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      · intro j hj
        simp only [SL, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨hop, hj1⟩ := hj
        dsimp [EvalTree.opOf] at hop; rw [dif_pos hj1] at hop
        cases hopl : l.opOf ⟨j.val, hj1⟩ with
        | inl z' => rw [hopl] at hop; simpa using hop
        | inr p => rw [hopl] at hop; simp at hop
      · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        refine ⟨⟨j'.val, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext rfl⟩
        simp only [SL, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by dsimp [EvalTree.opOf]; rw [dif_pos j'.isLt, hj']; rfl, j'.isLt⟩
    · apply Finset.card_bij (fun j hj => ⟨j.val - l.size, by
        simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hop, hj1⟩ := hj
        by_cases hj2 : j.val < l.size + r.size
        · omega
        · dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_neg hj2] at hop; cases hop⟩)
      · intro j hj
        simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨hop, hj1⟩ := hj
        have hj2 : j.val < l.size + r.size := by
          by_contra h2; dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_neg h2] at hop; cases hop
        dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_pos hj2] at hop
        cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
        | inl z' => rw [hopr] at hop; simpa using hop
        | inr p => rw [hopr] at hop; simp at hop
      · intro j1 hj1 j2 hj2 h
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        have hv := congrArg Fin.val h; dsimp at hv
        exact Fin.ext (by omega)
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        refine ⟨⟨j'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by omega⟩
        dsimp [EvalTree.opOf]; rw [dif_neg (by omega), dif_pos (by omega)]
        have heq : (⟨j'.val + l.size - l.size, by omega⟩ : Fin r.size) = j' := Fin.ext (by dsimp; omega)
        rw [heq, hj']; rfl

end Tree2875

namespace Splice
open Finset
abbrev Ops (K : Type*) (N : ℕ) := Fin N → K ⊕ (Fin N × Fin N)

def IsChild {K : Type*} {N : ℕ} (op : Ops K N) (a p : Fin N) : Prop :=
  ∃ i j, op p = .inr (i,j) ∧ (a = i ∨ a = j)

def Law {K Z : Type*} {N : ℕ} (op : Ops K N) (rd : Fin N → Bool → Z) (mix : Fin N → Z → Z → Z)
    (bits : K → Bool) (val : Fin N → Z) : Prop :=
  ∀ j, val j = (op j).elim (fun z => rd j (bits z)) (fun p => mix j (val p.1) (val p.2))

lemma law_unique {K Z : Type*} {N : ℕ} {op : Ops K N} {rd : Fin N → Bool → Z}
    {mix : Fin N → Z → Z → Z} {bits : K → Bool} {v₁ v₂ : Fin N → Z}
    (lt : ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (h₁ : Law op rd mix bits v₁) (h₂ : Law op rd mix bits v₂) : v₁ = v₂ := by
  funext j
  induction j using WellFounded.induction ((measure Fin.val).wf) with
  | h j ih =>
    rw [h₁ j,h₂ j]
    cases h : op j with
    | inl z => rfl
    | inr p =>
      obtain ⟨a,b⟩ := p
      have hlt := lt j a b h
      change mix j (v₁ a) (v₁ b) = mix j (v₂ a) (v₂ b)
      rw [ih a hlt.1, ih b hlt.2.1]

noncomputable def boundary {K : Type*} {N : ℕ} (op : Ops K N) (r : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact univ.filter (fun i => ∃ j, IsChild op i j ∧ (i ∈ r ↔ j ∉ r))

lemma boundary_mem {K : Type*} {N : ℕ} {op : Ops K N} {r : Finset (Fin N)} {i : Fin N} :
    i ∈ boundary op r ↔ ∃ j, IsChild op i j ∧ (i ∈ r ↔ j ∉ r) := by
  classical
  unfold boundary
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩

lemma law_splice {K Z : Type*} {N : ℕ} {op : Ops K N} {rd : Fin N → Bool → Z}
    {mix : Fin N → Z → Z → Z} {r : Finset (Fin N)} {bits₁ bits₂ bits₃ : K → Bool}
    {v₁ v₂ : Fin N → Z} (h₁ : Law op rd mix bits₁ v₁) (h₂ : Law op rd mix bits₂ v₂)
    (heq : ∀ j ∈ boundary op r, v₁ j = v₂ j)
    (hbits : ∀ j z, op j = Sum.inl z → bits₃ z = if j ∈ r then bits₁ z else bits₂ z) :
    Law op rd mix bits₃ (fun j => if j ∈ r then v₁ j else v₂ j) := by
  intro j
  have use (i : Fin N) (hi : IsChild op i j) :
      (if i ∈ r then v₁ i else v₂ i) = if j ∈ r then v₁ i else v₂ i := by
    by_cases hj : j ∈ r <;> by_cases hi' : i ∈ r
    · simp [hj, hi']
    · have h := heq i (boundary_mem.mpr ⟨j,hi,by simp [hj,hi']⟩)
      simp [hj,hi',h]
    · have h := heq i (boundary_mem.mpr ⟨j,hi,by simp [hj,hi']⟩)
      simp [hj,hi',h]
    · simp [hj,hi']
  cases hh : op j with
  | inl z =>
    have e₁ := h₁ j
    have e₂ := h₂ j
    rw [hh] at e₁ e₂
    simp only [Sum.elim_inl] at e₁ e₂ ⊢
    rw [hbits j z hh, e₁, e₂]
    split <;> rfl
  | inr p =>
    rcases p with ⟨a,b⟩
    have e₁ := h₁ j
    have e₂ := h₂ j
    rw [hh] at e₁ e₂
    simp only [Sum.elim_inr] at e₁ e₂ ⊢
    rw [use a ⟨a,b,hh,Or.inl rfl⟩, use b ⟨a,b,hh,Or.inr rfl⟩, e₁, e₂]
    split <;> rfl

end Splice

open Grid2793 (Grid)
open Tree2875 (subAt subAt_inl subAt_inr tree_props)
open Splice (Ops IsChild Law boundary boundary_mem law_unique law_splice)
open Classical

abbrev Key (m : ℕ) := Bool × Grid m

def Forward {m : ℕ} (v t : Grid m) : Prop :=
  (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)

def Accept {m : ℕ} (x : Key m → Bool) : Prop :=
  ∃ b : Bool, ∀ v t : Grid m, Forward v t → x (b,v)=true ∨ x (b,t)=true

lemma symm_edge {m : ℕ} (v t : Grid m) :
    Grid2793.adj v t ↔ Forward v t ∨ Forward t v := by
  unfold Grid2793.adj Grid2793.adjacentIndex Forward
  grind

lemma basicEdge {m : ℕ} (hm : 2 ≤ m) : ∃ v t : Grid m, Forward v t := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  exact ⟨(a,a), (a,b), Or.inl ⟨rfl,rfl⟩⟩

lemma positiveWidth {m w : ℕ} (hm : 2 ≤ m) (out : Fin (2^w) → Bool)
    (real : ∀ x : Key m → Bool, ∃ z, out z = true ↔ Accept x) : 1 ≤ w := by
  cases w with
  | succ w => omega
  | zero =>
    obtain ⟨a,ha⟩ := real (fun _ => true)
    obtain ⟨b,hb⟩ := real (fun _ => false)
    have he : a=b := Subsingleton.elim (α := Fin 1) _ _
    have yes := ha.mpr ⟨false,fun _ _ _ => Or.inl rfl⟩
    obtain ⟨_,hbad⟩ := hb.mp (he ▸ yes)
    obtain ⟨v,t,ht⟩ := basicEdge hm
    simpa using hbad v t ht

lemma parameters {m K : ℕ} (hm : 2 ≤ m) :
    let h := m^2/(m+K)
    let s := h/8
    let q := (s+1)/2
    s ≤ 2 ∨ (2 ≤ q ∧ q ≤ s ∧ K < (s-q+1)*(m/s)^2 ∧ 1+h ≤ 16*q+8) := by
  intro h s q
  by_cases hsmall : s ≤ 2
  · exact Or.inl hsmall
  right
  have hs : 0 < s := by omega
  have hmK : 0 < m+K := by omega
  have h8 : 8*s*(m+K) ≤ m^2 := by
    have hs8 : 8*s ≤ h := by dsimp [s]; omega
    exact le_trans (Nat.mul_le_mul_right _ hs8) (Nat.div_mul_le_self _ _)
  have hsm : s ≤ m := by
    by_contra! hbig
    have zl := Nat.mul_le_mul hbig.le (show m ≤ m+K by omega)
    nlinarith
  let n := m/s
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hs).mpr (by simpa using hsm)
  have hclose : m ≤ 2*n*s := by
    have hrem := Nat.mod_lt m hs
    have hde := Nat.mod_add_div m s
    have hs' : s ≤ n*s := by simpa using Nat.mul_le_mul_right s hn
    dsimp [n] at *
    nlinarith
  have hsq := Nat.mul_self_le_mul_self hclose
  have hc : 2*(m+K) ≤ s*n^2 := by
    exact Nat.le_of_mul_le_mul_left
      (show (4*s)*(2*(m+K)) ≤ (4*s)*(s*n^2) by nlinarith) (by positivity)
  have hq' : s ≤ 2*(s-q+1) := by dsimp [q]; omega
  have hfinal := Nat.mul_le_mul_right (n^2) hq'
  refine ⟨by dsimp [q]; omega, by dsimp [q]; omega, ?_, ?_⟩
  · change K < (s-q+1)*n^2
    nlinarith
  · dsimp [q,s]; omega

noncomputable def occurrences {A : Type*} [DecidableEq A] {N : ℕ} (op : Ops A N) (a : A) :=
  Finset.univ.filter (fun j => op j = Sum.inl a)

noncomputable def leaves {A : Type*} {N : ℕ} (op : Ops A N) :=
  Finset.univ.filter (fun j => ∃ a, op j = Sum.inl a)

lemma countLeaves {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (op : Ops A N) :
    (leaves op).card = ∑ a, (occurrences op a).card := by
  classical
  have he : leaves op = Finset.univ.biUnion (occurrences op) := by
    ext j
    simp [leaves,occurrences]
  rw [he, Finset.card_biUnion]
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have h1 := (Finset.mem_filter.mp hj).2
  have h2 := (Finset.mem_filter.mp hk).2
  exact hab (Sum.inl.inj (h1.symm.trans h2))

lemma fewDuplicates {m K N : ℕ} (op : Ops (Key m) N)
    (all : ∀ a, 1 ≤ (occurrences op a).card) (budget : (leaves op).card ≤ 2*m^2+K) :
    (Finset.univ.filter (fun v : Grid m => 1 < (occurrences op (false,v)).card)).card ≤ K := by
  classical
  let D := Finset.univ.filter (fun v : Grid m => 1 < (occurrences op (false,v)).card)
  let B := D.image (fun v => (false,v))
  have hB : B.card = D.card := Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)
  have each (z : Key m) : 1 + (if z ∈ B then 1 else 0) ≤ (occurrences op z).card := by
    split_ifs with hz
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hv).2
    · simpa using all z
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun z _ => each z)
  rw [Finset.sum_add_distrib, ← countLeaves] at hs
  have hind : (∑ z : Key m, if z ∈ B then 1 else 0) = B.card := by simp
  rw [hind,hB] at hs
  simp [Key,Grid,pow_two] at hs
  change D.card ≤ K
  nlinarith

lemma balancedRegion {A : Type*} {N : ℕ} (op : Ops A N) (hN : 0 < N)
    (dag : ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (parent : ∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
       (if i.val+1=N then 0 else 1))
    (P : Finset (Fin N)) (hleaf : ∀ j ∈ P, ∃ z, op j = Sum.inl z) (size : 3 ≤ P.card) :
    ∃ r : Finset (Fin N), (boundary op r).card ≤ 1 ∧
      P.card ≤ 3*(P ∩ r).card ∧ 3*(P ∩ r).card ≤ 2*P.card := by
  classical
  let earlier := fun j a b h => And.intro (dag j a b h).1 (dag j a b h).2.1
  let sub := subAt op earlier
  obtain ⟨bd,_,dis,root⟩ := tree_props hN op dag parent
  let candidates := Finset.univ.filter (fun j => P.card ≤ 3*(P ∩ sub j).card)
  have existsJ : candidates.Nonempty := by
    refine ⟨⟨N-1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    change P.card ≤ 3*(P ∩ subAt op earlier _).card
    rw [root,Finset.inter_univ]; omega
  let j := candidates.min' existsJ
  have hj := (Finset.mem_filter.mp (Finset.min'_mem candidates existsJ)).2
  have small (i : Fin N) (hi : i.val < j.val) : 3*(P ∩ sub i).card < P.card := by
    by_contra! h
    have hi' : i ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hh : j ≤ i := Finset.min'_le _ _ hi'
    exact (Nat.not_le_of_gt hi) hh
  have bdsub : boundary op (sub j) ⊆ Finset.univ.filter (fun i : Fin N => ∃ p a b,
      op p = Sum.inr (a,b) ∧ (i=a ∨ i=b) ∧ (i ∈ sub j ↔ p ∉ sub j)) := by
    intro i hi
    obtain ⟨p,⟨a,b,hop,hab⟩,hc⟩ := boundary_mem.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,a,b,hop,hab,hc⟩
  refine ⟨sub j, (Finset.card_le_card bdsub).trans (bd j), hj, ?_⟩
  cases hop : op j with
  | inl z =>
    change 3*(P ∩ subAt op earlier j).card ≤ 2*P.card
    rw [subAt_inl op earlier j z hop]
    have hs := Finset.card_le_card (Finset.inter_subset_right (s₁ := P) (s₂ := {j}))
    simp at hs; omega
  | inr p =>
    obtain ⟨a,b⟩ := p
    have sa := small a (dag j a b hop).1
    have sb := small b (dag j a b hop).2.1
    have jnot : j ∉ P := by
      intro h
      obtain ⟨z,hz⟩ := hleaf j h
      simp [hz] at hop
    have parts : P ∩ sub j = (P ∩ sub a) ∪ (P ∩ sub b) := by
      dsimp only [sub]; rw [subAt_inr op earlier j a b hop]
      ext i
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_union]
      grind
    rw [parts]
    have hu := Finset.card_union_le (P ∩ sub a) (P ∩ sub b)
    omega

def color {e : ℕ} (u v : Fin e → Bool) (p : Bool × Fin e) : Bool :=
  if p.1 then u p.2 else !(v p.2)

noncomputable def matchedBits {m e : ℕ} (ends : Bool × Fin e → Grid m) (u v : Fin e → Bool)
    (k : Key m) : Bool :=
  if k.1 then false else decide (¬∃ p, ends p = k.2 ∧ color u v p = false)

lemma matchedEnd {m e : ℕ} {ends : Bool × Fin e → Grid m} (inj : Function.Injective ends)
    (u v : Fin e → Bool) (p : Bool × Fin e) :
    matchedBits ends u v (false,ends p) = color u v p := by
  classical
  have he (t) : ends t = ends p ↔ t=p := inj.eq_iff
  cases h : color u v p <;> simp [matchedBits,he,h]

lemma diagonal {m e : ℕ} {ends : Bool × Fin e → Grid m}
    (adj : ∀ p t, Grid2793.adj (ends p) (ends t) ↔ p.2=t.2 ∧ p.1≠t.1)
    (u : Fin e → Bool) : Accept (matchedBits ends u u) := by
  classical
  refine ⟨false,?_⟩
  intro v t hed
  by_cases hv : ∃ p, ends p=v ∧ color u u p=false
  · obtain ⟨⟨a,i⟩,rfl,hp⟩ := hv
    right
    apply decide_eq_true
    rintro ⟨⟨b,j⟩,rfl,hq⟩
    obtain ⟨hij,hab⟩ := (adj _ _).mp ((symm_edge _ _).mpr (Or.inl hed))
    change i=j at hij
    subst j
    cases a <;> cases b <;> simp_all [color]
  · exact Or.inl (decide_eq_true hv)

lemma crossOrder {m e : ℕ} (hm : 2 ≤ m) {ends : Bool × Fin e → Grid m} (inj : Function.Injective ends)
    (adj : ∀ p t, Grid2793.adj (ends p) (ends t) ↔ p.2=t.2 ∧ p.1≠t.1)
    (u v : Fin e → Bool) (h : Accept (matchedBits ends u v)) (i : Fin e) :
    u i=true ∨ v i=false := by
  obtain ⟨b,hb⟩ := h
  cases b with
  | true =>
    obtain ⟨v₀,t,ht⟩ := basicEdge hm
    have hh := hb v₀ t ht
    simp [matchedBits] at hh
  | false =>
    have ha := (adj (true,i) (false,i)).mpr ⟨rfl,Bool.noConfusion⟩
    rcases (symm_edge _ _).mp ha with hf | hf
    · simpa [matchedEnd inj,color] using hb _ _ hf
    · simpa [matchedEnd inj,color,or_comm] using hb _ _ hf

lemma matchWidth {m e N w : ℕ} (hm : 2 ≤ m) {op : Ops (Key m) N}
    (dag : ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a≠b)
    {rd : Fin N → Bool → Fin (2^w)} {mix : Fin N → Fin (2^w) → Fin (2^w) → Fin (2^w)}
    {out : Fin (2^w) → Bool} {root : Fin N}
    (real : ∀ x, ∃ v, Law op rd mix x v ∧ (out (v root)=true ↔ Accept x))
    {r : Finset (Fin N)} (hbd : (boundary op r).card ≤ 1)
    {ends : Bool × Fin e → Grid m} (inj : Function.Injective ends)
    (side : ∀ p j, op j = Sum.inl (false,ends p) → (j ∈ r ↔ p.1=true))
    (adj : ∀ p t, Grid2793.adj (ends p) (ends t) ↔ p.2=t.2 ∧ p.1≠t.1) : e ≤ w := by
  classical
  choose vals law correct using real
  let val (x : Fin e → Bool) := vals (matchedBits ends x x)
  have allcross (u v : Fin e → Bool) (same : ∀ j ∈ boundary op r, val u j = val v j) :
      Accept (matchedBits ends u v) := by
    have leavesAgree (j : Fin N) (k : Key m) (hop : op j = Sum.inl k) :
        matchedBits ends u v k = if j ∈ r then matchedBits ends u u k else matchedBits ends v v k := by
      obtain ⟨b,g⟩ := k
      cases b with
      | true => simp [matchedBits]
      | false =>
        by_cases hg : ∃ p, ends p = g
        · obtain ⟨⟨b,i⟩,rfl⟩ := hg
          have s := side (b,i) j hop
          cases b <;> simp_all [matchedEnd inj,color]
        · have hne : ∀ p, ends p ≠ g := by simpa using hg
          simp [matchedBits,hne]
    let merged := fun j => if j ∈ r then val u j else val v j
    have ok : Law op rd mix (matchedBits ends u v) merged :=
      law_splice (law _) (law _) same leavesAgree
    have eq := law_unique dag (law _) ok
    apply (correct _).mp
    rw [eq]
    change out (if root ∈ r then val u root else val v root) = true
    split
    · exact (correct _).mpr (diagonal adj u)
    · exact (correct _).mpr (diagonal adj v)
  let msg (u : Fin e → Bool) : ↥(boundary op r) → Fin (2^w) := fun i => val u i
  have hinj : Function.Injective msg := by
    intro u v same
    have hs : ∀ j ∈ boundary op r, val u j = val v j := fun j hj => congrFun same ⟨j,hj⟩
    funext i
    have h1 := crossOrder hm inj adj u v (allcross u v hs) i
    have h2 := crossOrder hm inj adj v u (allcross v u (fun j hj => (hs j hj).symm)) i
    cases h : u i <;> cases h' : v i <;> simp_all
  have hc := Fintype.card_le_of_injective msg hinj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe,← pow_mul] at hc
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  exact h.trans (by simpa using Nat.mul_le_mul_left w hbd)

lemma lowerBound {m K w N : ℕ} (hm : 2 ≤ m) (hN : 0 < N) (op : Ops (Key m) N)
    (dag : ∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a≠b)
    (parent : ∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
       (if i.val+1=N then 0 else 1))
    (budget : (leaves op).card ≤ 2*m^2+K) (all : ∀ k, 1 ≤ (occurrences op k).card)
    {rd : Fin N → Bool → Fin (2^w)} {mix : Fin N → Fin (2^w) → Fin (2^w) → Fin (2^w)}
    {out : Fin (2^w) → Bool} {root : Fin N}
    (real : ∀ x, ∃ v, Law op rd mix x v ∧ (out (v root)=true ↔ Accept x)) :
    1+m^2/(m+K) ≤ 104*w := by
  classical
  have hw := positiveWidth hm out (fun x => by obtain ⟨v,_,hv⟩ := real x; exact ⟨v root,hv⟩)
  let h := m^2/(m+K)
  let s := h/8
  let q := (s+1)/2
  have pp := parameters (K := K) hm
  change s ≤ 2 ∨ (2 ≤ q ∧ q ≤ s ∧ K < (s-q+1)*(m/s)^2 ∧ 1+h ≤ 16*q+8) at pp
  change 1+h ≤ 104*w
  rcases pp with hs | ⟨hq,hqs,hk,hscale⟩
  · dsimp [s] at hs; omega
  let D := Finset.univ.filter (fun v : Grid m => 1 < (occurrences op (false,v)).card)
  have hd : D.card ≤ K := fewDuplicates op all budget
  obtain ⟨rows,cols,hr,hc,_,matchS⟩ := Grid2793.fixedSites hqs D (hd.trans_lt hk)
  let coord := rows ×ˢ cols
  have hcoord : coord.card=q^2 := by simp [coord,hr,hc,pow_two]
  have ex (v : Grid m) : ∃ j, op j=Sum.inl (false,v) := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (occurrences op (false,v)).card from all _)
    exact ⟨j,(Finset.mem_filter.mp hj).2⟩
  choose rep hrep using ex
  have irep : Function.Injective rep := by
    intro u v eq
    have he := (hrep u).symm.trans (eq ▸ hrep v)
    exact congrArg Prod.snd (Sum.inl.inj he)
  let P := coord.image rep
  have hP : P.card=q^2 := (Finset.card_image_of_injective _ irep).trans hcoord
  obtain ⟨r,hbd,hs1,hs2⟩ := balancedRegion op hN dag (by
    intro i
    rw [← parent i]
    congr 1
    ext j
    simp only [Finset.mem_filter]) P (by
    intro j hj
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨_,hrep v⟩) (by rw [hP]; nlinarith)
  let S := Finset.univ.filter (fun g => rep g ∈ r)
  have eq : (coord ∩ S).image rep = P ∩ r := by
    ext i
    simp only [P,S,Finset.mem_image,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨g,⟨hc,hr⟩,rfl⟩; exact ⟨⟨g,hc,rfl⟩,hr⟩
    · rintro ⟨⟨g,hc,rfl⟩,hr⟩; exact ⟨g,⟨hc,hr⟩,rfl⟩
  have counts : (coord ∩ S).card=(P ∩ r).card := by
    rw [← eq,Finset.card_image_of_injective _ irep]
  rw [hP,← counts] at hs1 hs2
  obtain ⟨e,he,ends,inj,side,adj⟩ := matchS S hs1 hs2
  have ew := matchWidth hm dag real hbd inj (by
    intro p j hj
    obtain ⟨hd',hs⟩ := side p
    have hsingle : (occurrences op (false,ends p)).card ≤ 1 := by simpa [D] using hd'
    have equals := Finset.card_le_one.mp hsingle j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
      (rep _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrep _⟩)
    simpa [S,equals] using hs) adj
  omega

open Tree2875 (EvalTree)

def Can {X A : Type} [DecidableEq X] (w : ℕ) (f : (X → Bool) → A) (cost : X → ℕ) : Prop :=
  ∃ t : EvalTree X (Fin (2^w)), ∃ read : Fin (2^w) → A,
    (∀ x, read (t.eval x)=f x) ∧ ∀ k, t.leafCount k=cost k

lemma canCongr {X A : Type} [DecidableEq X] {w} {f g : (X → Bool) → A} {c d : X → ℕ}
    (h : Can w f c) (he : ∀ x, f x=g x) (hc : ∀ z, c z=d z) : Can w g d := by
  obtain ⟨t,rd,eval,cnt⟩ := h
  exact ⟨t,rd,fun x => (eval x).trans (he x), fun z => (cnt z).trans (hc z)⟩

lemma canMap {X A B : Type} [DecidableEq X] {w} {f : (X → Bool) → A} {c : X → ℕ}
    (h : Can w f c) (g : A → B) : Can w (fun x => g (f x)) c := by
  obtain ⟨t,rd,eval,leaves⟩ := h
  exact ⟨t,g ∘ rd,fun x => congrArg g (eval x),leaves⟩

lemma canCombine {X A B D : Type} [DecidableEq X] [Fintype D] [Nonempty D] {w}
    {f : (X → Bool) → A} {g : (X → Bool) → B} {c d : X → ℕ}
    (h : Can w f c) (j : Can w g d) (comb : A → B → D) (room : Fintype.card D ≤ 2^w) :
    Can w (fun x => comb (f x) (g x)) (fun k => c k+d k) := by
  classical
  obtain ⟨t,rd,ev,hc⟩ := h
  obtain ⟨s,rd',ev',hd⟩ := j
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := Fin (2^w)) (by simpa using room)
  refine ⟨.node t s (fun a b => emb (comb (rd a) (rd' b))),Function.invFun emb,?_,?_⟩
  · intro x
    dsimp only [Tree2875.EvalTree.eval]
    rw [Function.leftInverse_invFun emb.injective,ev,ev']
  · intro k; simp [Tree2875.EvalTree.leafCount,hc,hd]

lemma canRead {X : Type} [DecidableEq X] {w : ℕ} (hw : 1 ≤ w) (a : X) :
    Can w (fun x => x a) (fun k => if a=k then 1 else 0) := by
  classical
  have hr : 2 ≤ 2^w := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hw)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := Fin (2^w)) (by simpa using hr)
  exact ⟨.leaf a emb,Function.invFun emb,fun x => Function.leftInverse_invFun emb.injective (x a),fun _ => rfl⟩

lemma canFoldSet {X I A B : Type} [DecidableEq X] [DecidableEq I] [Fintype B] [Nonempty B]
    {w} (f : I → (X → Bool) → A) (c : I → X → ℕ) (reads : ∀ i, Can w (f i) (c i))
    (g : Finset I → (X → Bool) → B) (room : Fintype.card B ≤ 2^w)
    (single : ∀ i, ∃ d : A → B, ∀ x, d (f i x)=g {i} x)
    (more : ∀ (s : Finset I) i, i ∉ s → ∃ d : B → A → B, ∀ x, d (g s x) (f i x)=g (insert i s) x)
    (s : Finset I) (hs : s.Nonempty) : Can w (g s) (fun k => ∑ i ∈ s, c i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      obtain ⟨d,hd⟩ := single i
      simpa [show (fun x => d (f i x))=g {i} from funext hd] using canMap (reads i) d
    · obtain ⟨d,hd⟩ := more s i hi
      simpa [show (fun x => d (g s x) (f i x))=g (insert i s) from funext hd,hi,Nat.add_comm] using
        canCombine (ih h) (reads i) d room

lemma canGather {X I : Type} [DecidableEq X] [Fintype I] [Nonempty I]
    {w} (f : I → (X → Bool) → Bool) (c : I → X → ℕ) (reads : ∀ i, Can w (f i) (c i))
    (room : Fintype.card (I → Bool) ≤ 2^w) :
    Can w (fun x i => f i x) (fun k => ∑ i, c i k) := by
  classical
  let g (s : Finset I) (x : X → Bool) (i : I) := if i ∈ s then f i x else true
  have h := canFoldSet f c reads g room (by
    intro i; refine ⟨fun b j => if j=i then b else true,?_⟩
    intro x; funext j; by_cases e : j=i <;> simp_all [g]) (by
    intro s i hi; refine ⟨fun v b j => if j=i then b else v j,?_⟩
    intro x; funext j; by_cases e : j=i <;> simp_all [g]) Finset.univ Finset.univ_nonempty
  simpa [g] using h

lemma canAll {X I : Type} [DecidableEq X] [Fintype I] [Nonempty I]
    {w} (f : I → (X → Bool) → Bool) (c : I → X → ℕ) (reads : ∀ i, Can w (f i) (c i))
    (hw : 1 ≤ w) : Can w (fun x => decide (∀ i, f i x=true)) (fun k => ∑ i, c i k) := by
  classical
  let g (s : Finset I) (x : X → Bool) := decide (∀ i ∈ s, f i x=true)
  have room : Fintype.card Bool ≤ 2^w := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<2) hw)
  have h := canFoldSet f c reads g room (by
    intro i; refine ⟨id,?_⟩; intro x; simp [g]) (by
    intro s i _; refine ⟨fun a b => b && a,?_⟩; intro x; simp [g]) Finset.univ Finset.univ_nonempty
  simpa [g] using h

def PrefixOK {X A : Type} {n : ℕ} (f : Fin n → (X → Bool) → A) (test : A → Prop)
    (edge : A → A → Prop) (k : ℕ) (x : X → Bool) : Prop :=
  (∀ i : Fin n, i.val < k → test (f i x)) ∧
  (∀ i j : Fin n, j.val < k → i.val+1=j.val → edge (f i x) (f j x))

lemma canScan {X A : Type} [DecidableEq X] [Fintype A] [Nonempty A]
    {n w : ℕ} (hn : 0 < n) (f : Fin n → (X → Bool) → A) (c : Fin n → X → ℕ)
    (reads : ∀ i, Can w (f i) (c i)) (test : A → Prop) (edge : A → A → Prop)
    (room : Fintype.card (A × Bool) ≤ 2^w) :
    Can w (fun x => decide (PrefixOK f test edge n x)) (fun k => ∑ i, c i k) := by
  classical
  obtain ⟨n',h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  subst n
  let n := n'+1
  let state (i : Fin n) (x : X → Bool) := (f i x,decide (PrefixOK f test edge (i.val+1) x))
  let cost (i : Fin n) (k : X) := ∑ j : Fin n, if j.val ≤ i.val then c j k else 0
  have pref (i : Fin n) : Can w (state i) (cost i) := by
    induction i using Fin.induction with
    | zero =>
      have heq : (fun x => (f 0 x,decide (test (f 0 x))))=state 0 := by
        funext x
        congr 1
        apply congrArg (fun p : Prop => decide p)
        apply propext
        constructor
        · intro h; refine ⟨?_,?_⟩
          · intro i hi; change i.val < 1 at hi
            have : i=0 := Fin.ext (show i.val=0 by omega)
            simpa [this] using h
          · intro i j hj hij; change j.val < 1 at hj; omega
        · intro h; exact h.1 0 (by simp)
      have c0 : cost 0 = c 0 := by
        funext k
        simp [cost,show ∀ j : Fin n, j.val=0 ↔ j=0 from fun j => ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩]
      rw [c0,← heq]
      exact canMap (reads 0) (fun a => (a,decide (test a)))
    | succ i ih =>
      let combine (p : A × Bool) (a : A) := (a,p.2 && decide (test a ∧ edge p.1 a))
      have heq : (fun x => combine (state i.castSucc x) (f i.succ x)) = state i.succ := by
        funext x
        apply Prod.ext
        · rfl
        · change (decide (PrefixOK f test edge (i.val+1) x) && decide _) = decide (PrefixOK f test edge (i.val+1+1) x)
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true,decide_eq_true_eq]
          constructor
          · rintro ⟨⟨one,two⟩,here,linked⟩; constructor
            · intro j hj
              by_cases eq : j=i.succ
              · simpa [eq] using here
              · exact one j (by have := Fin.val_ne_of_ne eq; simp at this; omega)
            · intro a b hb hab
              by_cases eq : b=i.succ
              · have ha : a=i.castSucc := Fin.ext (by
                  change a.val=i.val
                  have he : b.val=i.val+1 := congrArg Fin.val eq
                  omega)
                simpa [ha,eq] using linked
              · exact two a b (by have := Fin.val_ne_of_ne eq; simp at this; omega) hab
          · intro h
            exact ⟨⟨fun a ha => h.1 a (by omega), fun a b hb => h.2 a b (by omega)⟩,
              h.1 i.succ (by simp),h.2 i.castSucc i.succ (by simp) rfl⟩
      have cstep : (fun k => cost i.castSucc k+c i.succ k) = cost i.succ := by
        funext k
        have splitCost (j : Fin _) : (if j.val ≤ i.succ.val then c j k else 0) =
            (if j.val ≤ i.castSucc.val then c j k else 0) + (if j=i.succ then c j k else 0) := by
          by_cases h : j=i.succ
          · subst j; simp
          · have hne := Fin.val_ne_of_ne h
            have : (j.val ≤ i.succ.val) ↔ (j.val ≤ i.castSucc.val) := by simp at hne ⊢; omega
            simp only [if_neg h,add_zero,this]
        simp only [cost,splitCost,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [← heq,← cstep]
      exact canCombine ih (reads _) combine room
  let last : Fin n := ⟨n-1,by omega⟩
  have lastval : last.val+1=n := by dsimp [last]; omega
  have lc : cost last = fun k => ∑ i, c i k := by
    funext k; unfold cost
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (show j.val ≤ last.val by have := j.isLt; omega)]
  have p := canMap (pref last) Prod.snd
  simpa [state,lastval,lc] using p

lemma sumHits {I X : Type} [Fintype I] [DecidableEq X] (key : I → X)
    (inj : Function.Injective key) (z : X) :
    (∑ i, if key i=z then 1 else 0) = (if ∃ i, key i=z then 1 else 0 : ℕ) := by
  classical
  by_cases e : ∃ i, key i=z
  · obtain ⟨i,rfl⟩ := e
    simp [inj.eq_iff]
  · have ne : ∀ i, key i ≠ z := by simpa using e
    simp [ne,e]

def CellOK {m : ℕ} (b : Bool) (x : Key m → Bool) : Prop :=
  ∀ v t, Forward v t → x (b,v)=true ∨ x (b,t)=true

def BandOK {m : ℕ} (C : Finset (Fin m)) (b : Bool) (x : Key m → Bool) : Prop :=
  (∀ i : Fin m, ∀ a d : ↥C, a.val.val+1=d.val.val → x (b,i,a.val)=true ∨ x (b,i,d.val)=true) ∧
  (∀ i j : Fin m, i.val+1=j.val → ∀ a : ↥C, x (b,i,a.val)=true ∨ x (b,j,a.val)=true)

lemma canBand {m w : ℕ} (hm : 0 < m) (C : Finset (Fin m)) (nonemp : C.Nonempty)
    (b : Bool) (room : C.card+1 ≤ w) :
    Can w (fun x => decide (BandOK C b x))
      (fun z => if z.1=b ∧ z.2.2∈C then 1 else 0) := by
  classical
  haveI : Nonempty ↥C := by obtain ⟨j,hj⟩ := nonemp; exact ⟨⟨j,hj⟩⟩
  let f (i : Fin m) (x : Key m → Bool) (j : ↥C) := x (b,i,j.val)
  let c (i : Fin m) (z : Key m) := if z.1=b ∧ z.2.1=i ∧ z.2.2∈C then 1 else 0
  have reads (i : Fin m) : Can w (f i) (c i) := by
    let key (j : ↥C) : Key m := (b,i,j.val)
    have inj : Function.Injective key := fun _ _ h => Subtype.ext (congrArg (fun z : Key m => z.2.2) h)
    have h := canGather (w := w) (fun j (x : Key m → Bool) => x (key j))
      (fun j z => if key j=z then 1 else 0) (fun j => canRead (by omega) (key j))
      (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show C.card ≤ w by omega)))
    have he : (fun z => ∑ j, if key j=z then 1 else 0) = c i := by
      funext z; rw [sumHits key inj]
      obtain ⟨b',i',j'⟩ := z
      have prop : (∃ j, key j = (b',i',j')) ↔ b'=b ∧ i'=i ∧ j'∈C := by
        constructor
        · rintro ⟨j,e⟩
          cases e
          exact ⟨rfl,rfl,j.property⟩
        · rintro ⟨rfl,rfl,hj⟩; exact ⟨⟨j',hj⟩,rfl⟩
      simp only [c,prop]
    simpa only [he,f,key] using h
  let test (v : ↥C → Bool) := ∀ a d : ↥C, a.val.val+1=d.val.val → v a=true ∨ v d=true
  let edge (u v : ↥C → Bool) := ∀ a, u a=true ∨ v a=true
  have h := canScan hm f c reads test edge (by
    simpa [pow_succ] using (Nat.pow_le_pow_right (by decide : 0<2) room))
  have he : (fun x => decide (PrefixOK f test edge m x)) = (fun x => decide (BandOK C b x)) := by
    funext x; apply congrArg (fun p : Prop => decide p); apply propext
    simp [PrefixOK,BandOK,f,test,edge]
  have hc : (fun z => ∑ i, c i z) = (fun z => if z.1=b ∧ z.2.2∈C then 1 else 0) := by
    funext z; obtain ⟨b',i',j'⟩ := z
    by_cases hb : b'=b <;> by_cases hj : j'∈C <;> simp [c,hb,hj]
  simpa only [he,hc] using h

def pathSite {m : ℕ} (axis : Bool) (track i : Fin m) : Grid m :=
  if axis then (i,track) else (track,i)

def PathOK {m : ℕ} (axis b : Bool) (track : Fin m) (x : Key m → Bool) : Prop :=
  ∀ i j : Fin m, i.val+1=j.val → x (b,pathSite axis track i)=true ∨ x (b,pathSite axis track j)=true

lemma pathFamily {m : ℕ} (hm : 0 < m) (b axis : Bool) :
    Can 2 (fun x => decide (∀ track, PathOK axis b track x))
      (fun z : Key m => if z.1=b then 1 else 0) := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let key (track i : Fin m) : Key m := (b,pathSite axis track i)
  let c (track i : Fin m) (z : Key m) := if key track i=z then 1 else 0
  have read (track : Fin m) : Can 2 (fun x => decide (PathOK axis b track x)) (fun z => ∑ i, c track i z) := by
    have h := canScan hm (fun i (x : Key m → Bool) => x (key track i)) (c track)
      (fun i => canRead (by decide : 1 ≤ 2) _) (fun _ => True) (fun u v => u=true ∨ v=true)
      (by simp)
    have he : (fun x => decide (PrefixOK (fun i (x : Key m → Bool) => x (key track i))
        (fun _ => True) (fun u v => u=true ∨ v=true) m x)) =
        (fun x => decide (PathOK axis b track x)) := by
      funext x; apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      simp [PrefixOK,PathOK,key]
    simpa only [he] using h
  have h := canAll _ _ read (by decide)
  have cost : (fun z => ∑ track, ∑ i, c track i z) = (fun z : Key m => if z.1=b then 1 else 0) := by
    funext z; obtain ⟨b',r,s⟩ := z
    cases axis with
    | false =>
      have each (t : Fin m) : (∑ i, c t i (b',r,s)) = if b=b' ∧ t=r then 1 else 0 := by
        by_cases hb : b=b' <;> by_cases ht : t=r <;> simp [c,key,pathSite,hb,ht]
      simp_rw [each]
      by_cases hb : b=b' <;> simp [hb,eq_comm]
    | true =>
      have each (t : Fin m) : (∑ i, c t i (b',r,s)) = if b=b' ∧ t=s then 1 else 0 := by
        by_cases hb : b=b' <;> by_cases ht : t=s <;> simp [c,key,pathSite,hb,ht]
      simp_rw [each]
      by_cases hb : b=b' <;> simp [hb,eq_comm]
  simpa only [cost,decide_eq_true_eq] using h

lemma pathsCell {m : ℕ} (b : Bool) (x : Key m → Bool) :
    ((∀ t, PathOK false b t x) ∧ (∀ t, PathOK true b t x)) ↔ CellOK b x := by
  constructor
  · rintro ⟨row,col⟩ ⟨i,j⟩ ⟨k,l⟩ (⟨hi,hj⟩ | ⟨hj,hi⟩)
    · change i=k at hi; subst k; exact row i _ _ hj
    · change j=l at hj; subst l; exact col j _ _ hi
  · intro h
    exact ⟨fun r i j e => h (r,i) (r,j) (Or.inl ⟨rfl,e⟩),
      fun c i j e => h (i,c) (j,c) (Or.inr ⟨rfl,e⟩)⟩

lemma layerPair {m w : ℕ} (c : Grid m → ℕ) (hw : 1 ≤ w)
    (each : ∀ b : Bool, Can w (fun x => decide (CellOK b x)) (fun z => if z.1=b then c z.2 else 0)) :
    Can w (fun x => decide (Accept x)) (fun z => c z.2) := by
  classical
  have h := canCombine (each false) (each true) Bool.or (by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) hw)
  have eq (x : Key m → Bool) : (decide (CellOK false x) || decide (CellOK true x)) = decide (Accept x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    change (_ ∨ _) ↔ ∃ b, CellOK b x
    constructor
    · rintro (hf|ht)
      · exact ⟨false,hf⟩
      · exact ⟨true,ht⟩
    · rintro ⟨b,hb⟩; cases b
      · exact Or.inl hb
      · exact Or.inr hb
  have cnt (z : Key m) : (if z.1=false then c z.2 else 0)+(if z.1=true then c z.2 else 0)=c z.2 := by
    cases z.1 <;> simp
  simpa only [eq,cnt] using h

def bandCount (m t : ℕ) := (m-1)/t+1

def coreCols {m t : ℕ} (b : Fin (bandCount m t)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => j.val/t=b.val)

def extraCols {m t : ℕ} (b : Fin (bandCount m t)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => j.val+1=b.val*t)

def cols {m t : ℕ} (b : Fin (bandCount m t)) := coreCols b ∪ extraCols b

def owner {m : ℕ} (t : ℕ) (j : Fin m) : Fin (bandCount m t) :=
  ⟨j.val/t,by
    have h := Nat.div_le_div_right (c := t) (show j.val ≤ m-1 by omega)
    unfold bandCount; omega⟩

lemma memCore {m t : ℕ} (b : Fin (bandCount m t)) (j : Fin m) : j ∈ coreCols b ↔ owner t j = b := by
  simp [coreCols,owner,Fin.ext_iff]

lemma memExtra {m t : ℕ} (b : Fin (bandCount m t)) (j : Fin m) : j ∈ extraCols b ↔ j.val+1=b.val*t := by
  simp [extraCols]

lemma neighborCols {m t : ℕ} (ht : 0<t) (i j : Fin m) (adj : i.val+1=j.val) :
    i∈cols (owner t j) ∧ j∈cols (owner t j) := by
  refine ⟨?_,Finset.mem_union_left _ ((memCore _ _).mpr rfl)⟩
  by_cases h : owner t i = owner t j
  · exact Finset.mem_union_left _ ((memCore _ _).mpr h)
  apply Finset.mem_union_right; apply (memExtra _ _).mpr
  have hle := Nat.div_mul_le_self j.val t
  change i.val+1=j.val/t*t
  by_contra! hn
  have low : j.val/t*t ≤ i.val := by omega
  have h1 := (Nat.le_div_iff_mul_le ht).mpr low
  have h2 := Nat.div_le_div_right (c := t) (show i.val ≤ j.val by omega)
  exact h (Fin.ext (show i.val/t=j.val/t from le_antisymm h2 h1))

lemma colsSize {m t : ℕ} (hm : 0<m) (ht : 0<t) (b : Fin (bandCount m t)) :
    (cols b).Nonempty ∧ (cols b).card ≤ t+1 := by
  classical
  have index : b.val ≤ (m-1)/t := by have := b.isLt; unfold bandCount at this; omega
  have first := (Nat.le_div_iff_mul_le ht).mp index
  let lo : Fin m := ⟨b.val*t,by omega⟩
  refine ⟨⟨lo,Finset.mem_union_left _ ((memCore _ _).mpr (Fin.ext (Nat.mul_div_cancel _ ht)))⟩,?_⟩
  let offset (j : ↥(coreCols b)) : Fin t := ⟨j.val.val % t, Nat.mod_lt _ ht⟩
  have inj : Function.Injective offset := by
    intro i j e
    have ie : i.val.val/t=b.val := congrArg Fin.val ((memCore _ _).mp i.property)
    have je : j.val.val/t=b.val := congrArg Fin.val ((memCore _ _).mp j.property)
    have re : i.val.val % t = j.val.val % t := congrArg Fin.val e
    apply Subtype.ext; apply Fin.ext
    have hi := Nat.mod_add_div i.val.val t
    have hj := Nat.mod_add_div j.val.val t
    rw [ie] at hi; rw [je] at hj; omega
  have small : (coreCols b).card ≤ t := by simpa using Fintype.card_le_of_injective offset inj
  have extra : (extraCols b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext (by have := (memExtra _ _).mp hi; have := (memExtra _ _).mp hj; omega)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add small extra)

def multiplicity {m t : ℕ} (j : Fin m) := ∑ b : Fin (bandCount m t), if j∈cols b then 1 else 0

lemma countCore {m t : ℕ} (j : Fin m) :
    (∑ b : Fin (bandCount m t), if j∈coreCols b then 1 else 0 : ℕ) = 1 := by
  simp [memCore]

lemma columnBudget {m t : ℕ} (ht : 0<t) :
    (∀ j : Fin m, 1 ≤ multiplicity (t := t) j ∧ multiplicity (t := t) j ≤ 2) ∧
    (∑ j : Fin m, multiplicity (t := t) j) ≤ m+(m-1)/t := by
  classical
  let extra (j : Fin m) := ∑ b : Fin (bandCount m t), if j∈extraCols b then 1 else 0
  have hi (j : Fin m) : multiplicity (t := t) j ≤ 1+extra j := by
    rw [← countCore (t := t) j]
    unfold multiplicity extra
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    by_cases a : j∈coreCols b <;> by_cases c : j∈extraCols b <;> simp [cols,a,c]
  have lo (j : Fin m) : 1 ≤ multiplicity (t := t) j := by
    rw [← countCore (t := t) j]
    apply Finset.sum_le_sum
    intro b _
    by_cases a : j∈coreCols b <;> simp [cols,a]
  constructor
  · intro j
    have few : extra j ≤ 1 := by
      change (∑ b : Fin (bandCount m t), if j∈extraCols b then 1 else 0) ≤ 1
      rw [Finset.sum_boole]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ea := (memExtra a j).mp ((Finset.mem_filter.mp ha).2)
      have eb := (memExtra b j).mp ((Finset.mem_filter.mp hb).2)
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right ht (ea.symm.trans eb))
    exact ⟨lo j,by have := hi j; omega⟩
  · have byBand (b : Fin (bandCount m t)) :
        (∑ j : Fin m, if j∈extraCols b then 1 else 0 : ℕ) ≤ if b.val=0 then 0 else 1 := by
      by_cases zero : b.val=0
      · simp [memExtra,zero]
      · simp only [zero,ite_false,Finset.sum_boole]
        apply Finset.card_le_one.mpr
        intro i hi j hj
        have h1 := (memExtra b i).mp ((Finset.mem_filter.mp hi).2)
        have h2 := (memExtra b j).mp ((Finset.mem_filter.mp hj).2)
        exact Fin.ext (by omega)
    have totalExtra : (∑ j : Fin m, extra j) ≤ (m-1)/t := by
      unfold extra
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ b : Fin (bandCount m t), if b.val=0 then 0 else 1 := Finset.sum_le_sum (fun b _ => byBand b)
        _ = _ := by
          change (∑ b : Fin ((m-1)/t+1), if b.val=0 then (0:ℕ) else 1) = (m-1)/t
          rw [Fin.sum_univ_succ]
          simp
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
    rw [Finset.sum_add_distrib] at h
    have hh : (∑ j : Fin m, multiplicity (t := t) j) ≤ m + ∑ j, extra j := by simpa using h
    exact hh.trans (Nat.add_le_add_left totalExtra _)

lemma rowsCover {m t : ℕ} (ht : 0<t) (b : Bool) (x : Key m → Bool) :
    (∀ a : Fin (bandCount m t), BandOK (cols a) b x) ↔ CellOK b x := by
  constructor
  · rintro bands ⟨i,j⟩ ⟨k,l⟩ (⟨hi,hj⟩|⟨hj,hi⟩)
    · change i=k at hi; subst k
      obtain ⟨one,two⟩ := neighborCols ht j l hj
      exact (bands (owner t l)).1 i ⟨j,one⟩ ⟨l,two⟩ hj
    · change j=l at hj; subst l
      have hmem := Finset.mem_union_left (extraCols (owner t j)) ((memCore (owner t j) j).mpr rfl)
      exact (bands (owner t j)).2 i k hi ⟨j,hmem⟩
  · intro all a
    exact ⟨fun i j k hj => all (i,j.val) (i,k.val) (Or.inl ⟨rfl,hj⟩),
      fun i k hi j => all (i,j.val) (k,j.val) (Or.inr ⟨rfl,hi⟩)⟩

lemma strips {m t w : ℕ} (hm : 0<m) (ht : 0<t) (room : t+2 ≤ w) :
    Can w (fun x => decide (Accept (m := m) x)) (fun z => multiplicity (t := t) z.2.2) := by
  classical
  apply layerPair (fun v : Grid m => multiplicity (t := t) v.2) (show 1≤w by omega)
  intro b
  haveI : Nonempty (Fin (bandCount m t)) := ⟨⟨0,by simp [bandCount]⟩⟩
  have each (a : Fin (bandCount m t)) := canBand hm (cols a) (colsSize hm ht a).1 b
    (show (cols a).card+1 ≤ w by have := (colsSize hm ht a).2; omega)
  have h := canAll _ _ each (by omega)
  apply canCongr h
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact rowsCover ht b x
  · intro z; by_cases e : z.1=b <;> simp [multiplicity,e]

lemma stripParameters {m K : ℕ} (hm : 2 ≤ m) :
    ∃ t : ℕ, 0<t ∧ t+2 ≤ 6*(1+m^2/(m+K)) ∧ 2*m*((m-1)/t) ≤ K := by
  let B := 1+K/(2*m)
  let t := (m-1)/B+1
  let scale := 1+m^2/(m+K)
  have hB : 0<B := by simp [B]
  have ht : 0<t := by simp [t]
  have hscale : 0<scale := by simp [scale]
  have mpos : 0<2*m := by omega
  have md : 0<m+K := by omega
  have low : m-1 < t*B := (Nat.div_lt_iff_lt_mul hB).mp (show (m-1)/B<t by dsimp [t]; omega)
  have cuts : (m-1)/t<B := (Nat.div_lt_iff_lt_mul ht).mpr (by simpa [Nat.mul_comm] using low)
  have quota : 2*m*((m-1)/t) ≤ K := by
    have h : (m-1)/t ≤ K/(2*m) := by dsimp [B] at cuts; omega
    have z := (Nat.le_div_iff_mul_le mpos).mp h
    simpa [Nat.mul_comm] using z
  have Ksmall : K < B*(2*m) := (Nat.div_lt_iff_lt_mul mpos).mp (by dsimp [B]; omega)
  have size : m^2 < scale*(m+K) := (Nat.div_lt_iff_lt_mul md).mp (by dsimp [scale]; omega)
  have mh : m ≤ m*B := by simpa using Nat.mul_le_mul_left m (show 1≤B by omega)
  have hsum : m+K < 3*m*B := by nlinarith
  have z := Nat.mul_lt_mul_of_pos_left hsum hscale
  have big : m < (3*scale)*B := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    nlinarith
  have tsmall : (m-1)/B < 3*scale := (Nat.div_lt_iff_lt_mul hB).mpr (by omega)
  refine ⟨t,ht,?_,quota⟩
  change t+2 ≤ 6*scale
  dsimp [t]; omega

lemma twice {m : ℕ} (hm : 0<m) :
    Can 2 (fun x => decide (Accept (m := m) x)) (fun _ => 2) := by
  classical
  apply layerPair (fun _ => 2) (by decide)
  intro b
  have h := canCombine (pathFamily hm b false) (pathFamily hm b true) Bool.and (by simp)
  have eq (x : Key m → Bool) :
      (decide (∀ t, PathOK false b t x) && decide (∀ t, PathOK true b t x)) = decide (CellOK b x) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using pathsCell b x
  have cnt (z : Key m) : (if z.1=b then 1 else 0)+(if z.1=b then 1 else 0)=(if z.1=b then 2 else 0 : ℕ) := by
    split <;> simp_all
  simpa only [eq,cnt] using h

def Works (m K w repeats : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let V := Fin m × Fin m
  let X := Bool × V
  let adj := fun (v t : V) =>
    (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)
  let accept := fun (x : X → Bool) =>
    ∃ b : Bool, ∀ v t : V, adj v t → x (b,v)=true ∨ x (b,t)=true
  let works := fun (w repeats : Nat) =>
    let Z := Fin (2^w)
    ∃ N : Nat, 0 < N ∧ ∃ op : Fin N → X ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      (Finset.univ.filter (fun j => ∃ v, op j = Sum.inl v)).card ≤ 2*m^2+K ∧
      (∀ v : X, let count := (Finset.univ.filter (fun j => op j = Sum.inl v)).card
                1 ≤ count ∧ count ≤ repeats) ∧
      ∃ (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ x : X → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = match op j with
            | Sum.inl v => leaf j (x v)
            | Sum.inr (a,b) => merge j (val a) (val b)) ∧
          ∀ j, j.val+1=N → (out (val j)=true ↔ accept x)
  works w repeats

lemma necessary {m K w repeats : ℕ} (hm : 2 ≤ m) (h : Works m K w repeats) :
    1+m^2/(m+K) ≤ 104*w := by
  classical
  obtain ⟨N,hN,op,dag,par,budget,vis,rd,mix,out,ev⟩ := h
  let root : Fin N := ⟨N-1,by omega⟩
  have hroot : root.val+1=N := by dsimp [root]; omega
  apply lowerBound hm hN op dag (rd := rd) (mix := mix) (out := out) (root := root)
  · intro i
    convert par i using 1 <;> first | rfl | (congr 1 <;> ext j <;> simp only [Finset.mem_filter])
  · convert budget using 1 <;> first | rfl | (congr 1 <;> ext j <;> simp only [leaves,Finset.mem_filter])
  · intro k
    convert (vis k).1 using 1 <;> first | rfl | (congr 1 <;> ext j <;> simp only [occurrences,Finset.mem_filter])
  · intro x
    obtain ⟨v,law,outcome⟩ := ev x
    refine ⟨v,?_,outcome root hroot⟩
    intro j
    have eq := law j
    cases hop : op j with
    | inl k => simpa only [hop,Sum.elim_inl] using eq
    | inr p => obtain ⟨a,b⟩ := p; simpa only [hop,Sum.elim_inr] using eq

lemma sufficient {m K w : ℕ} {c : Key m → ℕ} (h : Can w (fun x => decide (Accept x)) c)
    (budget : (∑ k, c k) ≤ 2*m^2+K) (vis : ∀ k, 1 ≤ c k ∧ c k ≤ 2) : Works m K w 2 := by
  classical
  obtain ⟨t,read,eval,counts⟩ := h
  haveI : Inhabited (Fin (2^w)) := ⟨⟨0,by positivity⟩⟩
  have freq (z : Key m) : (occurrences t.opOf z).card=c z := by
    rw [← counts,← t.opOf_freq] <;> congr 1 <;> ext j <;> simp only [occurrences,Finset.mem_filter]
  refine ⟨t.size,t.size_pos,t.opOf,t.opOf_dag,?_,?_,?_,t.readBitOf,t.mergeOf,read,?_⟩
  · intro i
    convert t.opOf_parent i using 1 <;> first | rfl | (congr 1 <;> ext j <;> simp only [Finset.mem_filter])
  · have bound : (leaves t.opOf).card ≤ 2*m^2+K := by simpa only [countLeaves,freq] using budget
    convert bound using 1 <;> first | rfl | (congr 1 <;> ext j <;> simp only [leaves,Finset.mem_filter])
  · intro z
    dsimp only
    convert vis z using 2 <;> rw [← freq z] <;> congr 1 <;> ext j <;> simp only [occurrences,Finset.mem_filter]
  · intro x
    refine ⟨t.evalVec x,?_,?_⟩
    · intro j
      have eq := t.evalVec_spec x j
      cases hop : t.opOf j with
      | inl k => simpa only [hop,Sum.elim_inl] using eq
      | inr p => obtain ⟨a,b⟩ := p; simpa only [hop,Sum.elim_inr] using eq
    · intro j hj
      rw [t.evalVec_root x j hj,eval]
      exact ⟨fun e => of_decide_eq_true (p := Accept x) e, fun a => decide_eq_true (show Accept x from a)⟩

lemma columnSum {m : ℕ} (c : Fin m → ℕ) :
    (∑ z : Key m, c z.2.2) = 2*m*(∑ j, c j) := by
  simp [Key,Grid,Fintype.sum_prod_type] <;> ring

end PEqualNP.Outside.L_lib_2794_aux

open PEqualNP.Outside.L_lib_2794_aux in
theorem PEqualNP.Outside.L_lib_2794 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m K : Nat, 2 ≤ m →
  let V := Fin m × Fin m
  let X := Bool × V
  let adj := fun (v t : V) =>
    (v.1=t.1 ∧ v.2.val+1=t.2.val) ∨ (v.2=t.2 ∧ v.1.val+1=t.1.val)
  let accept := fun (x : X → Bool) =>
    ∃ b : Bool, ∀ v t : V, adj v t → x (b,v)=true ∨ x (b,t)=true
  let works := fun (w repeats : Nat) =>
    let Z := Fin (2^w)
    ∃ N : Nat, 0 < N ∧ ∃ op : Fin N → X ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      (Finset.univ.filter (fun j => ∃ v, op j = Sum.inl v)).card ≤ 2*m^2+K ∧
      (∀ v : X, let count := (Finset.univ.filter (fun j => op j = Sum.inl v)).card
                1 ≤ count ∧ count ≤ repeats) ∧
      ∃ (leaf : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ x : X → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = match op j with
            | Sum.inl v => leaf j (x v)
            | Sum.inr (a,b) => merge j (val a) (val b)) ∧
          ∀ j, j.val+1=N → (out (val j)=true ↔ accept x)
  let scale := 1+m^2/(m+K)
  (∀ w, works w (2*m^2+K) → scale ≤ 104*w) ∧
    works (6*scale) 2 ∧ (2*m^2 ≤ K → works 2 2)) := by
  intro m K hm
  change (∀ w, Works m K w (2*m^2+K) → 1+m^2/(m+K) ≤ 104*w) ∧
    Works m K (6*(1+m^2/(m+K))) 2 ∧ (2*m^2 ≤ K → Works m K 2 2)
  refine ⟨fun _ h => necessary hm h,?_,?_⟩
  · obtain ⟨t,ht,room,quota⟩ := stripParameters (K := K) hm
    obtain ⟨each,total⟩ := columnBudget (m := m) ht
    apply sufficient (strips (by omega) ht room)
    · rw [columnSum]
      have bound := Nat.mul_le_mul_left (2*m) total
      nlinarith
    · exact fun z => each z.2.2
  · intro enough
    apply sufficient (twice (by omega))
    · simp [Key,Grid2793.Grid]
      nlinarith
    · intro k; decide
