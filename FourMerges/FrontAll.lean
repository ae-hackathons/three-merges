import FourMerges.FrontThird
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x x z q z Z u v o i j w t)
include tr

theorem spendH (qx : q≠x) (qz : q≠z) (co : Color (input n s) A q x) :
    (Spend G A).card≤H.card := by
  unfold Spend
  apply le_trans card_image_le
  apply card_le_card
  intro i hi
  obtain ⟨m,a⟩ := mem_filter.mp hi
  have prev : ¬(0<i ∧ i-1∈G) := by
    rintro ⟨p,k⟩
    have e : s (i-1+1)=x := (tr.first.pair _ k).2.2
    rw [Nat.sub_add_cancel p] at e
    exact qx ((co i m).2.1.symm.trans e)
  exact fullChoice tr.second qz
    ⟨(co _ m).1,fun h => qx ((co _ m).2.1.symm.trans (tr.first.pair _ h).2.1)⟩
    ((ite_eq_right prev).trans (co _ m).2.1) (ite_eq_left a)

theorem frontLast (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (xa : Color (input n s) A x x) (qb : Color (input n s) B q x)
    (cq : Color (input n s) C x q) (f : Color (input n s) F x u) : False := by
  have ux : u≠x := by rintro rfl;exact frontDiff tr qx qz a.last.mid bad.last.mid xa f
  have uq : u≠q := by rintro rfl;exact frontDiff tr qx qz a.mid.swap.last.mid bad.mid.swap.last.mid cq f
  obtain ⟨_,_,uz,small,cap,free,uf⟩ := frontR tr qx qz a.f f ux uq (frontHigher tr qx qz a.last.mid.swap bad.last.mid.swap)
  obtain ⟨cm,fc,cf⟩ := rightQ tr qx qz uq ux uz a.c cq
  obtain ⟨bm,fb,bx⟩ := leftQ tr qx qz uq ux a.b qb
  have h := spendH tr qx qz qb
  have big : H.card<A.card ∧ H.card<B.card := by
    have := bad.bad;have := bad.one;have := bad.two;have := bad.three;have := bad.four
    have sm : F.card≤2*J.card+2*K.card := by unfold D at small;omega
    clear small
    omega
  have ds := frontOverlap tr a.ab xa qb qx (.inl big)
  have cs := disjoint_union_left.mpr ⟨feeSep (G:=G) a.ac.sep,feeApart (A:=B) (B:=C) tr.first.space⟩
  have fs := disjoint_union_left.mpr ⟨feeSep (G:=G) a.af.sep,feeApart (A:=B) (B:=F) tr.first.space⟩
  have room := (card_le_card (union_subset (union_subset (union_subset (frontSub tr xa)
    (show Spend G B ⊆ Pool G from spendSub.trans subset_union_left)) (feeSub (A:=C)))
    (feeSub (A:=F)))).trans (pool_card G)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨fs,feesSep a.cf.sep⟩),
    card_union_of_disjoint cs,card_union_of_disjoint ds] at room
  have cf1 := freeAdd (A:=C) (G:=G)
  have ff1 := freeAdd (A:=F) (G:=G)
  let N := A.card+B.card+C.card+F.card
  have s : N≤G.card+6*H.card := bad.small
  have four : N≤2*G.card+4*J.card := by
    have s1 : (Free G C).card≤2*J.card := fc.trans (min_le_left ..)
    unfold N; omega
  have f1 : 16*(G.card+H.card+J.card+K.card)<9*N := bad.bad
  by_cases e : v=x
  · have bb := bx e
    have v1 : N≤2*G.card+3*J.card+K.card := by
      have s1 : (Free G C).card≤2*J.card := fc.trans (min_le_left ..)
      unfold N; omega
    have v2 : N≤2*G.card+2*H.card+J.card+K.card := by
      have := bad.one;have := bad.three; unfold N;omega
    have v3 : N≤G.card+3*H.card+2*J.card+3*K.card := by
      have := bad.one; unfold N;omega
    clear room cf1 ff1
    omega
  have six : N≤2*G.card+6*K.card := by
    have := uf e;have := cf e; unfold N; omega
  omega

theorem frontKinds (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F) :
    Color (input n s) A q x ∨ Color (input n s) A x q ∨ Color (input n s) A x u ∨
      Color (input n s) A x x := by
  by_cases start : ∃ l, Color (input n s) A x l
  case neg => exact .inl (frontOther tr qx qz a.a (frontTall tr qx qz a bad) start)
  obtain ⟨l,h⟩ := start
  by_cases e : l=x
  · subst l;exact .inr (.inr (.inr h))
  by_cases p : l=q
  · subst l;exact .inr (.inl h)
  have k := (frontR tr qx qz a.a h e p (frontHigher tr qx qz a bad)).1
  rw [k] at h
  exact .inr (.inr (.inl h))

theorem frontFixed (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A x x) : False := by
  have ty {B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F) :
      Color (input n s) B q x ∨ Color (input n s) B x q ∨ Color (input n s) B x u := by
    rcases frontKinds tr qx qz g.swap l.swap with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    exact (frontDiff tr qx qz g l ca h).elim
  exact threeTypes (L:=fun S => Color (input n s) S q x) (M:=fun S => Color (input n s) S x q)
    (R:=fun S => Color (input n s) S x u)
    (fun g l => frontDiff tr qx qz g.swap.mid l.swap.mid)
    (fun g l => frontDiff tr qx qz g.swap.mid l.swap.mid)
    (fun g l => frontDiff tr qx qz g.swap.mid l.swap.mid)
    (fun g l => frontLast tr qx qz g l ca)
    a bad (ty a bad) (ty a.mid bad.mid) (ty a.last.mid bad.last.mid)

theorem frontResult (qx : q≠x) (qz : q≠z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have a := contest t1 t2 t3 t4
  have b := loss (bundle tr) t1 t2 t3 t4 fail
  have ty {A B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F) :
      Color (input n s) A q x ∨ Color (input n s) A x q ∨ Color (input n s) A x u := by
    rcases frontKinds tr qx qz g l with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    exact (frontFixed tr qx qz g l h).elim
  have all {B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F)
      (h : Color (input n s) B q x) (j : Color (input n s) C x q) (k : Color (input n s) F x u) : False := by
    rcases ty g l with t|t|t
    · exact frontDiff tr qx qz g l t h
    · exact frontDiff tr qx qz g.mid l.mid t j
    exact frontDiff tr qx qz g.last.mid l.last.mid t k
  exact threeTypes (L:=fun S => Color (input n s) S q x) (M:=fun S => Color (input n s) S x q)
    (R:=fun S => Color (input n s) S x u)
    (fun g l => frontDiff tr qx qz g.swap.mid l.swap.mid)
    (fun g l => frontDiff tr qx qz g.swap.mid l.swap.mid)
    (fun g l => frontDiff tr qx qz g.swap.mid l.swap.mid) all
    a b (ty a.swap b.swap) (ty a.mid.swap b.mid.swap) (ty a.last.mid.swap b.last.mid.swap)
end BPE.Four

