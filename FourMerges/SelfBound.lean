import FourMerges.SelfSlots
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x x z z x Z u v o i j w t)
include tr

theorem twoHeavy (xf : x≠Z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ha : HeavySelf n s x J.card K.card A) (hb : HeavySelf n s x J.card K.card B) : False := by
  let big := HeavySelf n s x J.card K.card
  have sub := union_subset (selfSub tr ha.2) (selfSub tr hb.2)
  have size := pool_card G
  have hi := bad.strong
  have three {U V} (g : Contest n s A B U V)
      (l : Loss G.card H.card J.card K.card A B U V) (h : big U) : False := by
    have r := union_subset sub (selfSub tr h.2)
    have j := l.strong
    by_cases p : big V
    · have k := card_le_card (union_subset r (selfSub tr p.2))
      rw [g.count] at k;omega
    have k := card_le_card r
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨g.ac.sep,g.bc.sep⟩),
      card_union_of_disjoint g.ab.sep] at k
    have := (outsideSelf tr xf g.f p).cap
    unfold D at j;omega
  obtain ⟨U,su,cu,du,pu⟩ := put tr xf a ha hb (three a bad)
  obtain ⟨V,sv,cv,dv,pv⟩ := put tr xf a.last ha hb (three a.last bad.last)
  have sep : Disjoint U V := by
    apply disjoint_left.mpr
    intro k h m
    rcases pu k h with p|p <;> rcases pv k m with q|q
    · exact disjoint_left.mp a.cf.sep p.2 q.2
    · exact q.1 p.1
    · exact p.1 q.1
    exact disjoint_left.mp a.cf.sep p.2 q.2
  have k := card_le_card (union_subset (union_subset sub su) sv)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dv,sep⟩),
    card_union_of_disjoint du,card_union_of_disjoint a.ab.sep] at k
  omega

theorem triple_self
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_cases dead : H.card=0
  · exact exhausted tr dead t1 t2 t3 t4
  have := ab tr
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<G.card by omega)
  have hn : m<n := (tr.first.pair _ hm).1
  have xf : x≠Z := (show s m=x from (tr.first.pair _ hm).2.1) ▸ tr.fresh2 m (by omega)
  by_contra! fail
  have a := contest t1 t2 t3 t4
  have b := loss (bundle tr) t1 t2 t3 t4 fail
  let big := HeavySelf n s x J.card K.card
  have one {A B C F} (g : Contest n s A B C F)
      (l : Loss G.card H.card J.card K.card A B C F) (h : big A) : False :=
    threeRegular tr xf g.swap.mid.last l.swap.mid.last (twoHeavy tr xf g l h)
      (twoHeavy tr xf g.mid l.mid h) (twoHeavy tr xf g.last.mid l.last.mid h)
  exact threeRegular tr xf a b (one a b) (one a.swap b.swap) (one a.mid.swap b.mid.swap)
end BPE.Four

