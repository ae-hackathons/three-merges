import FourMerges.LastFree
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z y Z u v o i j w t)
include tr

theorem shareY (ne : x≠y) (rx : r≠x) (ry : r≠y)
    (a : Rule n s A) (l : Linked n s A B)
    (ca : Color (input n s) A y y) (cb : Color (input n s) B y r)
    (ha : D J.card K.card<A.card) (hb : D J.card K.card<B.card) :
    A.card+B.card≤G.card+(Unspent G H A).card+(Unspent G H B).card := by
  let S := A ∪ B
  let U := H.filter (fun i => i+1∈S)
  have sub : U ⊆ AfterSet G := by
    intro i hi
    obtain ⟨⟨hn,_⟩,e,_⟩ := tr.second.choice.pair _ (mem_filter.mp hi).1
    have no := tr.fresh i (by omega)
    simp only [after] at e
    split at e
    · rename_i h;exact mem_image.mpr ⟨_,h.2,Nat.sub_add_cancel h.1⟩
    contradiction
  have ds : Disjoint (Fee G S) U := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨p,h⟩ := mem_filter.mp hj
    have m : i∈A := by
      rcases mem_union.mp (mem_inter.mp hi).1 with a|b
      · exact a
      have k := (tr.second.choice.pair i p).2.2
      have := tr.fy
      have v : s (i+1)=r := (cb _ b).2.2
      simp only [after] at k;split at k <;> omega
    rcases mem_union.mp h with c|c
    · obtain ⟨_,t⟩ := a
      have := t.round.thin _ m _ c (by omega);omega
    have e : s i=y := (ca _ m).2.1
    have f : s (i+1)=y := (cb _ c).2.1
    have g : s (i+2)=r := (cb _ c).2.2
    have := neighborSize l m c (b:=D J.card K.card) (by
      rw [e,f,g];exact fun t s => yyNext tr ne rx ry t s)
    omega
  have paid := card_le_card (union_subset (show Fee G S ⊆ AfterSet G from inter_subset_right) sub)
  rw [card_union_of_disjoint ds,afterSize] at paid
  have goal : S ⊆ Fee G S ∪ AfterSet U ∪ Unspent G H A ∪ Unspent G H B := by
    intro i hi
    by_cases e : i∈AfterSet G
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hi,e⟩)))
    by_cases h : i∈AfterSet H
    · obtain ⟨j,m,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨_,mem_filter.mpr ⟨m,hi⟩,rfl⟩)))
    rcases mem_union.mp hi with a|b
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,e⟩,h⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨b,e⟩,h⟩)
  have k := card_le_card goal
  have := card_union_le (Fee G S ∪ AfterSet U ∪ Unspent G H A) (Unspent G H B)
  have := card_union_le (Fee G S ∪ AfterSet U) (Unspent G H A)
  have := card_union_le (Fee G S) (AfterSet U)
  have e : S.card=A.card+B.card := card_union_of_disjoint l.sep
  have := afterSize (A:=U);omega

theorem shareImpossible (ne : x≠y) (ux : u≠x) (uy : u≠y) (vy : v≠y)
    (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A y y) (cb : Color (input n s) B y u)
    (ha : D J.card K.card<A.card) (hb : D J.card K.card<B.card)
    (am : A.card≤M H.card J.card K.card)
    (cc : C.card≤H.card+J.card) : False := by
  have sh := shareY tr ne ux uy a.a a.ab ca cb ha hb
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<B.card by omega)
  have hn : i<n := (cb i hi).1
  have uz : u≠z := (show s (i+1)=u from (cb i hi).2.2) ▸ tr.fresh _ (by omega)
  obtain ⟨l,m⟩ := untouchedY tr ne ne.symm tr.fy a.a ca
  obtain ⟨h,k⟩ := untouchedY tr ne ux uz a.b cb
  have ac := tr.third.choice.best _ _ _ l m
  have ad := stillBound tr.third.step tr.fourth.best l m vy.symm uy.symm (.inl uy.symm)
  have bc := tr.third.choice.best _ _ _ h k
  have bd := ordinary tr.third.step tr.fourth.best h k (by unfold Flip;omega)
  have la := am.trans (min_le_left ..)
  have lb := (lastLeft tr ne a.b ux uy cb (by unfold D at hb;omega)).1
  have := bad.bad
  have := bad.four
  omega
end BPE.Four

