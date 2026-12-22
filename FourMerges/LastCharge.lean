import FourMerges.LastNormal
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


variable (tr : Trace n s G H J K x y z z y Z u v o i j w t)
include tr

theorem spendLast (ne' : x≠y) (h : Rule n s B)
    (co : Color (input n s) B l x) (ly : l≠y) :
    B.card ≤ (Spend G B).card + J.card ∧
    (¬Flip u v l x → B.card ≤ (Spend G B).card + 2*K.card) := by
  let g := bundle tr
  obtain ⟨_,t⟩ := h
  let V := B.filter (fun i => i+1 ∉ G)
  have low : Color w V l x ∧ Spaced w V := by
    apply still tr.second.step _ _ ly tr.fx (.inr ne')
    · intro j hj
      obtain ⟨m,no⟩ := mem_filter.mp hj
      have h : ¬(0<j ∧ j-1∈G) := by
        rintro ⟨p,a⟩
        have k : s (j-1+1)=y := (g.chosen _ a).2.2
        rw [Nat.sub_add_cancel p] at k
        exact ly ((co j m).2.1.symm.trans k)
      exact ⟨⟨(co j m).1,fun a => ne' ((co j m).2.2.symm.trans (g.chosen _ a).2.2)⟩,
        (ite_eq_right h).trans (co j m).2.1,(ite_eq_right no).trans (co j m).2.2⟩
    · intro j hj k hk lt
      obtain ⟨m,no⟩ := mem_filter.mp hj
      have e := (mem_filter.mp hk).1
      have hn : k<n := (co k e).1
      have := t.round.thin j m k e lt
      exact ⟨j+1,by omega,by omega,by omega,no⟩
  have e := card_filter_add_card_filter_not (s:=B) (fun i => i+1∈G)
  unfold Spend
  rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) from fun _ _ => Nat.succ.inj)]
  have := tr.third.choice.best _ _ _ low.1 low.2
  have hi : V.card+(B.filter (fun i => i+1∈G)).card = B.card := by unfold V;omega
  refine ⟨by omega,fun miss => ?_⟩
  have := ordinary tr.third.step tr.fourth.best low.1 low.2 miss
  omega

theorem lastTx (ne : x≠y) 
    (l : Linked n s A B) (lead : Lead n s x y H.card A)
    (hi : H.card<B.card) (co : Color (input n s) B r x) (ry : r≠y) :
    Disjoint A (Spend G B) := by
  apply disjoint_left.mpr
  intro k hk hm
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
  have b' := (mem_filter.mp hi').1
  have e : s i≠y := fun f => ry ((co i b').2.1.symm.trans f)
  have f : s (i+1)=x := (lead.1 _ hk).2.1
  have p : s (i+2)=y := (lead.1 _ hk).2.2
  have := neighborSize (Or.symm l) b' hk (b:=H.card) (fun a b =>
    shield_triple (bundle tr).toRun ne (.inl ⟨e,f,p⟩) a b)
  have := lead.2;omega

theorem lastY (ne : x≠y) (rx : r≠x) 
    (l : Linked n s A B) (lead : Lead n s x y H.card A)
    (hi : H.card<B.card) (co : Color (input n s) B y r) :
    Disjoint (AfterSet A) B := by
  apply disjoint_left.mpr
  intro k hk hm
  obtain ⟨i,m,rfl⟩ := mem_image.mp hk
  have e : s i=x := (lead.1 i m).2.1
  have f : s (i+1)=y := (lead.1 i m).2.2
  have p : s (i+2)≠x := fun h => rx ((co _ hm).2.2.symm.trans h)
  have := neighborSize l m hm (b:=H.card) (fun a b =>
    shield_triple (bundle tr).toRun ne (.inr ⟨e,f,p⟩) a b)
  have := lead.2;omega

theorem lastLoop (ne : x≠y)  (hc : J.card≤k ∨ (¬ Flip u v z x ∧ 2*K.card≤k))
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=x ∧ s (i+1)=y ∧ s (i+2)=x)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) :
    A.card ≤ min (G.card-H.card) (H.card+k) := by
  let g := bundle tr
  have sub : A⊆G := by
    intro i hi
    obtain ⟨m,e,h,_⟩ := copies i hi
    exact g.toRun.forced ne (by omega) e h
  have li (i) (hi : i∈A) : (after n s G z).live (i+1) ∧ (after n s G z).L (i+1)=z := by
    exact ⟨⟨(copies i hi).1,fun e => ne ((tr.first.pair _ e).2.1.symm.trans
      (copies i hi).2.2.1)⟩,ite_eq_left ⟨by omega,sub hi⟩⟩
  have ri (i) (hi : i∈A) : (after n s G z).R (i+1)=x ∨ (after n s G z).R (i+1)=z := by
    by_cases m : i+2∈G
    · exact .inr (ite_eq_left m)
    exact .inl ((ite_eq_right m).trans (copies i hi).2.2.2)
  have qx := ne.symm
  have qz := tr.fy
  refine le_min ?_ ?_
  · have ds : Disjoint (AfterSet A) H := by
      apply disjoint_left.mpr
      intro i hi h
      obtain ⟨l,m,rfl⟩ := mem_image.mp hi
      have := ri l m
      have := (tr.second.choice.pair _ h).2.2;omega
    have hs : H⊆AfterSet G := by
      intro i hi
      obtain ⟨⟨n',_⟩,h,_⟩ := tr.second.choice.pair _ hi
      have no := tr.fresh i (by omega)
      simp only [after] at h
      split at h
      · rename_i p
        exact mem_image.mpr ⟨_,p.2,Nat.sub_add_cancel p.1⟩
      contradiction
    have := card_le_card (union_subset (show AfterSet A ⊆ AfterSet G from image_mono _ sub) hs)
    rw [card_union_of_disjoint ds,afterSize,afterSize] at this
    omega
  have tw : Twin (after n s G z) (AfterSet A) z x z z := by
    constructor
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact ⟨(li i hi).1,(ri i hi).imp (fun e => ⟨(li i hi).2,e⟩) (fun e => ⟨(li i hi).2,e⟩)⟩
    intro k hk l hl lt _ _
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    exact apart g.toRun (copies j hj).1 (by have := far i hi j hj (by omega);omega)
  rw [← afterSize (A:=A)]
  apply divide tw
  intro L R a b c d
  have := tr.second.choice.best _ _ _ c d
  obtain ⟨l,r⟩ := still tr.second.step a b qz.symm tr.fx (.inr qx.symm)
  rcases hc with h|⟨e,f⟩
  · have := tr.third.choice.best _ _ _ l r;omega
  have := ordinary tr.third.step tr.fourth.best l r e;omega

theorem lastTouch (ne : x≠y) 
    (l : Linked n s A B) (lead : Lead n s x y H.card A) (rev : Color (input n s) B y x)
    (touch : ¬ Disjoint (AfterSet A) B)
    (hc : J.card≤k ∨ (¬ Flip u v z x ∧ 2*K.card≤k)) :
    min A.card B.card ≤ min (G.card-H.card) (H.card+k) := by
  obtain ⟨i,m,h⟩ := not_disjoint_iff.mp touch
  obtain ⟨j,p,rfl⟩ := mem_image.mp m
  have x' : s j=x := (lead.1 j p).2.1
  have y' : s (j+1)=y := (rev _ h).2.1
  have r' : s (j+2)=x := (rev _ h).2.2
  exact min_le_iff.mpr (neighborSize l p h (by
    rw [x',y',r'];exact fun a b => lastLoop tr ne hc a b))

end BPE.Four
