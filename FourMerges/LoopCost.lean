import FourMerges.BackPay
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr

theorem loopCost (ne : x≠y) (ext : Away x y z q) (hc : J.card≤k ∨ (¬ Flip u v z x ∧ 2*K.card≤k))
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
  obtain ⟨qx,_,qz⟩ := ext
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

theorem touchGuard (ne : x≠y) (ext : Away x y z q)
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
    rw [x',y',r'];exact fun a b => loopCost tr ne ext hc a b))

theorem touchImpossible (ne : x≠y) (ext : Away x y z q)
    (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) (rev : Color (input n s) B y x)
    (cv : LinkCost n s x y q u v H.card J.card K.card C)
    (reg : F.card≤M H.card J.card K.card) :
    Disjoint (AfterSet A) B := by
  by_contra touch
  have basic := touchGuard tr ne ext a.ab lead rev touch (k:=J.card) (.inl le_rfl)
  have cap := cv.2.2.1
  have one := bad.one
  have two := bad.two
  have := ab tr
  have combo : min A.card B.card + C.card ≤ 2*H.card+J.card+2*K.card := by
    by_cases e : Flip u v z x
    · have := tr.fx
      have := tr.fy
      obtain ⟨l,r,f⟩ := ext
      unfold Flip at e
      have := cv.2.2.2.2 (by omega) (by omega)
      omega
    have := touchGuard tr ne ext a.ab lead rev touch (k:=2*K.card) (.inr ⟨e,le_rfl⟩)
    omega
  have cap' : min A.card B.card+C.card≤2*H.card+2*J.card := by omega
  have bound : A.card+B.card≤2*G.card-H.card := by omega
  have fail := bad.bad
  unfold M D at reg
  omega
end BPE.Four

