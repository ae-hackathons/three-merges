import FourMerges.LastCharge
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z y Z u v o i j w t)
include tr

theorem lastBack (ne : x≠y) 
    (lead : Lead n s x y H.card A) (h : Rule n s B) (co : Color (input n s) B y x)
    (away : Disjoint (AfterSet A) B) (c : Rule n s C) (cv : Color (input n s) C y y)
    (apart' : Disjoint (AfterSet A) C) (bc' : Disjoint B C) :
    A.card+B.card+C.card≤G.card+H.card+2*D J.card K.card := by
  obtain ⟨_,t'⟩ := h
  let R := B \ AfterSet G
  let U := R.filter (fun i => i+1∈G)
  let V := R.filter (fun i => i+1∉G)
  let g := bundle tr
  have info (i) (hi : i∈R) : (after n s G z).live i ∧ (after n s G z).L i=y := by
    obtain ⟨k,m⟩ := mem_sdiff.mp hi
    have no : ¬(0<i ∧ i-1∈G) := fun a => m (mem_image.mpr ⟨_,a.2,Nat.sub_add_cancel a.1⟩)
    exact ⟨⟨(co _ k).1,fun a => ne ((tr.first.pair _ a).2.1.symm.trans (co _ k).2.1)⟩,
      (ite_eq_right no).trans (co _ k).2.1⟩
  have small : U.card≤H.card := by
    by_cases e : U=∅
    · simp [e]
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr e
    have cu : Color (after n s G z) U y z := by
      intro i hi
      obtain ⟨m,p⟩ := mem_filter.mp hi
      exact ⟨(info _ m).1,(info _ m).2,ite_eq_left p⟩
    have su : Spaced (after n s G z) U := by
      intro i hi j hj lt
      by_contra no
      exact tr.fy ((cu j hj).2.1.symm.trans (((tr.second.coherent i j
        ⟨(cu i hi).1,(cu j hj).1,lt,no⟩).symm).trans (cu i hi).2.2))
    exact g.tail.cap _ _ _ cu su
  have va : Color (after n s G z) V y x := by
    intro i hi
    obtain ⟨k,m⟩ := mem_filter.mp hi
    exact ⟨(info i k).1,(info i k).2,(ite_eq_right m).trans (co i (mem_sdiff.mp k).1).2.2⟩
  have vs : Spaced (after n s G z) V := by
    intro i hi j hj lt
    have := t'.round.thin _ (mem_sdiff.mp (mem_filter.mp hi).1).1 _
      (mem_sdiff.mp (mem_filter.mp hj).1).1 lt
    have := (va j hj).1.1
    exact ⟨i+1,by omega,by omega,by omega,(mem_filter.mp hi).2⟩
  have cap : V.card≤D J.card K.card := by
    by_cases e : V=∅
    · simp [e]
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr e
    have m := (mem_sdiff.mp (mem_filter.mp hk).1).1
    have hn : k<n := (co k m).1
    have yf : y≠Z := (show s k=y from (co k m).2.1) ▸ tr.fresh2 k (by omega)
    have xf : x≠Z := (show s (k+1)=x from (co k m).2.2) ▸ tr.fresh2 _ (by omega)
    have := tr.fx
    have := tr.fy
    exact good g.step2 g.last va vs (by unfold Flip;omega) ⟨yf,xf⟩
  have y' : (C \ AfterSet G).card≤D J.card K.card := afterYBound tr ne ne.symm c cv
  have le := card_le_card (union_subset (union_subset
    (show AfterSet A ⊆ AfterSet G from image_mono _ (leadSub tr ne lead))
    (show B ∩ AfterSet G ⊆ AfterSet G from inter_subset_right))
    (show C ∩ AfterSet G ⊆ AfterSet G from inter_subset_right))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨Disjoint.mono_right inter_subset_left apart',
      Disjoint.mono inter_subset_left inter_subset_left bc'⟩),
    card_union_of_disjoint (Disjoint.mono_right inter_subset_left away),afterSize,afterSize] at le
  have e : U.card+V.card=R.card := card_filter_add_card_filter_not _
  have f : R.card+(B ∩ AfterSet G).card=B.card := card_sdiff_add_card_inter ..
  have := card_sdiff_add_card_inter C (AfterSet G)
  omega


theorem finalTouch (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) (rev : Color (input n s) B y x)
    (co : Color (input n s) C r x) (ry : r≠y) (high : J.card<C.card)
    (reg : F.card≤M H.card J.card K.card) :
    Disjoint (AfterSet A) B := by
  by_contra touch
  have basic := lastTouch tr ne a.ab lead rev touch (k:=J.card) (.inl le_rfl)
  have m := lastRight tr ne a.c ry co high
  have cap := m.1
  have one := bad.one
  have two := bad.two
  have := ab tr
  have combo : min A.card B.card + C.card ≤ 2*H.card+J.card+2*K.card := by
    by_cases e : Flip u v z x
    · obtain ⟨k,hk⟩ := card_pos.mp (show 0<C.card by omega)
      have rz : r≠z := (show s k=r from (co k hk).2.1) ▸ tr.fresh _ (Nat.le_of_lt (co k hk).1)
      have := tr.fx
      unfold Flip at e
      have := m.2.2.1 (by unfold Flip;omega);omega
    have := lastTouch tr ne a.ab lead rev touch (k:=2*K.card) (.inr ⟨e,le_rfl⟩)
    omega
  have cap' : min A.card B.card+C.card≤2*H.card+2*J.card := by omega
  have bound : A.card+B.card≤2*G.card-H.card := by omega
  have fail := bad.bad
  unfold M D at reg
  omega

theorem leftRight (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) (rev : Color (input n s) B y x)
    (right : RightX n s x y C) (left : LeftY n s x y F)
    (hi : max H.card (D J.card K.card)<C.card)
    (hj : max H.card (D J.card K.card)<F.card)
    (reg : F.card≤M H.card J.card K.card) : False := by
  obtain ⟨r,ry,co⟩ := right
  obtain ⟨m,mx,cf⟩ := left
  have high : J.card<C.card := by unfold D at hi;omega
  have ds := lastTx tr ne a.ac lead (by omega) co ry
  have cost := spendLast tr ne a.c co ry
  have room := card_le_card (union_subset (leadSub tr ne lead) (spendSub (A:=C) (G:=G)))
  rw [card_union_of_disjoint ds] at room
  have two := bad.two
  have fail := bad.bad
  have strong := bad.strong
  by_cases my : m=y
  · subst m
    have p := finalTouch tr ne a bad lead rev co ry high reg
    have h := lastBack tr ne lead a.b rev p a.f cf (lastY tr ne mx a.af lead (by omega) cf) a.bf.sep
    have cc := (lastRight tr ne a.c ry co high).2.1
    have u := reg.trans (min_le_left ..)
    have := cost.1
    unfold D at h cc;omega
  have l := lastLeft tr ne a.f mx my cf (by unfold D at hj;omega)
  have k := l.1
  have c := cost.1
  by_cases flip : Flip u v z m
  · obtain ⟨j,h⟩ := card_pos.mp (show 0<C.card by omega)
    have rz : r≠z := (show s j=r from (co j h).2.1) ▸ tr.fresh _ (Nat.le_of_lt (co j h).1)
    have := tr.fx
    unfold Flip at flip
    have := cost.2 (by unfold Flip;omega)
    unfold D at strong;omega
  have := l.2.2.1 flip
  unfold D at strong;omega
end BPE.Four

