import FourMerges.ExternalPay
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr

theorem backPay (ne : x≠y) (ext : Away x y z q)
    (lead : Lead n s x y H.card A) (h : Rule n s B) (co : Color (input n s) B y x)
    (away : Disjoint (AfterSet A) B) (c : Rule n s C) (cv : Color (input n s) C y q)
    (apart' : Disjoint (AfterSet A) C) (bc' : Disjoint B C) :
    A.card+B.card+C.card≤G.card+min H.card (D J.card K.card)+D J.card K.card ∧ A.card+B.card≤G.card+3*J.card := by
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
  have small : U.card≤min H.card (D J.card K.card) := by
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
    have m := (mem_sdiff.mp (mem_filter.mp hk).1).1
    have yf : y≠Z := (show s k=y from (co k m).2.1) ▸ tr.fresh2 k (Nat.le_of_lt (co k m).1)
    have := tr.fy
    have := ext.2.1
    exact le_min (g.tail.cap _ _ _ cu su) (good g.step2 g.last cu su
      (by unfold Flip;omega) ⟨yf,tr.diff⟩)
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
  obtain ⟨a,b⟩ := still tr.second.step va vs ext.2.1.symm tr.fx (.inl tr.fy)
  obtain ⟨y',z'⟩ := baseY tr ne ext c cv
  have cap := pairSum g.last (by exact ⟨.inl rfl,.inr ext.1.symm⟩) a b y' z'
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
  have := tr.third.choice.best _ _ _ a b
  unfold D at cap small ⊢
  constructor <;> omega

theorem backSolo (ne : x≠y) (ext : Away x y z q)
    (lead : Lead n s x y H.card A) (h : Rule n s B) (co : Color (input n s) B y x)
    (away : Disjoint (AfterSet A) B) :
    A.card+B.card≤G.card+3*J.card := by
  have empty : Rule n s ∅ := by
    exact ⟨∅,by simp,0,0,s,s,by simp⟩
  exact (backPay tr ne ext lead h co away empty (by simp [Color]) (by simp) (by simp)).2
end BPE.Four
