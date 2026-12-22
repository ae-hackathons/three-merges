import FourMerges.Front
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

def Fee (G A : Cuts) := A ∩ AfterSet G
def Free (G A : Cuts) := A \ AfterSet G
theorem freeAdd : (Free G A).card+(Fee G A).card=A.card := card_sdiff_add_card_inter ..
theorem feeSub : Fee G A ⊆ Pool G := inter_subset_right.trans subset_union_right
theorem feeApart (sp : Spaced (input n s) G) : Disjoint (Spend G A) (Fee G B) := by
  apply disjoint_left.mpr
  intro k hk hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hj).2
  obtain ⟨p,m,l,_⟩ := sp _ hi _ (spendSub hk) (by omega)
  omega
theorem feeSep (ds : Disjoint A B) : Disjoint A (Fee G B) := ds.mono_right inter_subset_left
theorem feesSep (ds : Disjoint A B) : Disjoint (Fee G A) (Fee G B) :=
  (feeSep ds).mono_left inter_subset_left

variable (tr : Trace n s G H J K x x z q z Z u v o i j w t)
include tr

theorem freeStart (rx : r≠x) (a : Rule n s A) (co : Color (input n s) A x r) :
    Color (after n s G z) (Free G A) x r ∧ Spaced (after n s G z) (Free G A) := by
  obtain ⟨_,t'⟩ := a
  have next (k) (hk : k∈A) : k+1∉G := fun m => rx ((co k hk).2.2.symm.trans (tr.first.pair _ m).2.1)
  constructor
  · intro i hi
    obtain ⟨k,m⟩ := mem_sdiff.mp hi
    have no : ¬(0<i ∧ i-1∈G) := fun a => m (mem_image.mpr ⟨_,a.2,Nat.sub_add_cancel a.1⟩)
    exact ⟨⟨(co _ k).1,fun a => rx ((co _ k).2.2.symm.trans (tr.first.pair _ a).2.2)⟩,
      (ite_eq_right no).trans (co _ k).2.1,(ite_eq_right (next i k)).trans (co _ k).2.2⟩
  intro i hi j hj lt
  have a := (mem_sdiff.mp hi).1
  have b := (mem_sdiff.mp hj).1
  have := t'.round.thin _ a _ b lt
  have hn : j<n := (co j b).1
  exact ⟨i+1,by omega,by omega,by omega,next i a⟩

theorem freeBound (qx : q≠x) (qz : q≠z) (a : Rule n s A)
    (no : ¬Color (input n s) A x x) (nq : ¬Color (input n s) A q x) :
    (Free G A).card≤D J.card K.card := by
  by_cases low : A.card≤D J.card K.card
  · exact (card_le_card (show Free G A ⊆ A from sdiff_subset)).trans low
  obtain ⟨r,co⟩ : ∃ l, Color (input n s) A x l := by
    by_contra f; exact nq (frontOther tr qx qz a (by omega) f)
  have rx : r≠x := by rintro rfl;exact no co
  obtain ⟨c,sp⟩ := freeStart tr rx a co
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : k<n := (co k hk).1
  have xf : x≠Z := (show s k=x from (co k hk).2.1) ▸ tr.fresh2 k (by omega)
  have rf : r≠Z := (show s (k+1)=r from (co k hk).2.2) ▸ tr.fresh2 _ (by omega)
  have := tr.fx
  exact good tr.second.step (bundle tr).last c sp (by unfold Flip;omega) ⟨xf,rf⟩

theorem payFront (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (ca : Color (input n s) A x x) (cb : Color (input n s) B x x)
    (cc : Color (input n s) C q x) (no : ¬Color (input n s) F x x) (nq : ¬Color (input n s) F q x)
    (bad : Loss G.card H.card J.card K.card A B C F) : False := by
  have sf := freeBound tr qx qz a.f no nq
  have k := pool_card G
  have sub := union_subset (frontSub tr ca) (frontSub tr cb)
  have ds := disjoint_union_left.mpr ⟨feeSep (G:=G) a.af.sep,feeSep a.bf.sep⟩
  have paid := union_subset sub (feeSub (G:=G) (A:=F))
  have room := card_le_card paid
  rw [card_union_of_disjoint ds,card_union_of_disjoint a.ab.sep] at room
  have := freeAdd (A:=F) (G:=G)
  have hi := bad.strong
  have hc : H.card<C.card := by omega
  have cm : C.card≤H.card+J.card := by
    have diff {l r} (ne : q≠l ∨ x≠r) (p : Color (input n s) C l r) : False := by
      obtain ⟨k,hk⟩ := card_pos.mp (show 0<C.card by omega)
      have := (cc k hk).2;have := (p k hk).2; omega
    exact (frontNonX tr a.c (diff (.inl qx))).2 (diff (.inl qx))
  have fm := (frontNonX tr a.f no).1.trans (min_le_left ..)
  have big : H.card<A.card ∧ H.card<B.card := by
    have := bad.bad; have := bad.one;have := bad.two
    unfold D at sf;omega
  have sep := disjoint_union_left.mpr
    ⟨frontOverlap tr a.ac ca cc qx (.inl ⟨big.1,hc⟩),frontOverlap tr a.bc cb cc qx (.inl ⟨big.2,hc⟩)⟩
  have more := card_le_card (union_subset paid
    (show Spend G C ⊆ Pool G from spendSub.trans subset_union_left))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep,(feeApart tr.first.space).symm⟩),
    card_union_of_disjoint ds,card_union_of_disjoint a.ab.sep] at more
  have := preSpend (bundle tr) qx a.c cc qx
  unfold D at hi sf;omega
end BPE.Four

