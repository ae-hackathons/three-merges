import FourMerges.SelfPay
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x x z z q Z u v o i j w t)
include tr

theorem roomX (qx : q≠x) (qz : q≠z) (co : Special s n x x A) :
    A.card+H.card ≤ 2*G.card := roomSelf (bundle tr) co tr.second.choice.pair qx qz

theorem threeX (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A x x) (cb : Color (input n s) B x x)
    (cc : Color (input n s) C x x) : False := by
  have m := combine (combine (specialOf ca (.inl ⟨rfl,rfl⟩)) (specialOf cb (.inl ⟨rfl,rfl⟩)))
      (specialOf cc (.inl ⟨rfl,rfl⟩))
  have k := bad.strong
  by_cases cf : Color (input n s) F x x
  · have h := roomX tr qx qz (combine m (specialOf cf (.inl ⟨rfl,rfl⟩)))
    rw [a.count] at h;omega
  have h := roomX tr qx qz m
  rw [a.firstThree] at h
  have := (selfNonX tr a.f cf).1
  unfold M at this;omega

theorem twoX (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A x x) (cb : Color (input n s) B x x) : False := by
  have cc := threeX tr qx qz a bad ca cb
  have cf := threeX tr qx qz a.last bad.last ca cb
  obtain ⟨cm,cs⟩ := selfNonX tr a.c cc
  obtain ⟨fm,fs⟩ := selfNonX tr a.f cf
  have m := combine (specialOf ca (.inl ⟨rfl,rfl⟩)) (specialOf cb (.inl ⟨rfl,rfl⟩))
  have room := roomX tr qx qz m
  rw [card_union_of_disjoint a.ab.sep] at room
  have hi := bad.strong
  have e : max H.card (D J.card K.card)<C.card ∧ max H.card (D J.card K.card)<F.card := by
    unfold M at cm fm;omega
  have low : C.card≤H.card+J.card ∨ F.card≤H.card+J.card := by
    by_contra! p
    exact Loss.distinct (bundle tr) qz.symm a.mid.swap.last.mid bad.mid.swap.last.mid
      (show Color (input n s) C q x by by_contra h;have := cs h;omega) (show Color (input n s) F q x by by_contra h;have := fs h;omega) (by omega) (by omega)
      (.inr (by unfold Flip;omega))
  have big : H.card<A.card ∧ H.card<B.card := by
    have := bad.one;have := bad.two;have := bad.bad
    unfold M D at cm fm
    omega
  have no {C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F)
      (reg : ¬Color (input n s) C x x) (ch : max H.card (D J.card K.card)<C.card)
      (cap : F.card≤M H.card J.card K.card) : ¬Ends n s x C := by
    rintro ⟨r,co⟩
    have rx : r≠x := by rintro rfl;exact reg co
    have ds := disjoint_union_left.mpr
      ⟨noSpendOverlap tr g.ac ca co rx (.inl ⟨big.1,by omega⟩),
       noSpendOverlap tr g.bc cb co rx (.inl ⟨big.2,by omega⟩)⟩
    have sp : Special s n x x (Spend G C) := specialOf
      (show Color (input n s) (Spend G C) x x from fun _ h => tr.first.pair _ (spendSub h))
      (.inl ⟨rfl,rfl⟩)
    have k := roomX tr qx qz (combine m sp)
    rw [card_union_of_disjoint ds,card_union_of_disjoint g.ab.sep] at k
    have := singleSpend (bundle tr) g.c co rx
    have := l.strong
    unfold M at cap;omega
  have u := selfOther tr qx qz a.c (by omega) (no a bad cc e.1 fm)
  have v := selfOther tr qx qz a.f (by omega) (no a.last bad.last cf e.2 cm)
  exact Loss.distinct (bundle tr) qz.symm a.mid.swap.last.mid bad.mid.swap.last.mid u v
    (by omega) (by omega) (.inr (by unfold Flip;omega))
end BPE.Four

