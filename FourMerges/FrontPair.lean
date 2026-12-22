import FourMerges.FrontFees
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x x z q z Z u v o i j w t)
include tr

theorem threeFront (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A x x) (cb : Color (input n s) B x x)
    (cc : Color (input n s) C x x) : False := by
  have m := combine (combine (specialOf ca (.inl ⟨rfl,rfl⟩)) (specialOf cb (.inl ⟨rfl,rfl⟩)))
      (specialOf cc (.inl ⟨rfl,rfl⟩))
  have k := bad.strong
  by_cases cf : Color (input n s) F x x
  · have h := twice (bundle tr) (combine m (specialOf cf (.inl ⟨rfl,rfl⟩)))
    rw [a.count] at h;omega
  have h := twice (bundle tr) m
  rw [a.firstThree] at h
  have := (frontNonX tr a.f cf).1
  unfold M at this;omega

theorem twoFront (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A x x) (cb : Color (input n s) B x x) : False := by
  have cc := threeFront tr a bad ca cb
  have cf := threeFront tr a.last bad.last ca cb

  have both (c : Color (input n s) C q x) (f : Color (input n s) F q x) : False := by
    have co : Color (input n s) (C ∪ F) q x := fun i hi => (mem_union.mp hi).elim (c i) (f i)
    have h := regularM (bundle tr) co (sepcol co qx) (by unfold Flip;omega)
    rw [card_union_of_disjoint a.cf.sep] at h
    have := bad.mid.swap.last.mid.pair; unfold M at h;omega
  by_cases c : Color (input n s) C q x
  · exact payFront tr qx qz a ca cb c cf (both c) bad
  by_cases f : Color (input n s) F q x
  · exact payFront tr qx qz a.last ca cb f cc c bad.last
  have sf := freeBound tr qx qz a.f cf f
  have sc := freeBound tr qx qz a.c cc c
  have sub := union_subset (frontSub tr ca) (frontSub tr cb)
  have d1 := disjoint_union_left.mpr ⟨feeSep (G:=G) a.af.sep,feeSep a.bf.sep⟩
  have d2 := disjoint_union_left.mpr ⟨feeSep (G:=G) a.ac.sep,feeSep a.bc.sep⟩
  have h := (card_le_card (union_subset (union_subset sub (feeSub (A:=C))) (feeSub (A:=F)))).trans (pool_card G)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d1,feesSep a.cf.sep⟩),
    card_union_of_disjoint d2,card_union_of_disjoint a.ab.sep] at h
  have := freeAdd (A:=F) (G:=G)
  have := freeAdd (A:=C) (G:=G)
  have := bad.strong;omega

theorem frontHigher (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F) : J.card+2*K.card<A.card := by
  have pair {B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F)
      (b : ¬Color (input n s) B x x) (c : ¬Color (input n s) C x x) : J.card+2*K.card<A.card := by
    obtain ⟨h,k⟩ := frontNonX tr g.b b
    obtain ⟨m,j⟩ := frontNonX tr g.c c
    have low : B.card≤H.card+J.card ∨ C.card≤H.card+J.card := by
      by_contra! p
      have ub : Color (input n s) B x q := by by_contra t;have := k t;omega
      have uc : Color (input n s) C x q := by by_contra t;have := j t;omega
      exact Loss.distinct (bundle tr) qz g.swap.mid l.swap.mid ub uc
        (by omega) (by omega) (.inr (by unfold Flip;omega))
    have := l.bad; have := l.two; have := l.three; have := l.four; have := l.small
    have u := h.trans (min_le_left ..)
    have v := m.trans (min_le_left ..)
    omega
  by_cases b : Color (input n s) B x x
  · exact pair a.mid.last bad.mid.last (twoFront tr qx qz a.swap.mid bad.swap.mid b)
      (twoFront tr qx qz a.swap.last.mid bad.swap.last.mid b)
  by_cases c : Color (input n s) C x x
  · exact pair a.last bad.last b (twoFront tr qx qz a.mid.swap.last.mid bad.mid.swap.last.mid c)
  exact pair a bad b c

theorem frontTall (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F) : D J.card K.card<A.card := by
  exact (min_le_right ..).trans_lt (frontHigher tr qx qz a bad)

theorem frontDiff (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A l r) (cb : Color (input n s) B l r) : False := by
  by_cases fl : Flip x x l r
  · have e : l=x ∧ r=x := fl.elim id id
    rw [e.1,e.2] at ca cb;exact twoFront tr qx qz a bad ca cb
  exact Loss.distinct (bundle tr) qz a bad ca cb
    ((min_le_right ..).trans_lt (frontTall tr qx qz a bad))
    ((min_le_right ..).trans_lt (frontTall tr qx qz a.swap bad.swap)) (.inr fl)

end BPE.Four
