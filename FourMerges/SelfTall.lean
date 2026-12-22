import FourMerges.SelfPair
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x x z z q Z u v o i j w t)
include tr
theorem selfTall (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F) : D J.card K.card<A.card := by
  have pair {B C F} (g : Contest n s A B C F) (l : Loss G.card H.card J.card K.card A B C F)
      (b : ¬Color (input n s) B x x) (c : ¬Color (input n s) C x x) : D J.card K.card<A.card := by
    obtain ⟨h,k⟩ := selfNonX tr g.b b
    obtain ⟨m,j⟩ := selfNonX tr g.c c
    have low : B.card≤H.card+J.card ∨ C.card≤H.card+J.card := by
      by_contra! p
      have ub : Color (input n s) B q x := by by_contra t;have := k t;omega
      have uc : Color (input n s) C q x := by by_contra t;have := j t;omega
      exact Loss.distinct (bundle tr) qz.symm g.swap.mid l.swap.mid ub uc
        (by omega) (by omega) (.inr (by unfold Flip;omega))
    have := l.bad; have := l.two; have := l.three; have := l.four; have := l.small
    have u := h.trans (min_le_left ..)
    have v := m.trans (min_le_left ..)
    unfold D;omega
  by_cases b : Color (input n s) B x x
  · exact pair a.mid.last bad.mid.last (twoX tr qx qz a.swap.mid bad.swap.mid b)
      (twoX tr qx qz a.swap.last.mid bad.swap.last.mid b)
  by_cases c : Color (input n s) C x x
  · exact pair a.last bad.last b (twoX tr qx qz a.mid.swap.last.mid bad.mid.swap.last.mid c)
  exact pair a bad b c

theorem selfDifferent (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A l r) (cb : Color (input n s) B l r) : False := by
  by_cases fl : Flip x x l r
  · have e : l=x ∧ r=x := fl.elim id id
    rw [e.1,e.2] at ca cb;exact twoX tr qx qz a bad ca cb
  exact Loss.distinct (bundle tr) qz.symm a bad ca cb
    ((min_le_right ..).trans_lt (selfTall tr qx qz a bad))
    ((min_le_right ..).trans_lt (selfTall tr qx qz a.swap bad.swap)) (.inr fl)

theorem regularEnd (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (xb : Color (input n s) A x x) (qb : Color (input n s) B q x) :
    C.card≤H.card+J.card ∧ (Ends n s x C → C.card≤J.card+D J.card K.card) := by
  have k := selfNonX tr a.c (twoX tr qx qz a.mid bad.mid xb)
  refine ⟨k.2 (selfDifferent tr qx qz a.swap.mid bad.swap.mid qb),?_⟩
  rintro ⟨l,c⟩
  have lx : l≠x := by rintro rfl; exact twoX tr qx qz a.mid bad.mid xb c
  have lq : l≠q := by rintro rfl; exact selfDifferent tr qx qz a.swap.mid bad.swap.mid qb c
  obtain ⟨_,t'⟩ := a.c
  have := selfTall tr qx qz a.mid.swap bad.mid.swap
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<C.card by omega)
  have hn : i<n := (c i hi).1
  have lz : l≠z := (show s i=l from (c i hi).2.1) ▸ tr.fresh i (by omega)
  have lf : l≠Z := (show s i=l from (c i hi).2.1) ▸ tr.fresh2 i (by omega)
  let g := bundle tr
  rcases split_pair g.toRun.step c t'.round.space (by unfold Flip;omega) with ⟨_,tw⟩|⟨m,_⟩
  case inr => exact (m rfl).elim
  apply divide tw
  intro L R a b c d
  have := stillBound tr.second.step tr.third.choice.best a b lq tr.fx (.inl lz)
  have := good g.step2 g.last c d (by unfold Flip;omega) ⟨lf,tr.diff⟩
  omega

theorem againstQ (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (xa : Color (input n s) A x x) (qb : Color (input n s) B q x) :
    H.card<A.card ∧ H.card<B.card := by
  obtain ⟨cc,c⟩ := regularEnd tr qx qz a bad xa qb
  obtain ⟨ff,f⟩ := regularEnd tr qx qz a.last bad.last xa qb
  have e : Ends n s x C ∨ Ends n s x F := by
    by_contra! no
    exact selfDifferent tr qx qz a.mid.swap.last.mid bad.mid.swap.last.mid
      (selfOther tr qx qz a.c (selfTall tr qx qz a.mid.swap bad.mid.swap) no.1)
      (selfOther tr qx qz a.f (selfTall tr qx qz a.last.mid.swap bad.last.mid.swap) no.2)
  have bound : C.card+F.card≤H.card+3*J.card+2*K.card := by
    rcases e with e|e
    · have := c e;unfold D at this;omega
    have := f e;unfold D at this;omega
  have := bad.bad;have := bad.one;have := bad.two;have := bad.three;have := bad.four
  omega

theorem spendSafe (qx : q≠x) (qz : q≠z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ca : Color (input n s) A l x) (cb : Color (input n s) B r x)
    (h : k∈A) (m : k+1∈B) : k+1∉G := by
  intro hit
  have e : r=x := (cb _ m).2.1.symm.trans (tr.first.pair _ hit).2.1
  subst r
  have lx : l≠x := by rintro rfl;exact selfDifferent tr qx qz a bad ca cb
  have b : (H.card<B.card ∧ H.card<A.card) ∨
      (l≠q ∧ D J.card K.card<B.card ∧ D J.card K.card<A.card) := by
    by_cases g : l=q
    · subst l; exact .inl (againstQ tr qx qz a.swap bad.swap cb ca)
    exact .inr ⟨g,selfTall tr qx qz a.swap bad.swap,selfTall tr qx qz a bad⟩
  exact disjoint_left.mp (noSpendOverlap tr (Or.symm a.ab) cb ca lx b) m
    (mem_image.mpr ⟨_,mem_filter.mpr ⟨h,hit⟩,rfl⟩)
end BPE.Four

