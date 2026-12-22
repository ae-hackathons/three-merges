import FourMerges.Unused
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}


theorem ordinary (st : Step w t J u v o) (cap : Cap t d)
    (a : Color w A x y) (sp : Spaced w A) (fl : ¬Flip u v x y) : A.card ≤ 2*d := by
  rcases split_pair st a sp fl with ⟨_,tw⟩|⟨_,tw⟩ <;>
    apply divide tw <;> intro L R h e k f <;> have := cap _ _ _ h e <;> have := cap _ _ _ k f <;> omega

theorem pairSum (last : Tail w c d) (f : Fork i j x y) (h : Color w A i j) (sp : Spaced w A)
    (k : Color w B x y) (ss : Spaced w B) : A.card+B.card ≤ D c d := by
  have no : Disjoint A B := by
    apply disjoint_left.mpr
    intro l a b
    obtain ⟨_,p,q⟩ := h l a
    obtain ⟨_,r,s⟩ := k l b
    unfold Fork at f;omega
  rw [←card_union_of_disjoint no]
  apply twin_bound last f
  constructor
  · intro l hl
    rcases mem_union.mp hl with a|a
    · exact ⟨(h l a).1,.inl (h l a).2⟩
    · exact ⟨(k l a).1,.inr (k l a).2⟩
  intro p hp q hq lt m n
  unfold Fork at f
  rcases mem_union.mp hp with a|a <;> rcases mem_union.mp hq with b|b
  · exact sp _ a _ b lt
  · obtain ⟨_,p,q⟩ := h _ a; obtain ⟨_,r,s⟩ := k _ b; omega
  · obtain ⟨_,p,q⟩ := k _ a; obtain ⟨_,r,s⟩ := h _ b; omega
  · exact ss _ a _ b lt

def stock (a b c d : ℕ) := min (b+c) (a-2*b+D c d)
variable (tr : Trace n s G H J K x y z z z Z u v o i j w t)
include tr

theorem stockR (qz : q≠z) (qf : q≠Z) (rz : r≠z) (rf : r≠Z)
    (tw : Twin (after n s G z) A q r q z) :
    A.card ≤ stock G.card H.card J.card K.card ∧
    (¬ (q=v ∧ r=u) → A.card ≤ H.card+2*K.card) := by
  let g := bundle tr
  have m := tr.second.step
  have st := tr.third.step
  have cap := tr.fourth.best
  have ca := tr.third.choice.best
  have last : Tail w J.card K.card := ⟨ca,_,_,_,_,_,st,cap⟩
  have zz := tr.diff
  have two := inventory g.toRun tr.second zz (A:=∅) (.inl (by simp))
  rw [card_empty] at two
  have main {U V : Cuts} (a : Color (after n s G z) U q r) (k : Spaced (after n s G z) U)
      (b : Color (after n s G z) V q z) (s' : Spaced (after n s G z) V) :
      U.card+V.card ≤ stock G.card H.card J.card K.card ∧
      (¬ (q=v ∧ r=u) → U.card+V.card ≤ H.card+2*K.card) := by
    obtain ⟨h,sp⟩ := still m a k (by omega) (by omega) (by omega)
    have cu := ca _ _ _ h sp
    have bv := tr.second.choice.best _ _ _ b s'
    rcases split_pair m b s' (by unfold Flip; omega) with ⟨_,split⟩|⟨no,_⟩
    · constructor
      · unfold stock
        refine le_min (by omega) ?_
        suffices V.card ≤ G.card-2*H.card+D J.card K.card-U.card ∧ U.card ≤ G.card-2*H.card+D J.card K.card by omega
        constructor
        · apply divide split
          intro E F e se f sf
          have unused := inventory g.toRun tr.second zz (A:=E) (.inr (fun i hi => ⟨(e i hi).1,(e i hi).2.2⟩))
          have joint := pairSum last (A:=U) (B:=F) (by unfold Fork; omega) h sp f sf
          omega
        · unfold D; omega
      · intro bad
        by_cases fl : Flip u v q r
        · unfold Flip at fl
          have extra : V.card ≤ 2*K.card := by
            apply divide split
            intro E F e se f sf
            have := stillBound st cap e se (by omega) (by omega) (by omega)
            have := stillBound st cap f sf (by omega) (by omega) (by omega)
            omega
          have := bc tr
          omega
        have := ordinary st cap h sp fl
        omega
    · exact (no rfl).elim
  exact ⟨divide tw (fun _ _ a k l m => (main a k l m).1),
    fun bad => divide tw (fun _ _ a k l m => (main a k l m).2 bad)⟩

theorem stockL (qz : q≠z) (qf : q≠Z) (rz : r≠z) (rf : r≠Z)
    (tw : Twin (after n s G z) A r q z q) :
    A.card ≤ stock G.card H.card J.card K.card ∧
    (¬ (r=v ∧ q=u) → A.card ≤ H.card+2*K.card) := by
  let g := bundle tr
  have m := tr.second.step
  have st := tr.third.step
  have cap := tr.fourth.best
  have ca := tr.third.choice.best
  have last : Tail w J.card K.card := ⟨ca,_,_,_,_,_,st,cap⟩
  have zz := tr.diff
  have two := inventory g.toRun tr.second zz (A:=∅) (.inl (by simp))
  rw [card_empty] at two
  have main {U V : Cuts} (a : Color (after n s G z) U r q) (k : Spaced (after n s G z) U)
      (b : Color (after n s G z) V z q) (s' : Spaced (after n s G z) V) :
      U.card+V.card ≤ stock G.card H.card J.card K.card ∧
      (¬ (r=v ∧ q=u) → U.card+V.card ≤ H.card+2*K.card) := by
    obtain ⟨h,sp⟩ := still m a k (by omega) (by omega) (by omega)
    have cu := ca _ _ _ h sp
    have bv := tr.second.choice.best _ _ _ b s'
    rcases split_pair m b s' (by unfold Flip; omega) with ⟨no,_⟩|⟨_,split⟩
    · exact (no rfl).elim
    · constructor
      · unfold stock
        refine le_min (by omega) ?_
        suffices V.card ≤ G.card-2*H.card+D J.card K.card-U.card ∧ U.card ≤ G.card-2*H.card+D J.card K.card by omega
        constructor
        · apply divide split
          intro E F e se f sf
          have unused := inventory g.toRun tr.second zz (A:=E) (.inl (fun i hi => ⟨(e i hi).1,(e i hi).2.1⟩))
          have joint := pairSum last (A:=U) (B:=F) (by unfold Fork; omega) h sp f sf
          omega
        · unfold D; omega
      · intro bad
        by_cases fl : Flip u v r q
        · unfold Flip at fl
          have extra : V.card ≤ 2*K.card := by
            apply divide split
            intro E F e se f sf
            have := stillBound st cap e se (by omega) (by omega) (by omega)
            have := stillBound st cap f sf (by omega) (by omega) (by omega)
            omega
          have := bc tr
          omega
        have := ordinary st cap h sp fl
        omega
  exact ⟨divide tw (fun _ _ a k l m => (main a k l m).1),
    fun bad => divide tw (fun _ _ a k l m => (main a k l m).2 bad)⟩

end BPE.Four
