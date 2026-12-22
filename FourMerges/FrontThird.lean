import FourMerges.FrontPair
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x x z q z Z u v o i j w t)
include tr

theorem frontR (qx : q≠x) (_qz : q≠z) (a : Rule n s A) (co : Color (input n s) A x r)
    (rx : r≠x) (rq : r≠q) (high : J.card+2*K.card<A.card) :
    r=u ∧ r≠z ∧ r≠Z ∧ A.card≤J.card+D J.card K.card ∧ A.card≤H.card+J.card ∧
    (Free G A).card≤J.card ∧ (v≠x → (Free G A).card≤2*K.card) := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : k<n := (co k hk).1
  have xf : x≠Z := (show s k=x from (co k hk).2.1) ▸ tr.fresh2 _ (by omega)
  have rz : r≠z := (show s (k+1)=r from (co k hk).2.2) ▸ tr.fresh _ (by omega)
  have rf : r≠Z := (show s (k+1)=r from (co k hk).2.2) ▸ tr.fresh2 _ (by omega)
  have fx := tr.fx
  have zz := tr.diff
  let g := bundle tr
  obtain ⟨a',b'⟩ := freeStart tr rx a co
  obtain ⟨c',s'⟩ := still tr.second.step a' b' fx rq (.inl qx.symm)
  obtain ⟨_,t'⟩ := a
  rcases split_pair g.toRun.step co t'.round.space (by unfold Flip;omega) with ⟨m,_⟩|⟨_,tw⟩
  · exact (m rfl).elim
  have big : r=u := by
    by_contra rv
    apply Nat.not_le_of_gt high
    apply divide tw
    intro U V a b l p
    obtain ⟨h,k⟩ := still tr.second.step a b fx rq (.inl qx.symm)
    rcases split_pair tr.second.step l p (by unfold Flip;omega) with ⟨e,_⟩|⟨_,m⟩
    · exact (e rfl).elim
    suffices V.card≤J.card+2*K.card-U.card ∧ U.card≤J.card by omega
    refine ⟨?_,tr.third.choice.best _ _ _ h k⟩
    apply divide m
    intro L M y sw z' f
    have test {W : Cuts} {j : ℕ} (a : j≠r) (l : Color w W j r) (p : Spaced w W)
        (big : K.card<W.card) : (if v=r then u else v)=j := by
      by_contra bad; split at bad
      all_goals have := stillBound tr.third.step tr.fourth.best l p (by omega) rv (by omega)
      all_goals omega
    have := tr.third.choice.best _ _ _ h k
    have := tr.third.choice.best _ _ _ y sw
    have := tr.third.choice.best _ _ _ z' f
    have e := test rx.symm h k
    have g := test rz.symm y sw
    have t := test rf.symm z' f
    suffices U.card+L.card+M.card ≤ J.card+2*K.card by omega
    omega
  refine ⟨big,rz,rf,?_,?_,tr.third.choice.best _ _ _ c' s',fun vx =>
    ordinary tr.third.step tr.fourth.best c' s' (by unfold Flip;omega)⟩
  all_goals
    apply divide tw
    intro U V a b l p
    have := stillBound tr.second.step tr.third.choice.best a b fx rq (.inl qx.symm)
    have := tr.second.choice.best _ _ _ l p
    have := good tr.second.step g.last l p (by unfold Flip;omega) ⟨zz,rf⟩
    omega

theorem rightQ (qx : q≠x) (_qz : q≠z) (uq : u≠q) (ux : u≠x) (uz : u≠Z)
    (a : Rule n s A) (co : Color (input n s) A x q) :
    A.card≤2*H.card ∧ (Free G A).card ≤ D J.card K.card ∧
    (v≠x → (Free G A).card≤2*K.card) := by
  by_cases e : A=∅
  · simp [Free,e]
  have cap := (frontNonX tr a (by
    intro h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
    exact qx ((co _ hi).2.2.symm.trans (h _ hi).2.2))).1
  obtain ⟨c,s'⟩ := freeStart tr qx a co
  refine ⟨cap.trans (min_le_left ..),?_,?_⟩
  · by_cases e : A=∅
    · simp [Free,e]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
    have hn : i<n := (co i hi).1
    have xf : x≠Z := (show s i=x from (co i hi).2.1) ▸ tr.fresh2 _ (by omega)
    have qf : q≠Z := (show s (i+1)=q from (co i hi).2.2) ▸ tr.fresh2 _ (by omega)
    have := tr.fx
    exact good tr.second.step (bundle tr).last c s' (by unfold Flip;omega) ⟨xf,qf⟩
  intro vx
  have := tr.fx
  rcases split_pair tr.second.step c s' (by unfold Flip;omega) with ⟨_,tw⟩|⟨m,_⟩
  case inr => exact (m rfl).elim
  apply divide tw
  intro L R l sl r sr
  have := stillBound tr.third.step tr.fourth.best l sl vx.symm uq.symm (.inl ux.symm)
  have := stillBound tr.third.step tr.fourth.best r sr vx.symm uz.symm (.inl ux.symm)
  omega

theorem leftQ (qx : q≠x) (qz : q≠z) (uq : u≠q) (ux : u≠x)
    (a : Rule n s A) (co : Color (input n s) A q x) :
    A.card≤(Spend G A).card+J.card ∧ A.card≤(Spend G A).card+2*K.card ∧
    (v=x → A.card≤(Spend G A).card+K.card) := by
  obtain ⟨_,t'⟩ := a
  let V := A.filter (fun i => i+1∉G)
  have cv : Color (after n s G z) V q x := by
    intro i hi
    obtain ⟨m,no⟩ := mem_filter.mp hi
    have prev : ¬(0<i ∧ i-1∈G) := by
      rintro ⟨p,k⟩
      have e : s (i-1+1)=x := (tr.first.pair _ k).2.2
      rw [Nat.sub_add_cancel p] at e
      exact qx ((co i m).2.1.symm.trans e)
    exact ⟨⟨(co _ m).1,fun h => qx ((co _ m).2.1.symm.trans (tr.first.pair _ h).2.1)⟩,
      (ite_eq_right prev).trans (co _ m).2.1,(ite_eq_right no).trans (co _ m).2.2⟩
  have sv : Spaced (after n s G z) V := by
    intro i hi j hj lt
    have := t'.round.thin _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 lt
    have := (cv j hj).1.1
    exact ⟨i+1,by omega,by omega,by omega,(mem_filter.mp hi).2⟩
  obtain ⟨h,k⟩ := still tr.second.step cv sv qz qx.symm (.inr tr.fx)
  have := tr.third.choice.best _ _ _ h k
  have := ordinary tr.third.step tr.fourth.best h k (by unfold Flip;omega)
  have e : (Spend G A).card+V.card=A.card := by
    unfold Spend
    rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) from fun _ _ => Nat.succ.inj)]
    exact card_filter_add_card_filter_not _
  refine ⟨by omega,by omega,fun g => ?_⟩
  have := stillBound tr.third.step tr.fourth.best h k (by omega) ux.symm (.inl uq.symm)
  omega
end BPE.Four

