import FourMerges.LastPattern
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

def Normal (n : ℕ) (s : ℕ → ℕ) (x y : ℕ) (A : Cuts) :=
  ¬Color (input n s) A x y ∧ ¬Color (input n s) A y x

def RightX (n : ℕ) (s : ℕ → ℕ) (x y : ℕ) (A : Cuts) :=
  ∃ r, r≠y ∧ Color (input n s) A r x

def LeftY (n : ℕ) (s : ℕ → ℕ) (x y : ℕ) (A : Cuts) :=
  ∃ r, r≠x ∧ Color (input n s) A y r

def FirstHigh (n : ℕ) (s : ℕ → ℕ) (x y z Z u v : ℕ) (A : Cuts) :=
  ∃ r, r≠y ∧ r≠z ∧ r≠Z ∧ Color (input n s) A r x ∧
    (r=v ∨ (r=x ∧ u=x ∧ (v=z ∨ v=Z)))

variable (tr : Trace n s G H J K x y z z y Z u v o i j w t)
include tr

theorem finalSplit (a : Rule n s A) (nr : Normal n s x y A) :
    A.card≤M H.card J.card K.card ∧
    (J.card<A.card → RightX n s x y A ∨ LeftY n s x y A) := by
  obtain ⟨_,tile⟩ := a
  obtain ⟨l,r,co⟩ := tile.round.color
  have fl : ¬Flip x y l r := by
    rintro (⟨p,q⟩|⟨p,q⟩)
    · rw [p,q] at co;exact nr.1 co
    rw [p,q] at co;exact nr.2 co
  refine ⟨regularM (bundle tr) co tile.round.space fl,fun big => ?_⟩
  unfold Flip at fl
  by_cases rx : r=x
  · subst r;exact .inl ⟨l,by omega,co⟩
  by_cases ly : l=y
  · subst l;exact .inr ⟨r,rx,co⟩
  obtain ⟨i,h⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : i<n := (co i h).1
  have lz : l≠z := (show s i=l from (co i h).2.1) ▸ tr.fresh _ (by omega)
  have rz : r≠z := (show s (i+1)=r from (co i h).2.2) ▸ tr.fresh _ (by omega)
  obtain ⟨c,p⟩ := still (bundle tr).toRun.step co tile.round.space ly rx (by omega)
  have := stillBound tr.second.step tr.third.choice.best c p ly rz (.inl lz);omega

theorem lastRight (_ne : x≠y) (a : Rule n s A) (ry : r≠y)
    (co : Color (input n s) A r x) (big : J.card<A.card) :
    A.card≤H.card+J.card ∧ A.card≤J.card+D J.card K.card ∧
    (¬Flip u v r x → A.card≤H.card+2*K.card) ∧
    (J.card+2*K.card<A.card → FirstHigh n s x y z Z u v A) := by
  obtain ⟨i,h⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : i<n := (co i h).1
  have rz : r≠z := (show s i=r from (co i h).2.1) ▸ tr.fresh _ (by omega)
  have rf : r≠Z := (show s i=r from (co i h).2.1) ▸ tr.fresh2 _ (by omega)
  have xf : x≠Z := (show s (i+1)=x from (co i h).2.2) ▸ tr.fresh2 _ (by omega)
  have fx := tr.fx
  have fy := tr.fy
  have zz := tr.diff
  let g := bundle tr
  obtain ⟨_,t'⟩ := a
  rcases split_pair g.toRun.step co t'.round.space (by unfold Flip;omega) with ⟨_,tw⟩|⟨m,_⟩
  case inr => exact (m rfl).elim
  refine ⟨?_,?_,fun miss => ?_,fun hi => ⟨r,ry,rz,rf,co,?_⟩⟩
  · apply divide tw
    intro L R c p l s
    have := stillBound tr.second.step tr.third.choice.best c p ry fx (.inl rz)
    have := tr.second.choice.best _ _ _ l s;omega
  · apply divide tw
    intro L R c p l s
    have := stillBound tr.second.step tr.third.choice.best c p ry fx (.inl rz)
    have := good g.step2 g.last l s (by unfold Flip;omega) ⟨rf,zz⟩;omega
  · apply divide tw
    intro L R c p l s
    obtain ⟨j,k⟩ := still tr.second.step c p ry fx (.inl rz)
    have := ordinary tr.third.step tr.fourth.best j k miss
    have := tr.second.choice.best _ _ _ l s;omega
  by_contra! no
  apply Nat.not_le_of_gt hi
  apply divide tw
  intro L R c p l s
  obtain ⟨j,k⟩ := still tr.second.step c p ry fx (.inl rz)
  rcases split_pair g.step2 l s (by unfold Flip;omega) with ⟨_,m⟩|⟨e,_⟩
  case inr => exact (e rfl).elim
  have ca := tr.third.choice.best _ _ _ j k
  suffices R.card≤J.card+2*K.card-L.card by omega
  apply divide m
  intro U V d du e dv
  have test {W : Cuts} {b : ℕ} (a : Color w W r b) (sp : Spaced w W)
      (big : K.card<W.card) : b=u ∨ (r=u ∧ b=v) := by
    by_contra bad
    have := stillBound tr.third.step tr.fourth.best a sp no.1 (by omega) (by omega)
    omega
  have := tr.third.choice.best _ _ _ d du
  have := tr.third.choice.best _ _ _ e dv
  have e1 := test j k
  have e2 := test d du
  have e3 := test e dv
  suffices L.card+U.card+V.card≤J.card+2*K.card by omega
  omega

theorem lastLeft (_ne : x≠y) (a : Rule n s A) (rx : r≠x) (ry : r≠y)
    (co : Color (input n s) A y r) (big : J.card<A.card) :
    A.card≤H.card+J.card ∧ A.card≤J.card+D J.card K.card ∧
    (¬Flip u v z r → A.card≤H.card+2*K.card) ∧ (J.card+2*K.card<A.card → r=u) := by
  obtain ⟨i,h⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : i<n := (co i h).1
  have rz : r≠z := (show s (i+1)=r from (co i h).2.2) ▸ tr.fresh _ (by omega)
  have yf : y≠Z := (show s i=y from (co i h).2.1) ▸ tr.fresh2 _ (by omega)
  have rf : r≠Z := (show s (i+1)=r from (co i h).2.2) ▸ tr.fresh2 _ (by omega)
  have fy := tr.fy
  have zz := tr.diff
  let g := bundle tr
  obtain ⟨_,t'⟩ := a
  rcases split_pair g.toRun.step co t'.round.space (by unfold Flip;omega) with ⟨m,_⟩|⟨_,tw⟩
  · exact (m rfl).elim
  refine ⟨?_,?_,fun miss => ?_,fun hi => ?_⟩
  · apply divide tw
    intro L R c p l s
    have := stillBound tr.second.step tr.third.choice.best l s fy.symm rz (.inr ry)
    have := tr.second.choice.best _ _ _ c p;omega
  · apply divide tw
    intro L R c p l s
    have := stillBound tr.second.step tr.third.choice.best l s fy.symm rz (.inr ry)
    have := good g.step2 g.last c p (by unfold Flip;omega) ⟨yf,rf⟩;omega
  · apply divide tw
    intro L R c p l s
    obtain ⟨j,k⟩ := still tr.second.step l s fy.symm rz (.inr ry)
    have := ordinary tr.third.step tr.fourth.best j k miss
    have := tr.second.choice.best _ _ _ c p;omega
  by_contra rv
  apply Nat.not_le_of_gt hi
  apply divide tw
  intro L R c p l s
  obtain ⟨j,k⟩ := still tr.second.step l s fy.symm rz (.inr ry)
  rcases split_pair g.step2 c p (by unfold Flip;omega) with ⟨e,_⟩|⟨_,m⟩
  · exact (e rfl).elim
  have ca := tr.third.choice.best _ _ _ j k
  suffices L.card≤J.card+2*K.card-R.card by omega
  apply divide m
  intro U V d du e dv
  have test {W : Cuts} {b : ℕ} (a : Color w W b r) (sp : Spaced w W)
      (big : K.card<W.card) : b=v ∨ (b=u ∧ r=v) := by
    by_contra bad
    have := stillBound tr.third.step tr.fourth.best a sp (by omega) rv (by omega)
    omega
  have := tr.third.choice.best _ _ _ d du
  have := tr.third.choice.best _ _ _ e dv
  have e1 := test j k
  have e2 := test d du
  have e3 := test e dv
  suffices R.card+U.card+V.card≤J.card+2*K.card by omega
  omega
end BPE.Four

