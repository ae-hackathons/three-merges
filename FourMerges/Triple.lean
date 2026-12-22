import FourMerges.Lead
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

open Reflect in
theorem zigzagMirror (tr : Trace n s G H J K x y z y z Z u v o i j w t)
    (ne : x ≠ y)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  have a : n ∉ A := fun h => Nat.lt_irrefl _ (t1.live n h).1
  have b : n ∉ B := fun h => Nat.lt_irrefl _ (t2.live n h).1
  have c : n ∉ C := fun h => Nat.lt_irrefl _ (t3.live n h).1
  have t1' := tile (notMem_empty _) t1
  have t3' := tile (by simp [a,b]) t3
  have t4' := tile (by simp [a,b,c]) t4
  rw [show back n ∅=∅ by simp [back]] at t1'
  simp only [join] at t3' t4'
  have h := zigzag (trace tr ne) ne.symm
    t1' (tile a t2) t3' t4'
  simpa only [size] using h


structure ThreeCap (b c d : ℕ) (wide narrow : Prop) (k : ℕ) : Prop where
  one : k ≤ b+c
  two : c+2*d<k → wide
  three : b+2*d<k → wide ∧ narrow

theorem splitCost {P Q : Prop} (tw : Twin w A l r i j)
    (h : ∀ U V, Color w U l r → Spaced w U → Color w V i j → Spaced w V →
      ThreeCap b c d P Q (U.card+V.card)) :
    ThreeCap b c d P Q A.card := by
  refine ⟨divide tw (fun _ _ a b c d => (h _ _ a b c d).one),?_,?_⟩
  · intro big
    by_contra no
    apply Nat.not_le_of_gt big
    exact divide tw (fun _ _ a b c d => Nat.le_of_not_lt (fun e => no ((h _ _ a b c d).two e)))
  intro big
  by_contra no
  apply Nat.not_le_of_gt big
  exact divide tw (fun _ _ a b c d => Nat.le_of_not_lt (fun e => no ((h _ _ a b c d).three e)))

variable (tr : Trace n s G H J K x x z z x Z u v o i j w t)
include tr
theorem tripR (rx : r≠x) (rz : r≠z) (rf : r≠Z) (xf : x≠Z)
    (tw : Twin (after n s G z) A r x r z) :
    ThreeCap H.card J.card K.card (r=v) (u=x) A.card := by
  have fx := tr.fx
  have zz := tr.diff
  apply splitCost tw
  intro U V a s' l p
  obtain ⟨h,k⟩ := still tr.second.step a s' rx fx (by omega)
  have ca := tr.third.choice.best _ _ _ h k
  have bv := tr.second.choice.best _ _ _ l p
  rcases split_pair tr.second.step l p (by unfold Flip;omega) with ⟨_,m⟩|⟨e,_⟩
  case inr => exact (e rfl).elim
  have small (rv : r≠v) : U.card+V.card≤J.card+2*K.card := by
    suffices V.card≤J.card+2*K.card-U.card by omega
    apply divide m
    intro L M y sw z' f
    have test {W : Cuts} {j : ℕ} (a : j≠r) (l : Color w W r j) (p : Spaced w W)
        (big : K.card<W.card) : (if u=r then v else u)=j := by
      by_contra bad; split at bad
      all_goals have := stillBound tr.third.step tr.fourth.best l p rv (by omega) (by omega)
      all_goals omega
    have := tr.third.choice.best _ _ _ y sw
    have := tr.third.choice.best _ _ _ z' f
    have e := test rx.symm h k
    have g := test rz.symm y sw
    have t := test rf.symm z' f
    omega
  refine ⟨by omega,fun hi => by by_contra no;have := small no;omega,?_⟩
  intro big
  have := bc tr
  have rv : r=v := by by_contra no;have := small no;omega
  refine ⟨rv,?_⟩
  by_contra no
  have := ordinary tr.third.step tr.fourth.best h k (by unfold Flip;omega)
  omega

theorem tripL (rx : r≠x) (rz : r≠z) (rf : r≠Z) (xf : x≠Z)
    (tw : Twin (after n s G z) A x r z r) :
    ThreeCap H.card J.card K.card (r=u) (v=z) A.card := by
  have fx := tr.fx
  have zz := tr.diff
  apply splitCost tw
  intro U V a s' l p
  obtain ⟨h,k⟩ := still tr.second.step l p fx.symm rz (by omega)
  have ca := tr.third.choice.best _ _ _ h k
  have bv := tr.second.choice.best _ _ _ a s'
  rcases split_pair tr.second.step a s' (by unfold Flip;omega) with ⟨e,_⟩|⟨_,m⟩
  case inl => exact (e rfl).elim
  have small (rv : r≠u) : U.card+V.card≤J.card+2*K.card := by
    suffices U.card≤J.card+2*K.card-V.card by omega
    apply divide m
    intro L M y sw z' f
    have test {W : Cuts} {j : ℕ} (a : j≠r) (l : Color w W j r) (p : Spaced w W)
        (big : K.card<W.card) : (if v=r then u else v)=j := by
      by_contra bad; split at bad
      all_goals have := stillBound tr.third.step tr.fourth.best l p (by omega) rv (by omega)
      all_goals omega
    have := tr.third.choice.best _ _ _ y sw
    have := tr.third.choice.best _ _ _ z' f
    have e := test rz.symm h k
    have g := test rx.symm y sw
    have t := test rf.symm z' f
    omega
  refine ⟨by omega,fun hi => by by_contra no;have := small no;omega,?_⟩
  intro big
  have := bc tr
  have rv : r=u := by by_contra no;have := small no;omega
  refine ⟨rv,?_⟩
  by_contra no
  have := ordinary tr.third.step tr.fourth.best h k (by unfold Flip;omega)
  omega
end BPE.Four
