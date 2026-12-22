import FourMerges.RowCost
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p : ℕ}

def Unequal (t : Row) (x y i : ℕ) := Slot t x y i ∧ x≠y
def Newer (z Z o x : ℕ) := x=z ∨ x=Z ∨ x=o

theorem Size.smaller {f g : ℕ → Prop} (a : Size f b) (h : ∀ i, g i → f i) (e : b≤c) :
    Size g c := fun S w => (a S (fun i hi => h i (w i hi))).trans e

theorem offCost (h : Rewrite w t B u v o) (cap : Cap t d) (x y : ℕ) :
    Size (Unequal t x y) d := by
  by_cases e : x=y
  · intro A a
    have eq : A=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => (a i hi).2 e)
    simp [eq]
  exact (slotCost h cap x y).smaller (fun _ m => m.1) (by simp [e])

def BothNew (t : Row) (z Z o i : ℕ) :=
  t.live i ∧ Newer z Z o (t.L i) ∧ Newer z Z o (t.R i)

theorem bothCost (h : Rewrite w t B u v o) (cap : Cap t d) (z Z : ℕ) :
    Size (BothNew t z Z o) (12*d) := by
  have a (x) : Size (Slot t x x) (2*d) := fun _ w => doubleCap cap (x:=x) (y:=x) w
  have b := offCost h cap
  have groups := ((a z).plus ((a Z).plus (a o))).plus
    (((b z Z).plus (b Z z)).plus (((b Z o).plus (b o Z)).plus ((b z o).plus (b o z))))
  refine groups.smaller ?_ (by omega)
  rintro i ⟨li,l,r⟩
  simp only [Unequal,Slot,li,true_and]
  unfold Newer at l r
  by_cases e : t.L i=t.R i
  · left; omega
  right
  rcases l with l|l|l <;> rcases r with r|r|r <;> omega

def Extra (t : Row) (x y z p Z i : ℕ) :=
  if p=z then Unequal t z x i ∨ Unequal t Z x i
  else Unequal t y z i ∨ Unequal t y Z i

theorem extraCost (h : Rewrite w t B u v o) (cap : Cap t d) (x y z p Z : ℕ) :
    Size (Extra t x y z p Z) (2*d) := by
  have e := offCost h cap
  by_cases eq : p=z
  · exact ((e z x).plus (e Z x)).smaller (fun k h => by simpa [Extra,eq] using h) (by omega)
  exact ((e y z).plus (e y Z)).smaller (fun k h => by simpa [Extra,eq] using h) (by omega)

def Plain (t : Row) (z Z o i : ℕ) :=
  t.live i ∧ ¬Newer z Z o (t.L i) ∧ ¬Newer z Z o (t.R i)

variable (tr : Trace n s G H J K x y z p q Z u v o i j w t)
include tr

theorem plainCost (a : Tile n s P A) :
    Size (fun k => k∈A ∧ Plain t z Z o k) K.card := by
  obtain ⟨l,r,co⟩ := a.round.color
  intro V f
  have mid (k) (hk : k∈V) : w.live k ∧ (after n s G z).live k ∧
      t.L k=w.L k ∧ t.R k=w.R k ∧ w.L k=l ∧ w.R k=r ∧ k+1∉G := by
    obtain ⟨m,li,e,h⟩ := f k hk
    have wt := ((tr.third.live _).mp li).1
    have at' := ((tr.second.live _).mp wt).1
    have a := tr.third.step.left _ li
    have b := tr.third.step.right _ li
    have d := tr.second.step.left _ wt
    have g := tr.second.step.right _ wt
    have l' : s k=l := (co k m).2.1
    have r' : s (k+1)=r := (co k m).2.2
    unfold Newer at e h
    simp only [after] at d g
    refine ⟨wt,at',by omega,by omega,?_,?_,?_⟩
    · split at d <;> omega
    · split at g <;> omega
    · intro yes;rw [ite_eq_left yes] at g;omega
  apply tr.fourth.best _ l r
  · intro k hk
    obtain ⟨_,_,e,h,p,q,_⟩ := mid k hk
    exact ⟨(f _ hk).2.1,e.trans p,h.trans q⟩
  intro k hk m hm lt
  obtain ⟨wi,_,_,ri,_,_,no⟩ := mid k hk
  have wj := (mid m hm).1
  have old : Between (after n s G z) k m := by
    have := a.round.thin k (f _ hk).1 m (f _ hm).1 lt
    have := (mid m hm).2.1.1
    exact ⟨k+1,by omega,by omega,by omega,no⟩
  have nw : Between w k m := by
    by_contra bad
    exact (f _ hk).2.2.2 (.inr (.inl (ri.trans (neighbors_change tr.second wi wj lt old bad).1)))
  by_contra bad
  exact (f _ hk).2.2.2 (.inr (.inr (neighbors_change tr.third (f _ hk).2.1 (f _ hm).2.1 lt nw bad).1))
end BPE.Four
