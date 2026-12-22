import FourMerges.LastKinds
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

def Unspent (G H A : Cuts) := Free H (Free G A)

variable (tr : Trace n s G H J K x y z z y Z u v o i j w t)
include tr

theorem afterY (ne : x≠y) (rx : r≠x) (a : Rule n s A) (co : Color (input n s) A y r) :
    Color (after n s G z) (Free G A) y r ∧ Spaced (after n s G z) (Free G A) := by
  obtain ⟨_,t'⟩ := a
  have next (k) (hk : k∈A) : k+1∉G := fun m => rx ((co k hk).2.2.symm.trans (tr.first.pair _ m).2.1)
  constructor
  · intro i hi
    obtain ⟨k,m⟩ := mem_sdiff.mp hi
    have no : ¬(0<i ∧ i-1∈G) := fun a => m (mem_image.mpr ⟨_,a.2,Nat.sub_add_cancel a.1⟩)
    exact ⟨⟨(co _ k).1,fun a => ne ((tr.first.pair _ a).2.1.symm.trans (co _ k).2.1)⟩,
      (ite_eq_right no).trans (co _ k).2.1,(ite_eq_right (next i k)).trans (co _ k).2.2⟩
  intro i hi j hj lt
  have a := (mem_sdiff.mp hi).1
  have b := (mem_sdiff.mp hj).1
  have := t'.round.thin _ a _ b lt
  have hn : j<n := (co j b).1
  exact ⟨i+1,by omega,by omega,by omega,next i a⟩

theorem afterYBound (ne : x≠y) (rx : r≠x) (a : Rule n s A) (co : Color (input n s) A y r) :
    (Free G A).card≤D J.card K.card := by
  by_cases h : A=∅
  · simp [h,Free]
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr h
  have hn : k<n := (co k hk).1
  have yf : y≠Z := (show s k=y from (co k hk).2.1) ▸ tr.fresh2 _ (by omega)
  have rf : r≠Z := (show s (k+1)=r from (co k hk).2.2) ▸ tr.fresh2 _ (by omega)
  have rz : r≠z := (show s (k+1)=r from (co k hk).2.2) ▸ tr.fresh _ (by omega)
  obtain ⟨c,s'⟩ := afterY tr ne rx a co
  have := tr.fy
  exact good tr.second.step (bundle tr).last c s' (by unfold Flip;omega) ⟨yf,rf⟩

theorem untouchedY (ne : x≠y) (rx : r≠x) (rz : r≠z) (a : Rule n s A)
    (co : Color (input n s) A y r) :
    Color w (Unspent G H A) y r ∧ Spaced w (Unspent G H A) := by
  obtain ⟨c,s'⟩ := afterY tr ne rx a co
  have fy := tr.fy
  have live (i) (hi : i∈Unspent G H A) : w.live i := by
    have l := c i (mem_sdiff.mp hi).1
    exact (tr.second.live _).mpr ⟨l.1,fun h => fy (l.2.1.symm.trans (tr.second.choice.pair _ h).2.1)⟩
  constructor
  · intro i hi
    have li := live i hi
    obtain ⟨m,d⟩ := mem_sdiff.mp hi
    obtain ⟨old,l,f⟩ := c i m
    refine ⟨li,?_,((tr.second.step.right _ li).resolve_right (fun h => rz (f.symm.trans h.1))).trans f⟩
    rcases tr.second.before _ li with ⟨⟨j,p,_,_,lt,no⟩,_⟩|e
    · have g : i-1∉G := fun h => (mem_sdiff.mp m).2 (mem_image.mpr ⟨_,h,by omega⟩)
      have eq : j+1=i := by
        by_contra e
        have := old.1
        exact no ⟨i-1,by omega,by omega,by omega,g⟩
      exact (d (mem_image.mpr ⟨_,p,eq⟩)).elim
    exact e.2.trans l
  intro i hi j hj lt
  by_contra no
  have m := (mem_sdiff.mp hi).1
  have k := s' i m j (mem_sdiff.mp hj).1 lt
  exact rz ((c i m).2.2.symm.trans (tr.second.step.mid _ _ (live i hi) (live j hj) lt k no).1)

theorem yyNext (ne : x≠y) (rx : r≠x) (_ry : r≠y)
    (copies : ∀ i∈A, i+1<n ∧ s i=y ∧ s (i+1)=y ∧ s (i+2)=r)
    (far : ∀ i∈A, ∀ j∈A, i<j → i+2<j) :
    A.card≤D J.card K.card := by
  by_cases h : A=∅
  · simp [h]
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨hn,e,_,f⟩ := copies k hk
  have yf : y≠Z := e ▸ tr.fresh2 _ (by omega)
  have rz : r≠z := f ▸ tr.fresh _ (by omega)
  have rf : r≠Z := f ▸ tr.fresh2 _ (by omega)
  have := tr.fy
  have c : Color (after n s G z) (AfterSet A) y r := by
    intro i hi
    obtain ⟨j,m,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b,c,d⟩ := copies j m
    have g : j∉G := fun h => ne ((tr.first.pair _ h).2.1.symm.trans b)
    have p : j+2∉G := fun h => rx (d.symm.trans (tr.first.pair _ h).2.1)
    exact ⟨⟨a,fun h => ne ((tr.first.pair _ h).2.1.symm.trans c)⟩,
      (ite_eq_right (by simpa using g)).trans c,(ite_eq_right p).trans d⟩
  have sp : Spaced (after n s G z) (AfterSet A) := by
    intro i hi j hj lt
    obtain ⟨k,m,rfl⟩ := mem_image.mp hi
    obtain ⟨l,f,rfl⟩ := mem_image.mp hj
    exact apart (bundle tr).toRun (copies _ f).1 (by have := far _ m _ f (by omega);omega)
  rw [←afterSize (A:=A)]
  exact good tr.second.step (bundle tr).last c sp (by unfold Flip;omega) ⟨yf,rf⟩
end BPE.Four

