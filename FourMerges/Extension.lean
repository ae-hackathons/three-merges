import FourMerges.SelfBound
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem extension_column (tr : Trace n s G H J K x y z z q Z u v o i j w t)
    (ne : x≠y) (qx : q≠x) (qz : q≠z) (a : TailSet n s x P A) (size : P.card+2≤k) (k2 : 2≤k) :
    A.card ≤ G.card+(J.card+(k-1)*min J.card (2*K.card)) ∧
    (u≠x → A.card ≤ G.card+(2*J.card+(k-2)*min J.card K.card)) := by
  classical
  let g := bundle tr
  let f := fun i => i+1∈G
  let U := A.filter f
  let E := A.filter (fun i => ¬f i)
  have ucard : U.card≤G.card := by
    rw [←card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) from fun _ _ => Nat.succ.inj)]
    apply card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have row (i) (hi : i∈E) : w.live i ∧ w.R i=x ∧
      (w.L i=s i ∨ (s i=y ∧ w.L i=z ∨ s i=q ∧ w.L i=Z)) ∧ i∉G ∧ i+1∉G := by
    obtain ⟨h,no⟩ := mem_filter.mp hi
    obtain ⟨hn,_,r⟩ := a.1 i h
    have ng : i∉G := by
      intro hit
      have ky : s (i+1)=y := (g.chosen _ hit).2.2
      have xx : x=y := r.symm.trans ky
      exact ne xx
    have nr : i+1∉G := no
    have li : (after n s G z).live i := ⟨hn,ng⟩
    have e : (after n s G z).R i=x := (ite_eq_right nr).trans r
    have nh : i∉H := fun m => qx ((tr.second.choice.pair i m).2.2.symm.trans e)
    have l : (after n s G z).L i=s i ∨ (s i=y ∧ (after n s G z).L i=z) := by
      simp only [after]
      split
      · rename_i a'
        have h : s (i-1+1)=y := (g.chosen _ a'.2).2.2
        rw [Nat.sub_add_cancel a'.1] at h
        exact .inr ⟨h,rfl⟩
      exact .inl rfl
    have h' := (tr.second.live _).mpr ⟨li,nh⟩
    have fx := g.fx
    have := tr.second.step.left _ h'
    have := tr.second.step.right _ h'
    exact ⟨h',by omega,by omega,ng,nr⟩
  have co (i) (hi : i∈E) : w.live i ∧ w.R i=x ∧ w.L i∈insert Z (insert z P) := by
    obtain ⟨l,r,k,_⟩ := row _ hi
    refine ⟨l,r,mem_insert.mpr ?_⟩
    rcases k with k|k|k
    · exact .inr (mem_insert_of_mem (k.symm ▸ (a.1 i (mem_filter.mp hi).1).2.1))
    · exact .inr (mem_insert.mpr (.inl k.2))
    exact .inl k.2
  have sp : ∀ i∈E, ∀ j∈E, i<j → w.L i=w.L j → Between w i j := by
    intro i hi j hj lt eq
    obtain ⟨l,r,b,m,nr⟩ := row i hi
    obtain ⟨_,_,c,_⟩ := row j hj
    have ai := (mem_filter.mp hi).1
    have aj := (mem_filter.mp hj).1
    have ni := (a.1 _ ai).1
    have nj := (a.1 _ aj).1
    have := g.new2 i (by omega)
    have := g.new2 j (by omega)
    have := g.fresh i (by omega)
    have := g.fresh j (by omega)
    have := g.diff
    have dist := a.2 i ai j aj lt (by omega)
    have between : Between (after n s G z) i j := ⟨i+1,by omega,dist,by omega,nr⟩
    by_contra no
    have h := (tr.second.step.mid i j l (row j hj).1 lt between no).1
    exact g.fx (((ite_eq_right nr).trans (a.1 _ ai).2.2).symm.trans h)
  have c := columnBound tr.third.step tr.third.choice.best tr.fourth.best co
    ((card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) 1).trans size)) k2 sp
  have add : U.card+E.card=A.card := card_filter_add_card_filter_not f
  exact ⟨by omega,fun p => by have := c.2 p;omega⟩
end BPE.Four
