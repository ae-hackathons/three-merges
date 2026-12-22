import FourMerges.Patterns
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem selfColumn (tr : Trace n s G H J K x x z z q Z u v o i j w t)
    (qx : q≠x) (qz : q≠z) (a : TailSet n s x P A) (size : P.card≤3)
    (safe : ∀ i∈A, i+1∈A → i+1∉G) :
    A.card ≤ G.card+(J.card+3*min J.card (2*K.card)) := by
  classical
  let g := bundle tr
  let f := fun i => i+1∈G ∨ i∈G
  let U := A.filter f
  let E := A.filter (fun i => ¬f i)
  have ucard : U.card≤G.card := by
    let V := U.filter (fun i => i+1∈G)
    let W := U.filter (fun i => i+1∉G)
    have sub : AfterSet V ⊆ G := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    have ws : W ⊆ G := by
      intro i hi
      obtain ⟨j,hj⟩ := mem_filter.mp hi
      exact (mem_filter.mp j).2.resolve_left hj
    have ds : Disjoint (AfterSet V) W := by
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨j,h,rfl⟩ := mem_image.mp hi
      exact safe _ (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp (mem_filter.mp hj).1).1 (ws hj)
    have := card_le_card (union_subset sub ws)
    rw [card_union_of_disjoint ds,afterSize] at this
    have e : V.card+W.card=U.card := card_filter_add_card_filter_not _
    omega
  have row (i) (hi : i∈E) : w.live i ∧ w.R i=x ∧
      (w.L i=s i ∨ (s i=x ∧ w.L i=z ∨ s i=q ∧ w.L i=Z)) ∧ i∉G ∧ i+1∉G := by
    obtain ⟨h,no⟩ := mem_filter.mp hi
    obtain ⟨hn,_,r⟩ := a.1 i h
    have ng : i∉G := fun a => no (.inr a)
    have nr : i+1∉G := fun a => no (.inl a)
    have li : (after n s G z).live i := ⟨hn,ng⟩
    have e : (after n s G z).R i=x := (ite_eq_right nr).trans r
    have nh : i∉H := fun m => qx ((tr.second.choice.pair i m).2.2.symm.trans e)
    have l : (after n s G z).L i=s i ∨ (s i=x ∧ (after n s G z).L i=z) := by
      simp only [after]
      split
      · rename_i a'
        have h : s (i-1+1)=x := (g.chosen _ a'.2).2.2
        rw [Nat.sub_add_cancel a'.1] at h
        exact .inr ⟨h,rfl⟩
      exact .inl rfl
    have h' := (tr.second.live _).mpr ⟨li,nh⟩
    have fx := g.fx
    have := tr.second.step.left _ h'
    have := tr.second.step.right _ h'
    exact ⟨h',by omega,by omega,ng,nr⟩
  let rename := fun r => if r=x then z else r
  have co (i) (hi : i∈E) : w.live i ∧ w.R i=x ∧ w.L i∈insert Z (P.image rename) := by
    obtain ⟨l,r,k,ng,_⟩ := row _ hi
    have ⟨hn,m,ri⟩ := a.1 i (mem_filter.mp hi).1
    refine ⟨l,r,mem_insert.mpr ?_⟩
    rcases k with k|k|k
    · have e : s i≠x := by
        intro yes
        have p := (tr.scan i hn yes ri).resolve_left ng
        have z' : (after n s G z).L i=z := ite_eq_left p
        have := tr.second.step.left i l
        have := tr.fx;omega
      exact .inr (mem_image.mpr ⟨_,m,(ite_eq_right e).trans k.symm⟩)
    · exact .inr (mem_image.mpr ⟨_,m,(ite_eq_left k.1).trans k.2.symm⟩)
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
  have e : (insert Z (P.image rename)).card≤4 := (card_insert_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans size) 1)
  have c := (columnBound tr.third.step tr.third.choice.best tr.fourth.best co e (by decide) sp).1
  have add : U.card+E.card=A.card := card_filter_add_card_filter_not f
  omega
end BPE.Four
