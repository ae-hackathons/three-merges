import FourMerges.Column
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

def TailSet (n : ℕ) (s : ℕ → ℕ) (x : ℕ) (S A : Cuts) :=
  (∀ i∈A, i<n ∧ s i∈S ∧ s (i+1)=x) ∧
  (∀ i∈A, ∀ j∈A, i<j → s i=s j → i+1<j)

theorem TailSet.single (r : Rule n s A) (a : Color (input n s) A l x) :
    TailSet n s x {l} A := by
  obtain ⟨_,t⟩ := r
  exact ⟨fun i hi => ⟨(a i hi).1,mem_singleton.mpr (a i hi).2.1,(a i hi).2.2⟩,
    fun i hi j hj lt _ => t.round.thin i hi j hj lt⟩

theorem TailSet.extend (a : TailSet n s x P A) (r : Rule n s B)
    (h : Color (input n s) B l x) (no : l∉P) : TailSet n s x (insert l P) (A ∪ B) := by
  obtain ⟨_,t⟩ := r
  constructor
  · intro i hi
    rcases mem_union.mp hi with e|e
    · exact ⟨(a.1 i e).1,mem_insert_of_mem (a.1 i e).2.1,(a.1 i e).2.2⟩
    exact ⟨(h i e).1,mem_insert.mpr (.inl (h i e).2.1),(h i e).2.2⟩
  intro i hi j hj lt eq
  have dif (i j) (p : i∈A) (q : j∈B) (e : s i=s j) : False :=
    no ((e.trans (show s j=l from (h j q).2.1)) ▸ (a.1 i p).2.1)
  rcases mem_union.mp hi with a'|b' <;> rcases mem_union.mp hj with c'|d'
  · exact a.2 _ a' _ c' lt eq
  · exact (dif i j a' d' eq).elim
  · exact (dif j i c' b' eq.symm).elim
  · exact t.round.thin i b' j d' lt

theorem right_column (tr : Trace n s G H J K x y z z x Z u v o i j w t)
    (ne : x≠y) (a : TailSet n s x P A) (size : P.card+1≤k) (k2 : 2≤k) :
    A.card ≤ G.card+H.card+(J.card+(k-1)*min J.card (2*K.card)) ∧
    (u≠x → A.card ≤ G.card+H.card+(2*J.card+(k-2)*min J.card K.card)) := by
  classical
  let g := bundle tr
  let f := fun i => i+1∈G ∨ i∈H
  let U := A.filter f
  let E := A.filter (fun i => ¬f i)
  have ucard : U.card≤G.card+H.card := by
    have left : (U.filter (fun i => i+1∈G)).card ≤ G.card := by
      rw [←card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) from fun _ _ => Nat.succ.inj)]
      apply card_le_card
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    have right : (U.filter (fun i => i+1∉G)).card≤H.card := by
      apply card_le_card
      intro i hi
      obtain ⟨m,no⟩ := mem_filter.mp hi
      exact (mem_filter.mp m).2.resolve_left no
    have := card_filter_add_card_filter_not (s:=U) (fun i => i+1∈G)
    omega
  have row (i) (hi : i∈E) : w.live i ∧ w.R i=x ∧
      (w.L i=s i ∨ (s i=x ∧ w.L i=Z)) ∧ i∉G ∧ i+1∉G := by
    obtain ⟨h,no⟩ := mem_filter.mp hi
    obtain ⟨hn,_,r⟩ := a.1 i h
    have ng : i∉G := by
      intro hit
      have ky : s (i+1)=y := (g.chosen _ hit).2.2
      have xx : x=y := r.symm.trans ky
      exact ne xx
    have nr : i+1∉G := fun m => no (.inl m)
    have li : (after n s G z).live i := ⟨hn,ng⟩
    have e : (after n s G z).R i=x := (ite_eq_right nr).trans r
    have nh : i∉H := fun m => no (.inr m)
    have nz : (after n s G z).L i≠z := fun l => nh (fullChoice tr.second g.fx.symm li l e)
    have l : (after n s G z).L i=s i := by
      simp only [after] at nz ⊢
      split at nz
      · exact (nz rfl).elim
      exact ite_eq_right (by assumption)
    have h' := (tr.second.live _).mpr ⟨li,nh⟩
    have fx := g.fx
    have := tr.second.step.left _ h'
    have := tr.second.step.right _ h'
    exact ⟨h',by omega,by omega,ng,nr⟩
  have co (i) (hi : i∈E) : w.live i ∧ w.R i=x ∧ w.L i∈insert Z P := by
    obtain ⟨l,r,k,_⟩ := row _ hi
    refine ⟨l,r,mem_insert.mpr ?_⟩
    rcases k with k|k
    · exact .inr (k.symm ▸ (a.1 i (mem_filter.mp hi).1).2.1)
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
    have dist := a.2 i ai j aj lt (by omega)
    have between : Between (after n s G z) i j := ⟨i+1,by omega,dist,by omega,nr⟩
    by_contra no
    have h := (tr.second.step.mid i j l (row j hj).1 lt between no).1
    exact g.fx (((ite_eq_right nr).trans (a.1 _ ai).2.2).symm.trans h)
  have c := columnBound tr.third.step tr.third.choice.best tr.fourth.best co
    ((card_insert_le ..).trans size) k2 sp
  have add : U.card+E.card=A.card := card_filter_add_card_filter_not f
  exact ⟨by omega,fun p => by have := c.2 p;omega⟩
end BPE.Four
