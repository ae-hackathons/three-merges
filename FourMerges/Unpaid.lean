import FourMerges.Runs
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem Side.chargeOne (g : Side n s G x y z x Z b c d)
    (cl : Clean s x y A) (h : ∀ i ∈ A, i < n ∧ (i ∈ G ∨ (s (i+1)=x ∧
      (s i=y ∨ s i=x ∨ s i=r)))) {m : ℕ}
    (cost : ∀ E : Cuts, (∀ i ∈ E, (after n s G z).live i ∧ (after n s G z).R i=x ∧
      ((after n s G z).L i=y ∨ (after n s G z).L i=z ∨
       (after n s G z).L i=x ∨ (after n s G z).L i=r)) →
      (∀ i ∈ E, ∀ j ∈ E, i<j → (after n s G z).L i=(after n s G z).L j →
        Between (after n s G z) i j) → E.card ≤ m) : A.card ≤ G.card + m := by
  rw [←Nat.add_zero G.card,←card_empty (α:=ℕ)]
  apply g.charge cl
  intro E e
  have kg (i) (hi : i ∈ E) := (h _ (e i hi).1).2.resolve_left (e i hi).2.1
  have col (i) (hi : i ∈ E) : (after n s G z).L i=s i ∨ (after n s G z).L i=z := by
    simp only [after]; split <;> simp
  apply cost
  · intro i hi
    obtain ⟨a,k,l,_⟩ := e i hi
    exact ⟨⟨(h _ a).1,k⟩,(ite_eq_right l).trans (kg i hi).1,by
      have := col i hi; have := (kg i hi).2; omega⟩
  · intro i hi j hj lt eq
    have far : i+1 < j := by
      by_contra no
      have : j=i+1 := by omega
      subst j
      have p : ¬(0 < i+1 ∧ i+1-1 ∈ G) := by simpa using (e i hi).2.1
      have f : (after n s G z).L (i+1) = x := (ite_eq_right p).trans (kg i hi).1
      have a : s i=x := by have := g.fx; have := col i hi; omega
      exact cl i (e i hi).1 (e _ hj).1 ⟨(kg i hi).1,.inr ⟨a,(kg _ hj).1⟩⟩
    exact ⟨i+1,by omega,far,by have := (h _ (e j hj).1).1; omega,(e i hi).2.2.1⟩

theorem peel {a m : ℕ} (h : ∀ S : Cuts, S ⊆ A → Color w S r x → S.card ≤ a)
    (co : ∀ i ∈ A, w.live i ∧ w.R i=x)
    (k : ∀ S : Cuts, S ⊆ A → (∀ i ∈ S, w.L i ≠ r) → S.card ≤ m) : A.card ≤ a+m := by
  have := h (A.filter (fun i => w.L i=r)) (filter_subset ..)
    (fun i hi => ⟨(co _ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2,(co _ (mem_filter.mp hi).1).2⟩)
  have := k (A.filter (fun i => ¬w.L i=r)) (filter_subset ..) (fun _ hi => (mem_filter.mp hi).2)
  have := card_filter_add_card_filter_not (s:=A) (fun i => w.L i=r)
  omega

theorem Side.row (g : Side n s G x y z x Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (co : Color (after n s G z) A r x) (sp : Spaced (after n s G z) A)
    (ne : r≠x) (fz : r≠Z) (nv : r≠v) : A.card ≤ c+d := by
  have xf := g.xf
  rcases split_pair g.step2 co sp (by unfold Flip; omega) with ⟨_,tw⟩|⟨e,_⟩
  · apply divide tw
    intro U V a h l k
    have := g.last.cap _ _ _ a h
    have := g.last.cap _ _ _ l k
    by_cases safe : x ≠ u ∧ (r ≠ u ∨ x ≠ v)
    · have := stillBound st cap a h nv safe.1 safe.2; omega
    by_cases safe' : Z ≠ u ∧ (r ≠ u ∨ Z ≠ v)
    · have := stillBound st cap l k nv safe'.1 safe'.2; omega
    omega
  · exact (e rfl).elim

theorem Side.largeSelf (g : Side n s G x y z x Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (h : max b (c+2*d) < A.card) :
    ∀ i ∈ A, i < n ∧ (i ∈ G ∨ (s (i+1)=x ∧
      (s i=y ∨ s i=x ∨ s i=(if v=z ∨ v=Z then x else v)))) := by
  intro i hi
  refine ⟨(a.live i hi).1,?_⟩
  rcases g.sort a (by unfold D; omega) with e|e|e|⟨r,_,k,l,m,col,tw⟩
  · rcases (e i hi).2 with ⟨p,q⟩|⟨p,q⟩
    · exact .inl (g.forced g.ne (a.live i hi).1 p q)
    · exact .inr ⟨q,.inl p⟩
  · exact .inr ⟨(e i hi).2.2,.inr (.inl (e i hi).2.1)⟩
  · exact .inr ⟨(e i hi).2.2,.inr (.inl (e i hi).2.1)⟩
  · exact .inr ⟨(col i hi).2.2,.inr (.inr ((col i hi).2.1.trans
      (g.narrow st cap k l m tw (by omega))))⟩
end BPE.Four
