import FourMerges.TurnCosts
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem Turn.localLetters (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (h : threshold x y Z u v b c d < A.card) :
    ∀ i ∈ A, i<n ∧ (s i=x ∨ s i=y) ∧ (s (i+1)=x ∨ s (i+1)=y) := by
  intro i hi
  refine ⟨(a.live i hi).1,?_⟩
  rcases g.sort st cap a h with e|e|e
  · have := (e i hi).2; unfold Flip at this; omega
  · exact ⟨.inl (e i hi).2.1,.inl (e i hi).2.2⟩
  · exact ⟨.inr (e i hi).2.1,.inr (e i hi).2.2⟩

theorem edgeNumbers {U a : ℕ} (e : 2*U ≤ 3*a+3*b+2*peak a b c d) :
    9*U ≤ 16*(a+b+c+d) := by
  unfold peak D at e
  omega

/-- The second greedy pair is the reverse of the first. -/
theorem reverse_pair_four (tr : Trace n s G H J K x y z y x Z u v o i j w t)
    (ne : x ≠ y) (xf : x≠Z) (yf : y≠Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g : Turn n s G x y z Z H.card J.card K.card := ⟨bundle tr,ne,xf,yf⟩
  let R := threshold x y Z u v H.card J.card K.card
  by_cases h : R < A.card ∧ R < B.card ∧ R < C.card ∧ R < F.card
  case neg => exact g.small tr.third.step tr.fourth.best t1 t2 t3 t4 h
  obtain ⟨a,b,c,f⟩ := h
  have step := tr.third.step
  have cap := tr.fourth.best
  have m := g.extend step cap t1 (by simp [Isolated]) a
  rw [empty_union] at m
  have all := g.extend step cap t4 (g.extend step cap t3 (g.extend step cap t2 m b) c) f
  have e := g.edges step cap (by
    intro i hi
    rcases mem_union.mp hi with e|e
    · rcases mem_union.mp e with e|e
      · rcases mem_union.mp e with e|e
        · exact g.localLetters step cap t1 a _ e
        · exact g.localLetters step cap t2 b _ e
      · exact g.localLetters step cap t3 c _ e
    · exact g.localLetters step cap t4 f _ e) all
  rw [sumcard t4 (Subset.refl _),sumcard t3 (Subset.refl _),sumcard t2 (Subset.refl _)] at e
  exact edgeNumbers e
end BPE.Four
