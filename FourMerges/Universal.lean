import FourMerges.EdgesLeft
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p : ℕ}

theorem members (A : Cuts) : Size (fun i => i∈A) A.card :=
  fun _ sub => card_le_card (fun _ h => sub _ h)

theorem residual_bound (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (mixed : (p=z ∧ q≠z) ∨ (q=z ∧ p≠z))
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ G.card+H.card+J.card+34*K.card := by
  let common := fun k => Plain t z Z o k ∨ Rest t x y z p Z o k
  have each {P S : Cuts} (a : Tile n s P S) : Size (fun k => k∈S ∧ common k) (5*K.card) := by
    refine ((plainCost tr a).plus (residue tr mixed a)).smaller ?_ (by omega)
    rintro k ⟨m,h|h⟩
    · exact .inl ⟨m,h⟩
    · exact .inr ⟨m,h⟩
  have g := (members G).plus ((members H).plus (members J))
  have global := (bothCost tr.third tr.fourth.best z Z).plus
    (extraCost tr.third tr.fourth.best x y z p Z)
  have all := (g.plus global).plus (((each t1).plus (each t2)).plus ((each t3).plus (each t4)))
  have card : (A ∪ B ∪ C ∪ F).card = A.card+B.card+C.card+F.card := by
    rw [sumcard t4 (Subset.refl _),sumcard t3 (Subset.refl _),sumcard t2 (Subset.refl _)]
  rw [←card]
  apply le_trans (all _ ?_) (by omega)
  intro k hk
  by_cases cuts : k∈G ∨ k∈H ∨ k∈J
  · exact .inl (.inl cuts)
  have hn : k<n := by
    simp only [mem_union] at hk
    rcases hk with ((a|a)|a)|a
    · exact (t1.live k a).1
    · exact (t2.live k a).1
    · exact (t3.live k a).1
    · exact (t4.live k a).1
  have li : t.live k := (tr.third.live _).mpr ⟨(tr.second.live _).mpr
    ⟨⟨hn,fun m => cuts (.inl m)⟩,fun m => cuts (.inr (.inl m))⟩,fun m => cuts (.inr (.inr m))⟩
  by_cases pair : BothNew t z Z o k ∨ Extra t x y z p Z k
  · exact .inl (.inr pair)
  have e : common k := by
    by_cases h : Plain t z Z o k
    · exact .inl h
    exact .inr ⟨li,fun a => pair (.inl a),fun a => pair (.inr a),h⟩
  right
  simp only [mem_union] at hk
  rcases hk with ((a|a)|a)|a
  · exact .inl (.inl ⟨a,e⟩)
  · exact .inl (.inr ⟨a,e⟩)
  · exact .inr (.inl ⟨a,e⟩)
  · exact .inr (.inr ⟨a,e⟩)

/-- All finite inputs, no restrictions on the four greedy pairs. -/
theorem unrestricted_four (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    35*(A.card+B.card+C.card+F.card) ≤ 68*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have side := one_new_required tr t1 t2 t3 t4 (by omega)
  have := mixed_prefix tr side t1 t2 t3 t4
  have := residual_bound tr side t1 t2 t3 t4
  omega
end BPE.Four
