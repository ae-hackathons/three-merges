import FourMerges.LastBoth
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem uniqueSpecial (g : FourRun n s G x y z p q Z b c d)
    (a : Contest n s A B C F) (bad : Loss G.card b c d A B C F)
    (ca : Color (input n s) A l r) (cb : Color (input n s) B l r)
    (ne : l≠r) (fl : Flip x y l r) : False := by
  have co : Color (input n s) (A ∪ B) l r := fun i h => (mem_union.mp h).elim (ca i) (cb i)
  have paid := g.cap _ _ _ co (sepcol co ne)
  rw [card_union_of_disjoint a.ab.sep] at paid
  have both {S : Cuts} (h : Rule n s S) : Special s n x y S ∨ S.card ≤ M b c d := by
    obtain ⟨_,t⟩ := h
    obtain ⟨u,v,c⟩ := t.round.color
    by_cases k : Flip x y u v
    · exact .inl (specialOf c k)
    exact .inr (regularM g c t.round.space k)
  have m : M b c d ≤ D c d + max b (D c d) := by unfold M;omega
  have k := bad.strong
  have := bad.three
  have := bad.four
  rcases both a.c with h|h
  · rcases both a.f with j|j
    · have := twice g (combine (combine (specialOf co fl) h) j)
      rw [a.count] at this;omega
    omega
  omega

theorem finalPattern (tr : Trace n s G H J K x y z z y Z u v o i j w t) (ne : x≠y)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have a := contest t1 t2 t3 t4
  have b := loss (bundle tr) t1 t2 t3 t4 fail
  let L := Normal n s x y
  let Q := fun S => Color (input n s) S x y
  let R := fun S => Color (input n s) S y x
  have classify (S : Cuts) : L S ∨ Q S ∨ R S := by
    unfold L Normal Q R
    by_cases p : Color (input n s) S x y
    · exact .inr (.inl p)
    by_cases q : Color (input n s) S y x
    · exact .inr (.inr q)
    exact .inl ⟨p,q⟩
  refine sortFour (L:=L) (Q:=Q) (R:=R) ?_ ?_ ?_ ?_ a b
    (classify A) (classify B) (classify C) (classify F)
  · exact fun g l p q => uniqueSpecial (bundle tr) g l p q ne (.inl ⟨rfl,rfl⟩)
  · exact fun g l p q => uniqueSpecial (bundle tr) g l p q ne.symm (.inr ⟨rfl,rfl⟩)
  · exact fun g l p q r _ => threeNormals tr ne g.last.mid.swap l.last.mid.swap p q r
  exact fun g l p q r k =>
    hasBoth tr ne g.last.mid.swap.last.mid l.last.mid.swap.last.mid k r p q

/-- Four greedy merges against any four disjoint partial replacements, with no pair restrictions. -/
theorem optimal_four (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,ne,a,b,c,f,bad⟩ :=
    normalized_failure tr t1 t2 t3 t4 fail
  exact Nat.not_le_of_gt bad (finalPattern run ne a b c f)
end BPE.Four

