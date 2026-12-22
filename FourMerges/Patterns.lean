import FourMerges.ExternalHigh
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

open Reflect in
theorem distinctMirror (tr : Trace n s G H J K x y z q z Z u v o i j w t)
    (ne : x ≠ y) (ext : Away x y z q)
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
  have h := threeDistinct (trace tr ne) ne.symm ⟨ext.2.1,ext.1,ext.2.2⟩
    t1' (tile a t2) t3' t4'
  simpa only [size] using h



/-- Up to naming letters the four orientations are (ab)b, a(ab), (aa)b, b(aa). -/
def RepeatedAdjacent (x y z p q : ℕ) :=
  (x≠y ∧ ((p=z ∧ q=y) ∨ (q=z ∧ p=x))) ∨
  (x=y ∧ ((p=z ∧ q≠x ∧ q≠z) ∨ (q=z ∧ p≠x ∧ p≠z)))

theorem repeat_required (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card)<9*(A.card+B.card+C.card+F.card)) :
    RepeatedAdjacent x y z p q := by
  have side := one_new_required tr t1 t2 t3 t4 fail
  have h := Nat.not_le_of_gt fail
  by_cases ne : x=y
  · subst y
    right
    refine ⟨rfl,?_⟩
    rcases side with ⟨rfl,m⟩|⟨rfl,m⟩
    · left
      refine ⟨rfl,?_,m⟩
      intro e;subst q;exact h (triple_self tr t1 t2 t3 t4)
    right
    refine ⟨rfl,?_,m⟩
    intro e;subst p
    exact h (exhausted tr (priority_excludes tr) t1 t2 t3 t4)
  left
  refine ⟨ne,?_⟩
  rcases side with ⟨rfl,m⟩|⟨rfl,m⟩
  · by_cases e : q=y
    · exact .inl ⟨rfl,e⟩
    by_cases k : q=x
    · subst q;exact (h (zigzag tr ne t1 t2 t3 t4)).elim
    exact (h (threeDistinct tr ne ⟨k,e,m⟩ t1 t2 t3 t4)).elim
  by_cases e : p=x
  · exact .inr ⟨rfl,e⟩
  by_cases k : p=y
  · subst p;exact (h (zigzagMirror tr ne t1 t2 t3 t4)).elim
  exact (h (distinctMirror tr ne ⟨e,k,m⟩ t1 t2 t3 t4)).elim

theorem outside_repeats (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (no : ¬RepeatedAdjacent x y z p q)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) :=
  Nat.le_of_not_lt (fun h => no (repeat_required tr t1 t2 t3 t4 h))
end BPE.Four

