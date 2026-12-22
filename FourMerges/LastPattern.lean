import FourMerges.FrontAll
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem last_pattern (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card)<9*(A.card+B.card+C.card+F.card)) :
    x≠y ∧ ((p=z ∧ q=y) ∨ (p=x ∧ q=z)) := by
  rcases repeat_required tr t1 t2 t3 t4 fail with ⟨ne,h⟩|⟨e,k⟩
  · exact ⟨ne,h.imp_right And.symm⟩
  subst y
  rcases k with ⟨rfl,hx,hz⟩|⟨rfl,hx,hz⟩
  · exact (Nat.not_le_of_gt fail (selfExtension tr hx hz t1 t2 t3 t4)).elim
  exact (Nat.not_le_of_gt fail (frontResult tr hx hz t1 t2 t3 t4)).elim

theorem repeatedFirst (tr : Trace n s G H J K x x z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) :=
  Nat.le_of_not_lt (fun h => (last_pattern tr t1 t2 t3 t4 h).1 rfl)

/- A failure can always be oriented as xy → z, then zy, with x ≠ y. -/
open Reflect in
theorem normalized_failure (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card)<9*(A.card+B.card+C.card+F.card)) :
    ∃ (s' : ℕ → ℕ) (G H J K A B C F : Cuts) (x y z Z u v o i j : ℕ) (w t : Row),
      Trace n s' G H J K x y z z y Z u v o i j w t ∧ x≠y ∧
      Tile n s' ∅ A ∧ Tile n s' A B ∧ Tile n s' (A ∪ B) C ∧ Tile n s' (A ∪ B ∪ C) F ∧
      16*(G.card+H.card+J.card+K.card)<9*(A.card+B.card+C.card+F.card) := by
  obtain ⟨ne,h⟩ := last_pattern tr t1 t2 t3 t4 fail
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tr,ne,t1,t2,t3,t4,fail⟩
  have a : n ∉ A := fun h => Nat.lt_irrefl _ (t1.live n h).1
  have b : n ∉ B := fun h => Nat.lt_irrefl _ (t2.live n h).1
  have c : n ∉ C := fun h => Nat.lt_irrefl _ (t3.live n h).1
  have t1' := tile (notMem_empty _) t1
  have t3' := tile (by simp [a,b]) t3
  have t4' := tile (by simp [a,b,c]) t4
  rw [show back n ∅=∅ by simp [back]] at t1'
  simp only [join] at t3' t4'
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,trace tr ne,ne.symm,t1',tile a t2,t3',t4',
    by simpa only [size] using fail⟩
end BPE.Four

