import FourMerges.RightRun
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def Inner (n : ℕ) (s : ℕ → ℕ) (x : ℕ) (A : Cuts) :=
  ∀ T : Cuts, T ⊆ A → Color (input n s) T x x → Short T

theorem onlyOne {T : Cuts} (t1 : Tile n s ∅ A) (t2 : Tile n s A B)
    (t3 : Tile n s (A ∪ B) C) (t4 : Tile n s (A ∪ B ∪ C) F)
    (sub : T ⊆ A ∪ B ∪ C ∪ F) (bad : ¬Short T)
    (cl : ∀ L, (L=A ∨ L=B ∨ L=C ∨ L=F) → L ⊆ T ∨
      ((∀ i ∈ T, i ∉ L) ∧ L.card ≤ b)) :
    (A ∪ B ∪ C ∪ F).card ≤ T.card+b := by
  have reject {L M : Cuts} (sh : Short (L ∪ M)) (k : T ⊆ L ∪ M) : False :=
    bad (fun _ h i j l => sh _ (k h) (k i) (k j) (k l))
  have fit {L : Cuts} (k : (A ∪ B ∪ C ∪ F) ⊆ T ∪ L) (c : L.card≤b) :
      (A ∪ B ∪ C ∪ F).card ≤ T.card+b :=
    (card_le_card k).trans ((card_union_le ..).trans (by omega))
  have a := cl A (by simp)
  have b' := cl B (by simp)
  have c := cl C (by simp)
  have f := cl F (by simp)
  have drop {i} (h : i∈T) := sub h
  simp only [mem_union] at drop
  have ab := two_short t1.round t2.round (Subset.refl _)
  have ac := two_short t1.round t3.round subset_union_left
  have af := two_short t1.round t4.round (subset_union_left.trans subset_union_left)
  have bc := two_short t2.round t3.round subset_union_right
  have bf := two_short t2.round t4.round (subset_union_right.trans subset_union_left)
  have cf := two_short t3.round t4.round subset_union_right
  rcases a with a|⟨a,d⟩
  · rcases b' with b'|⟨b',d⟩
    · rcases c with c|⟨c,d⟩
      · rcases f with f|⟨_,d⟩
        · exact (card_le_card (union_subset (union_subset (union_subset a b') c) f)).trans (by omega)
        · exact fit (union_subset_union (union_subset (union_subset a b') c) (Subset.refl _)) d
      rcases f with f|⟨f,_⟩
      · exact fit (union_subset (union_subset_union (union_subset a b') (Subset.refl _))
          (f.trans subset_union_left)) d
      exact (reject ab (fun i h => by have k := drop h; have := f i h; have := c i h; simp only [mem_union]; grind)).elim
    rcases c with c|⟨c,_⟩
    · rcases f with f|⟨f,_⟩
      · exact fit (union_subset (union_subset (union_subset_union a (Subset.refl _))
          (c.trans subset_union_left)) (f.trans subset_union_left)) d
      exact (reject ac (fun i h => by have k := drop h; have := f i h; have := b' i h; simp only [mem_union]; grind)).elim
    exact (reject af (fun i h => by have k := drop h; have := c i h; have := b' i h; simp only [mem_union]; grind)).elim
  rcases b' with b'|⟨b',_⟩
  · rcases c with c|⟨c,_⟩
    · rcases f with f|⟨f,_⟩
      · exact fit (union_subset (union_subset (union_subset subset_union_right (b'.trans subset_union_left))
          (c.trans subset_union_left)) (f.trans subset_union_left)) d
      exact (reject bc (fun i h => by have k := drop h; have := a i h; have := f i h; simp only [mem_union]; grind)).elim
    exact (reject bf (fun i h => by have k := drop h; have := a i h; have := c i h; simp only [mem_union]; grind)).elim
  exact (reject cf (fun i h => by have k := drop h; have := a i h; have := b' i h; simp only [mem_union]; grind)).elim
end BPE.Four
