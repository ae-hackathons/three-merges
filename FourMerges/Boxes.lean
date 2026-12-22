import FourMerges.Double
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

structure Turn (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x y z Z b c d : ℕ)
    extends FourRun n s G x y z y x Z b c d where
  ne : x ≠ y
  xf : x ≠ Z
  yf : y ≠ Z

def threshold (x y Z u v b c d : ℕ) :=
  max b (min (D c d) (if (u=y ∨ u=Z) ∧ (v=x ∨ v=Z) then c+d else D c d))

def Cell (u v i j c d : ℕ) :=
  if i=v ∨ j=u ∨ (i=u ∧ j=v) then c else d

theorem cellCost {w t : Row} (st : Step w t J u v o) (cap : Cap t d) (h : Cap w c)
    (col : Color w A i j) (sp : Spaced w A) : A.card ≤ Cell u v i j c d := by
  unfold Cell
  split
  · exact h _ _ _ col sp
  · exact stillBound st cap col sp (by omega) (by omega) (by omega)

def strip (p z Z u v b c d : ℕ) := min (min (2*b) (2*D c d))
  (min b (Cell u v p p c d + Cell u v p Z c d) +
   min b (Cell u v z p c d + Cell u v z Z c d))

theorem Turn.bb (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (co : Color (input n s) A y y) (sp : Spaced (input n s) A) :
    A.card ≤ strip y z Z u v b c d := by
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have mid {S : Cuts} {l : ℕ} (k : l=y ∨ l=z)
      (col : Color (after n s G z) S l y) (a : Spaced (after n s G z) S) :
      S.card ≤ min b (Cell u v l y c d + Cell u v l Z c d) ∧ S.card ≤ D c d := by
    have base := g.tail.cap _ _ _ col a
    rcases split_pair g.step2 col a (by unfold Flip; omega) with ⟨_,tw⟩|⟨e,_⟩
    · refine ⟨le_min base ?_,twin_bound g.last ⟨.inl rfl,.inr g.yf⟩ tw⟩
      apply divide tw
      intro L R ca sa cb sb
      have a' := cellCost st cap g.last.cap ca sa
      have b' := cellCost st cap g.last.cap cb sb
      exact Nat.add_le_add a' b'
    · exact (e rfl).elim
  rcases split_pair g.toRun.step co sp (by unfold Flip; omega) with ⟨e,_⟩|⟨_,tw⟩
  · exact (e rfl).elim
  · apply divide tw
    intro L R ca sa cb sb
    obtain ⟨a,h⟩ := mid (.inl rfl) ca sa
    obtain ⟨e,k⟩ := mid (.inr rfl) cb sb
    unfold strip; exact le_min (le_min (by omega) (by omega)) (Nat.add_le_add a e)

theorem Turn.aa (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (co : Color (input n s) A x x) (sp : Spaced (input n s) A) :
    A.card ≤ strip x z Z v u b c d := by
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have mid {S : Cuts} {l : ℕ} (k : l=x ∨ l=z)
      (col : Color (after n s G z) S x l) (a : Spaced (after n s G z) S) :
      S.card ≤ min b (Cell v u l x c d + Cell v u l Z c d) ∧ S.card ≤ D c d := by
    have base := g.tail.cap _ _ _ col a
    rcases split_pair g.step2 col a (by unfold Flip; omega) with ⟨e,_⟩|⟨_,tw⟩
    · exact (e rfl).elim
    · refine ⟨le_min base ?_,twin_bound g.last ⟨.inr rfl,.inl g.xf⟩ tw⟩
      apply divide tw
      intro L R ca sa cb sb
      have a' := cellCost st cap g.last.cap ca sa
      have b' := cellCost st cap g.last.cap cb sb
      have rev (i j) : Cell u v i j c d = Cell v u j i c d := by
        unfold Cell; split_ifs <;> omega
      rw [rev] at a' b'
      exact Nat.add_le_add a' b'
  rcases split_pair g.toRun.step co sp (by unfold Flip; omega) with ⟨_,tw⟩|⟨e,_⟩
  · apply divide tw
    intro L R ca sa cb sb
    obtain ⟨a,h⟩ := mid (.inl rfl) ca sa
    obtain ⟨e,k⟩ := mid (.inr rfl) cb sb
    unfold strip; exact le_min (le_min (by omega) (by omega)) (Nat.add_le_add a e)

  · exact (e rfl).elim
end BPE.Four
