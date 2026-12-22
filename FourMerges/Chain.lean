import FourMerges.Turn
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

structure Chain (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x y z q Z b c d : ℕ)
    extends FourRun n s G x y z y q Z b c d where
  ne : x ≠ y
  ext : Away x y z q
  xf : x ≠ Z
  yf : y ≠ Z
  qf : q ≠ Z

def rect (x y z Z u v b c d : ℕ) := min (min (2*b) (2*D c d))
  (min b (Cell u v x y c d + Cell u v x Z c d) +
   min b (Cell u v z y c d + Cell u v z Z c d))

theorem Chain.bb (g : Chain n s G x y z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (co : Color (input n s) A y y) (sp : Spaced (input n s) A) :
    A.card ≤ strip y z Z u v b c d := by
  have ext := g.ext
  unfold Away at ext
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
    unfold strip;  exact le_min (le_min (by omega) (by omega)) (Nat.add_le_add a e)

theorem Chain.qx (g : Chain n s G x y z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (co : Color (input n s) A q x) (sp : Spaced (input n s) A) :
    A.card ≤ rect x q z Z v u b c d := by
  have ext := g.ext
  unfold Away at ext
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have mid {S : Cuts} {l : ℕ} (k : l=x ∨ l=z)
      (col : Color (after n s G z) S q l) (a : Spaced (after n s G z) S) :
      S.card ≤ min b (Cell v u l q c d + Cell v u l Z c d) ∧ S.card ≤ D c d := by
    have base := g.tail.cap _ _ _ col a
    rcases split_pair g.step2 col a (by unfold Flip; omega) with ⟨e,_⟩|⟨_,tw⟩
    · exact (e rfl).elim
    · refine ⟨le_min base ?_,twin_bound g.last ⟨.inr rfl,.inl g.qf⟩ tw⟩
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
    unfold rect; exact le_min (le_min (by omega) (by omega)) (Nat.add_le_add a e)

  · exact (e rfl).elim
theorem shaveRect {p a : ℕ} (h : p≠z) (k : a≠Z) (l : p≠a) (j : z≠a) (f : p≠Z) (e : z≠Z)
    (m : u≠a ∧ u≠Z) :
    rect p a z Z u v b c d ≤ b+2*d := by
  unfold rect
  apply le_trans (min_le_right ..)
  have safe {l} (ok : l≠v ∧ (l≠u ∨ (a≠v ∧ Z≠v))) :
      min b (Cell u v l a c d + Cell u v l Z c d) ≤ 2*d := by
    apply le_trans (min_le_right ..)
    unfold Cell; split_ifs <;> omega
  by_cases e' : p≠v ∧ (p≠u ∨ (a≠v ∧ Z≠v))
  · have := safe (l:=p) (by omega)
    omega
  · have := safe (l:=z) (by omega)
    omega

theorem midRect {p a : ℕ} (h : v≠p ∧ v≠z) (m : u=a ∨ u=Z) (k : a≠Z) (f : p≠Z) (pa : p≠a) (za : z≠a)
    (j : z≠Z) : rect p a z Z u v b c d ≤ 2*c+2*d := by
  unfold rect
  apply le_trans (min_le_right ..)
  have safe {i} (e : i=p ∨ i=z) : min b (Cell u v i a c d + Cell u v i Z c d) ≤ c+d := by
    apply le_trans (min_le_right ..)
    unfold Cell; split_ifs <;> omega
  have := safe (.inl rfl)
  have := safe (.inr rfl)
  omega

theorem Chain.corners (g : Chain n s G x y z q Z b c d) (u v : ℕ) :
    let S := threshold q y Z u v b c d
    let m := min (strip y z Z u v b c d) (rect x q z Z v u b c d)
    (m ≤ b+2*d ∧ S ≤ max b (D c d)) ∨ (m ≤ 2*c+2*d ∧ S ≤ max b (c+d)) := by
  have ext := g.ext
  unfold Away at ext
  have qf := g.qf
  have ne := g.ne
  have xf := g.xf
  have yf := g.yf
  have fx := g.fx
  have fy := g.fy
  have zf := g.diff
  dsimp only [threshold]; split
  · right
    refine ⟨?_,by omega⟩
    exact le_trans (min_le_right ..) (midRect (by omega) (by omega) qf xf (by omega) (by omega) zf)
  · left
    refine ⟨?_,by omega⟩
    by_cases e : u≠y ∧ u≠Z ∧ (u≠z ∨ v≠y)
    · exact le_trans (min_le_left ..) (shaveStrip fy yf e)
    exact le_trans (min_le_right ..) (shaveRect fx qf (by omega) (by omega) xf zf (by omega))
end BPE.Four
