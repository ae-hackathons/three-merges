import FourMerges.Groups
namespace BPE.Four
open Finset
variable {A B C F G H J P Q : Cuts} {n x y z p q Z b c d u v R e : ℕ} {s : ℕ → ℕ}

def Box (w : Row) (i j l r m : ℕ) := ∀ {S a b}, (a=i ∨ a=j) → (b=l ∨ b=r) →
  Color w S a b → Spaced w S → S.card ≤ m

theorem crossLeft (g : Two n s G x y z p q Z b c d) (col : Color (input n s) A y p)
    {m : ℕ} (box : Box g.w y z p Z m) : A.card ≤ 4*m := by
  have l := g.left2
  have r := g.right2
  unfold Away at l r
  have sp := sepcol col (by omega)
  have mid {S : Cuts} {a : ℕ} (h : a=y ∨ a=z) (k : Color (after n s G z) S a p)
      (j : Spaced (after n s G z) S) : S.card ≤ 2*m := by
    rcases split_pair g.step2 k j (by unfold Flip; omega) with ⟨_,tw⟩|⟨no,_⟩
    · apply divide tw
      intro U V ca sa cb sb
      have := box h (.inl rfl) ca sa
      have := box h (.inr rfl) cb sb
      omega
    · exact (no rfl).elim
  rcases split_pair g.toRun.step col sp (by unfold Flip; omega) with ⟨no,_⟩|⟨_,tw⟩
  · exact (no rfl).elim
  apply divide tw
  intro U V ca sa cb sb
  have := mid (.inl rfl) ca sa
  have := mid (.inr rfl) cb sb
  omega

theorem crossRight (g : Two n s G x y z p q Z b c d) (col : Color (input n s) A q x)
    {m : ℕ} (box : Box g.w q Z x z m) : A.card ≤ 4*m := by
  have l := g.left2
  have r := g.right2
  unfold Away at l r
  have sp := sepcol col (by omega)
  have mid {S : Cuts} {a : ℕ} (h : a=x ∨ a=z) (k : Color (after n s G z) S q a)
      (j : Spaced (after n s G z) S) : S.card ≤ 2*m := by
    rcases split_pair g.step2 k j (by unfold Flip; omega) with ⟨no,_⟩|⟨_,tw⟩
    · exact (no rfl).elim
    apply divide tw
    intro U V ca sa cb sb
    have := box (.inl rfl) h ca sa
    have := box (.inr rfl) h cb sb
    omega
  rcases split_pair g.toRun.step col sp (by unfold Flip; omega) with ⟨_,tw⟩|⟨no,_⟩
  · apply divide tw
    intro U V ca sa cb sb
    have := mid (.inl rfl) ca sa
    have := mid (.inr rfl) cb sb
    omega
  · exact (no rfl).elim

def W (a b c : ℕ) := min a (min (2*b) (4*c))

end BPE.Four
