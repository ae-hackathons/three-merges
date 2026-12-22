import FourMerges.Cross
namespace BPE.Four
open Finset
variable {A B C F G H J P Q : Cuts} {n x y z p q Z b c d u v R o : ℕ} {s : ℕ → ℕ}
  {t : Row}

theorem stillBound {w : Row} (st : Step w t J u v o) (cap : Cap t d)
    (col : Color w A x y) (sp : Spaced w A)
    (l : x ≠ v) (r : y ≠ u) (h : x ≠ u ∨ y ≠ v) : A.card ≤ d := by
  obtain ⟨a,f⟩ := still st col sp l r h
  exact cap _ _ _ a f

theorem shaveLeft (g : Two n s G x y z p q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) (fr : y ≠ Z) (un : u ≠ p ∧ u ≠ Z)
    (col : Color (input n s) A y p) : A.card ≤ b+2*d := by
  have l := g.left2
  have r := g.right2
  have a := g.diff
  have f := g.fy
  unfold Away at l r
  have sp := sepcol col (by omega)
  have mid {S : Cuts} {i : ℕ} (h : i=y ∨ i=z) (k : Color (after n s G z) S i p)
      (j : Spaced (after n s G z) S)
      (e : i ≠ v ∧ (i ≠ u ∨ (v ≠ p ∧ v ≠ Z))) : S.card ≤ 2*d := by
    rcases split_pair g.step2 k j (by unfold Flip; omega) with ⟨_,tw⟩|⟨no,_⟩
    · apply divide tw
      intro U V ca sa cb sb
      have := stillBound st cap ca sa e.1 (Ne.symm un.1) (by omega)
      have := stillBound st cap cb sb e.1 (Ne.symm un.2) (by omega)
      omega
    · exact (no rfl).elim
  rcases split_pair g.toRun.step col sp (by unfold Flip; omega) with ⟨no,_⟩|⟨_,tw⟩
  · exact (no rfl).elim
  apply divide tw
  intro U V ca sa cb sb
  have := g.tail.cap _ _ _ ca sa
  have := g.tail.cap _ _ _ cb sb
  by_cases i : z ≠ v ∧ (z ≠ u ∨ (v ≠ p ∧ v ≠ Z))
  · have := mid (.inr rfl) cb sb i; omega
  · have := mid (.inl rfl) ca sa (by omega); omega

theorem shaveRight (g : Two n s G x y z p q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) (fr : x ≠ Z) (vn : v ≠ q ∧ v ≠ Z)
    (col : Color (input n s) A q x) : A.card ≤ b+2*d := by
  have l := g.left2
  have r := g.right2
  have a := g.diff
  have f := g.fx
  unfold Away at l r
  have sp := sepcol col (by omega)
  have mid {S : Cuts} {i : ℕ} (h : i=x ∨ i=z) (k : Color (after n s G z) S q i)
      (j : Spaced (after n s G z) S)
      (e : i ≠ u ∧ (i ≠ v ∨ (u ≠ q ∧ u ≠ Z))) : S.card ≤ 2*d := by
    rcases split_pair g.step2 k j (by unfold Flip; omega) with ⟨no,_⟩|⟨_,tw⟩
    · exact (no rfl).elim
    apply divide tw
    intro U V ca sa cb sb
    have := stillBound st cap ca sa (Ne.symm vn.1) e.1 (by omega)
    have := stillBound st cap cb sb (Ne.symm vn.2) e.1 (by omega)
    omega
  rcases split_pair g.toRun.step col sp (by unfold Flip; omega) with ⟨_,tw⟩|⟨no,_⟩
  · apply divide tw
    intro U V ca sa cb sb
    have := g.tail.cap _ _ _ ca sa
    have := g.tail.cap _ _ _ cb sb
    by_cases i : z ≠ u ∧ (z ≠ v ∨ (u ≠ q ∧ u ≠ Z))
    · have := mid (.inr rfl) cb sb i; omega
    · have := mid (.inl rfl) ca sa (by omega); omega
  · exact (no rfl).elim

theorem inside (g : Two n s G x y z p q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (fr : y ≠ Z) (fp : p ≠ Z) (un : u=p ∨ u=Z) (vn : v=q ∨ v=Z)
    (col : Color (input n s) A y p) : A.card ≤ 2*c+2*d := by
  have l := g.left2
  have r := g.right2
  have a := g.diff
  unfold Away at l r
  have sp := sepcol col (by omega)
  have mid {S : Cuts} {i : ℕ} (h : i=y ∨ i=z) (k : Color (after n s G z) S i p)
      (j : Spaced (after n s G z) S) : S.card ≤ c+d := by
    have iv : i ≠ v := by omega
    have iu : i ≠ u := by omega
    rcases split_pair g.step2 k j (by unfold Flip; omega) with ⟨_,tw⟩|⟨no,_⟩
    · apply divide tw
      intro U V ca sa cb sb
      have := g.last.cap _ _ _ ca sa
      have := g.last.cap _ _ _ cb sb
      by_cases eq : p = u
      · have := stillBound st cap cb sb iv (by omega) (.inl iu); omega
      · have := stillBound st cap ca sa iv eq (.inl iu); omega
    · exact (no rfl).elim
  rcases split_pair g.toRun.step col sp (by unfold Flip; omega) with ⟨no,_⟩|⟨_,tw⟩
  · exact (no rfl).elim
  apply divide tw
  intro U V ca sa cb sb
  have := mid (.inl rfl) ca sa
  have := mid (.inr rfl) cb sb
  omega

theorem insideBasic (g : Two n s G x y z p q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (un : u=p ∨ u=Z) (vn : v=q ∨ v=Z)
    {i j : ℕ} (col : Color (after n s G z) A i j) (sp : Spaced (after n s G z) A)
    (fi : i ≠ Z) (fj : j ≠ Z) (l : i ≠ q) (r : j ≠ p) (k : i ≠ p ∨ j ≠ q) :
    A.card ≤ d := by
  obtain ⟨ca,sa⟩ := still g.step2 col sp l r k
  exact stillBound st cap ca sa (by omega) (by omega) (by omega)

theorem insidePay (g : Two n s G x y z p q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (fx : x ≠ Z) (fy : y ≠ Z) (un : u=p ∨ u=Z) (vn : v=q ∨ v=Z) :
    Pay n s G x y z b c (2*d) := by
  have l := g.left2
  have r := g.right2
  have a := g.diff
  unfold Away at l r
  have aux {i j : ℕ} {S : Cuts} (hi : i=y ∨ i=z) (hj : j=x ∨ j=z)
      (ca : Color (after n s G z) S i j) (sa : Spaced (after n s G z) S) : S.card ≤ d := by
    obtain ⟨lc,ls⟩ := g.pass ca sa (.inr hi) (by omega)
    have iv : i ≠ v := by clear hj un; omega
    have iu : i ≠ u := by clear hj vn; omega
    have ju : j ≠ u := by clear hi vn; omega
    exact stillBound st cap lc ls iv ju (.inl iu)
  refine ⟨g.toRun,?_⟩
  intro i j k m S _ hi hj hk hm _ tw
  apply divide tw
  intro U V ca sa cb sb
  have e := aux hi hj ca sa
  have f := aux hk hm cb sb
  exact le_trans (Nat.add_le_add e f) (by omega)

theorem insideSort (g : Two n s G x y z p q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (un : u=p ∨ u=Z) (vn : v=q ∨ v=Z)
    (w : Tile n s P A) (big : max b (2*d) < A.card) :
    Special s n x y A ∨ Color (input n s) A y p ∨ Color (input n s) A q x := by
  have aux {S : Cuts} {i j : ℕ} (ca : Color (after n s G z) S i j)
      (sa : Spaced (after n s G z) S) (fi : i ≠ Z) (fj : j ≠ Z)
      (l : i ≠ q) (r : j ≠ p) (k : i ≠ p ∨ j ≠ q) :=
    insideBasic g st cap un vn ca sa fi fj l r k
  clear un vn
  have bigb : b < A.card := lt_of_le_of_lt (le_max_left ..) big
  have bigd : 2*d < A.card := lt_of_le_of_lt (le_max_right ..) big
  clear big
  obtain ⟨i,j,col⟩ := w.round.color
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < A.card by omega)
  have a : s k = i := (col k hk).2.1
  have b' : s (k+1) = j := (col k hk).2.2
  have hn : k < n := (col k hk).1
  have fi : i ≠ Z := a ▸ g.new2 k (by omega)
  have fj : j ≠ Z := b' ▸ g.new2 (k+1) (by omega)
  have fz := g.diff
  by_cases f : Flip x y i j
  · left
    intro m hm
    have l : s m = i := (col m hm).2.1
    have r : s (m+1) = j := (col m hm).2.2
    exact ⟨(col m hm).1,by rw [l,r]; exact f⟩
  have l := g.left2
  have r := g.right2
  unfold Away at l r
  have sp := w.round.space
  by_cases h : i = y
  · subst h
    by_cases e : j=p
    · subst e; exact .inr (.inl col)
    rcases split_pair g.toRun.step col sp f with ⟨no,_⟩|⟨_,tw⟩
    · exact (no rfl).elim
    exfalso
    apply Nat.not_le_of_gt bigd
    apply divide tw
    intro U V ca sa cb sb
    have := aux ca sa fi fj (by omega) e (by omega)
    have := aux cb sb fz fj (by omega) e (by omega)
    omega
  by_cases k' : j=x
  · subst k'
    by_cases e : i=q
    · subst e; exact .inr (.inr col)
    rcases split_pair g.toRun.step col sp f with ⟨_,tw⟩|⟨no,_⟩
    · exfalso
      apply Nat.not_le_of_gt bigd
      apply divide tw
      intro U V ca sa cb sb
      have := aux ca sa fi fj e (by omega) (by omega)
      have := aux cb sb fi fz e (by omega) (by omega)
      omega
    · exact (no rfl).elim
  obtain ⟨ca,sa⟩ := still g.toRun.step col sp h k' (by unfold Flip at f; omega)
  have := g.tail.cap _ _ _ ca sa
  omega
end BPE.Four
