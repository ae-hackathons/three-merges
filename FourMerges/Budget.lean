import FourMerges.Edges
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem specialBudget (g : FourRun n s G x y z u v Z b c d) {L : ℕ}
    (pay : Pay n s G x y z b c L) (lt : r<L) :
    Limit n s r (Special s n x y) (max ((G.card-r)+(L-r)) (2*G.card-3*r)) := by
  intro A e w
  have a := twice g w.special
  cases w with
  | nil => simp
  | @add U V P i old t sub tag big =>
    rw [sumcard t sub] at a
    have cap := t.round.third g.toRun
    have m := old.special
    cases old with
    | nil => omega
    | @add E W Q j earlier tile inc co high =>
      rw [sumcard tile inc] at a
      have cap' := tile.round.third g.toRun
      rcases earlier.count with ⟨zero,h⟩|⟨_,l⟩|⟨_,l⟩|l
      · rw [zero,empty_union] at sub
        by_cases h1 : L<E.card
        · by_cases h2 : L<U.card
          · have two := Stack.add (Stack.nil (R:=L) (f:=Special s n x y)) tile (empty_subset _) co h1
            rw [empty_union] at two
            have := Stack.first pay le_rfl (Stack.add two t sub tag h2)
            omega
          omega
        omega
      · omega
      · omega
      · omega

theorem Turn.selfBound (g : Turn n s G x y z Z b c d) (br : b ≤ r)
    (reg : ¬Flip x y i i) (m : ℕ)
    (cost : ∀ {S : Cuts}, Color (input n s) S i i → Spaced (input n s) S → S.card ≤ m) :
    Limit n s r (fun S => Color (input n s) S i i) (min G.card m-r) := by
  intro S e w
  have sep : Spaced (input n s) S := by
    induction w with
    | nil => simp [Spaced]
    | add w t sub col big ih =>
      have thin : Sparse _ := fun _ hi _ hj lt => gap ih hi hj lt
      have all := join_thin thin t.round.thin (noRepeat g.toFourRun reg t sub col w.color
        (by omega)) (Subset.refl _)
      have full := (Stack.add w t sub col big).color
      exact fun i hi j hj lt => interval (full j hj).1 (all i hi j hj lt)
  have := g.cap _ _ _ w.color sep
  have := cost w.color sep
  have := w.mass
  omega

theorem Turn.allSort (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (big : peak G.card b c d < A.card) : Special s n x y A := by
  have l := a.round.third g.toRun
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have xf := g.xf
  have yf := g.yf
  have mono := g.mono
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨p,q,co⟩ := a.round.color
  have hn : i < n := (co i hi).1
  have e : s i=p := (co i hi).2.1
  have f : s (i+1)=q := (co i hi).2.2
  have pf : p≠Z := e ▸ g.new2 _ (by omega)
  have qf : q≠Z := f ▸ g.new2 _ (by omega)
  have pz : p≠z := e ▸ g.fresh _ (by omega)
  have qz : q≠z := f ▸ g.fresh _ (by omega)
  clear e f
  by_cases m : Flip x y p q
  · exact specialOf co m
  exfalso
  have sp := a.round.space
  have s1 := regularM g.toFourRun co sp m
  have b' : 2*D c d < A.card := by unfold peak at big; unfold M at s1; omega
  apply Nat.not_le_of_gt b'
  have h := m
  unfold Flip at h
  by_cases e : p=x ∧ q=x
  · obtain ⟨rfl,rfl⟩ := e
    exact (g.aa st cap co sp).trans ((min_le_left ..).trans (min_le_right ..))
  by_cases f : p=y ∧ q=y
  · obtain ⟨rfl,rfl⟩ := f
    exact (g.bb st cap co sp).trans ((min_le_left ..).trans (min_le_right ..))
  by_cases k : p≠y ∧ q≠x
  · obtain ⟨col,sep⟩ := still g.toRun.step co sp k.1 k.2 (by omega)
    have := good g.step2 g.last col sep (by unfold Flip;omega) ⟨pf,qf⟩
    omega
  rcases split_pair g.toRun.step co sp m with ⟨no,tw⟩|⟨no,tw⟩
  · have := skipTwin g.step2 g.last ⟨.inl rfl,.inr qz⟩ tw (by omega) (by omega)
    omega
  · have := skipTwin g.step2 g.last ⟨.inr rfl,.inl pz⟩ tw (by omega) (by omega)
    omega
end BPE.Four
