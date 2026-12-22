import FourMerges.Join
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def floorC (q y Z u v c d : ℕ) :=
  min (D c d) (if (u=y ∨ u=Z) ∧ (v=q ∨ v=Z) then c+d else D c d)

theorem Chain.pass (g : Chain n s G x y z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) {l k : ℕ}
    (tw : Twin (after n s G z) A i j l k) (f : Fork i j l k)
    (safe : i≠q ∧ j≠y ∧ (i≠y ∨ j≠q))
    (safe' : l≠q ∧ k≠y ∧ (l≠y ∨ k≠q))
    (inner : (u=y ∨ u=Z) ∧ (v=q ∨ v=Z) → i≠v ∧ j≠u ∧ (i≠u ∨ j≠v)) :
    A.card ≤ floorC q y Z u v c d := by
  have a := skipTwin g.step2 g.last f tw safe safe'
  refine le_min a ?_
  split
  · apply divide tw
    intro L R l sl r sr
    obtain ⟨co,sp⟩ := still g.step2 l sl safe.1 safe.2.1 safe.2.2
    obtain ⟨e,h⟩ := still g.step2 r sr safe'.1 safe'.2.1 safe'.2.2
    obtain ⟨a,b',c'⟩ := inner (by assumption)
    exact (Nat.add_le_add (stillBound st cap co sp a b' c') (g.last.cap _ _ _ e h)).trans
      (by omega)
  exact a

theorem Chain.pay (g : Chain n s G x y z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) : Pay n s G x y z b c (floorC q y Z u v c d) := by
  have ex := g.ext
  unfold Away at ex
  have ne := g.ne
  have yf := g.yf
  have xf := g.xf
  have zf := g.diff
  have fy := g.fy
  refine ⟨g.toRun,?_⟩
  intro i j l k S f a b c d _ tw
  exact g.pass st cap tw f (by omega) (by omega) (by omega)

def KindsC (n : ℕ) (s : ℕ → ℕ) (x y q : ℕ) (A : Cuts) :=
  Special s n x y A ∨ Color (input n s) A q y ∨ Color (input n s) A q x ∨ Both n s y q A

set_option maxHeartbeats 480000 in
theorem Chain.sort (g : Chain n s G x y z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (high : min b (D c d) < A.card) (h : floorC q y Z u v c d < A.card) : KindsC n s x y q A := by
  obtain ⟨l,k,col⟩ := a.round.color
  have ex := g.ext
  unfold Away at ex
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have zf := g.diff
  have xf := g.xf
  have yf := g.yf
  obtain ⟨a',ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have hn : a' < n := (col a' ha).1
  have eq : s a'=l := (col a' ha).2.1
  have eq' : s (a'+1)=k := (col a' ha).2.2
  have lz : l≠z := eq ▸ g.fresh _ (by omega)
  have kz : k≠z := eq' ▸ g.fresh _ (by omega)
  have lf : l≠Z := eq ▸ g.new2 _ (by omega)
  have kf : k≠Z := eq' ▸ g.new2 _ (by omega)
  clear eq eq'
  by_cases m : Flip x y l k
  · exact .inl (specialOf col m)
  by_cases j : l=q ∧ k=y
  · obtain ⟨rfl,rfl⟩ := j; exact .inr (.inl col)
  by_cases j' : l=q ∧ k=x
  · obtain ⟨rfl,rfl⟩ := j'; exact .inr (.inr (.inl col))
  by_cases e : l=y ∧ k=y
  · obtain ⟨rfl,rfl⟩ := e; exact .inr (.inr (.inr (.inl col)))
  by_cases e' : l=y ∧ k=q
  · obtain ⟨rfl,rfl⟩ := e'; exact .inr (.inr (.inr (.inr col)))
  exfalso
  have f := m
  unfold Flip at f
  by_cases p : l≠y ∧ k≠x
  · obtain ⟨co,sp⟩ := still g.toRun.step col a.round.space p.1 p.2 (by omega)
    exact Nat.not_le_of_gt high (le_min (g.tail.cap _ _ _ co sp)
      (good g.step2 g.last co sp (by unfold Flip; omega) ⟨lf,kf⟩))
  apply Nat.not_le_of_gt h
  clear h high
  rcases split_pair g.toRun.step col a.round.space m with ⟨no,tw⟩|⟨no,tw⟩
  · exact g.pass st cap tw ⟨.inl rfl,.inr kz⟩ (by omega) (by omega) (by omega)
  · exact g.pass st cap tw ⟨.inr rfl,.inl lz⟩ (by omega) (by omega) (by omega)
end BPE.Four
