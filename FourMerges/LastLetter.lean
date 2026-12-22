import FourMerges.Match
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def S3 (b c d : ℕ) := min (b+c) (c+2*d)

theorem Priority.row (g : Priority n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (rx : r≠x) (rz : r≠z) (rq : r≠q) (rf : r≠Z)
    (tw : Twin (after n s G z) A x r z r) :
    A.card ≤ b+c ∧ (r≠u → A.card ≤ c+2*d) := by
  have fx := g.fx
  have xf := g.xf
  have zf := g.diff
  have ex := g.ext
  unfold Away at ex
  constructor
  · apply divide tw
    intro U V a k l m
    exact Nat.add_le_add (g.tail.cap _ _ _ a k) (stillBound g.step2 g.last.cap l m (by omega) rq (by omega))
  intro ru
  apply divide tw
  intro U V a k l m
  obtain ⟨z',sp⟩ := still g.step2 l m (by omega) rq (by omega)
  have base := g.last.cap _ _ _ z' sp
  rcases split_pair g.step2 a k (by unfold Flip; omega) with ⟨e,_⟩|⟨_,p⟩
  · exact (e rfl).elim
  suffices U.card ≤ c+2*d-V.card by omega
  apply divide p
  intro L R ca sa cb sb
  have := g.last.cap _ _ _ ca sa
  have := g.last.cap _ _ _ cb sb
  have cost {S : Cuts} {i} (_h : i=x ∨ i=z ∨ i=Z) (co : Color g.w S i r)
      (sep : Spaced g.w S) (e : d<S.card) : i=v ∨ (i=u ∧ r=v) := by
    by_contra no
    have := stillBound st cap co sep (by omega) ru (by omega); omega
  by_cases e : d<L.card
  · have := cost (.inl rfl) ca sa e
    by_cases f : d<R.card
    · have := cost (.inr (.inr rfl)) cb sb f;omega
    by_cases j : d<V.card
    · have := cost (.inr (.inl rfl)) z' sp j;omega
    omega
  by_cases f : d<R.card
  · have := cost (.inr (.inr rfl)) cb sb f
    by_cases j : d<V.card
    · have := cost (.inr (.inl rfl)) z' sp j;omega
    omega
  omega

theorem Priority.single (g : Priority n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (co : Match n s x z q Z u A) (sp : Spaced (input n s) A) : A.card ≤ min G.card (b+c) := by
  have ex := g.ext
  have fx := g.fx
  unfold Away at ex
  rcases co with a|⟨rx,rz,rq,rf,a⟩
  · refine le_min (g.cap _ _ _ a sp) ?_
    rcases split_pair g.toRun.step a sp (by unfold Flip; omega) with ⟨_,tw⟩|⟨no,_⟩
    · apply divide tw
      intro U V ca sa cb sb
      exact Nat.add_le_add (g.tail.cap _ _ _ ca sa)
        (stillBound g.step2 g.last.cap cb sb (by omega) (by omega) (by omega))
    exact (no rfl).elim
  refine le_min (g.cap _ _ _ a sp) ?_
  rcases split_pair g.toRun.step a sp (by unfold Flip; omega) with ⟨no,_⟩|⟨_,tw⟩
  · exact (no rfl).elim
  exact (g.row st cap rx rz rq rf tw).1

theorem Priority.sort (g : Priority n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (h : S3 b c d < A.card) :
    Special s n x x A ∨ Color (input n s) A x q ∨ Match n s x z q Z u A := by
  obtain ⟨l,k,col⟩ := a.round.color
  have ex := g.ext
  have fx := g.fx
  have mono := g.mono
  unfold Away at ex
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have hn : i < n := (col i hi).1
  have e : s i=l := (col i hi).2.1
  have f : s (i+1)=k := (col i hi).2.2
  have lz : l≠z := e ▸ g.fresh _ (by omega)
  have kz : k≠z := f ▸ g.fresh _ (by omega)
  have lf : l≠Z := e ▸ g.new2 _ (by omega)
  have kf : k≠Z := f ▸ g.new2 _ (by omega)
  clear e f
  by_cases m : Flip x x l k
  · exact .inl (specialOf col m)
  by_cases j : l=x ∧ k=q
  · obtain ⟨rfl,rfl⟩ := j; exact .inr (.inl col)
  by_cases j' : l=q ∧ k=x
  · obtain ⟨rfl,rfl⟩ := j'; exact .inr (.inr (.inl col))
  have le : D c d ≤ S3 b c d := by unfold D S3;omega
  have g' := m
  unfold Flip at g'
  by_cases left : l=x
  · subst l
    rcases split_pair g.toRun.step col a.round.space m with ⟨no,_⟩|⟨_,tw⟩
    · exact (no rfl).elim
    have kx : k≠x := by omega
    have kq : k≠q := by omega
    have eq : k=u := by
      by_contra f
      have rw := g.row st cap kx kz kq kf tw
      exact Nat.not_le_of_gt h (le_min rw.1 (rw.2 f))
    subst k
    exact .inr (.inr (.inr ⟨kx,kz,kq,kf,col⟩))
  exfalso
  apply Nat.not_le_of_gt (le.trans_lt h)
  by_cases right : k=x
  · rcases split_pair g.toRun.step col a.round.space m with ⟨_,tw⟩|⟨no,_⟩
    · exact skipTwin g.step2 g.last ⟨.inl rfl,.inr kz⟩ tw (by omega) (by omega)
    · exact (no right).elim
  obtain ⟨co,sp⟩ := still g.toRun.step col a.round.space left right (by omega)
  exact good g.step2 g.last co sp (by unfold Flip;omega) ⟨lf,kf⟩
end BPE.Four
