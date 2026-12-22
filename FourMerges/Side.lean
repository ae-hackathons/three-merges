import FourMerges.Strong
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def L3 (b c d : ℕ) := min (b+c) (c+D c d)

structure Side (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x y z q Z b c d : ℕ)
    extends FourRun n s G x y z x q Z b c d where
  ne : x ≠ y
  ext : q ≠ y ∧ q ≠ z
  xf : x ≠ Z

theorem Side.fan (g : Side n s G x y z q Z b c d) (rq : r ≠ q)
    (tw : Twin (after n s G z) A r x r z) :
    A.card ≤ L3 b c d := by
  have fx := g.fx
  have eq := g.ext
  apply divide tw
  intro U V ca sa cb sb
  have h := g.tail.cap _ _ _ ca sa
  obtain ⟨k,m⟩ := still g.step2 cb sb rq fx.symm (by omega)
  have := g.last.cap _ _ _ k m
  rcases split_pair g.step2 ca sa (by unfold Flip; omega) with ⟨_,p⟩|⟨e,_⟩
  · have := twin_bound g.last ⟨.inl rfl,.inr g.xf⟩ p
    unfold L3; omega
  · exact (e rfl).elim

theorem Side.pay (g : Side n s G x y z q Z b c d) : Pay n s G x y z b c (L3 b c d) := by
  refine ⟨g.toRun,?_⟩
  intro a l m k S f ha hl hm hk orient tw
  have fx := g.fx
  have eq := g.ext
  have h : D c d ≤ L3 b c d := by have := g.mono; unfold L3 D; omega
  by_cases e : l=z ∧ k=z
  · exact (skipTwin g.step2 g.last f tw (by omega) (by omega)).trans h
  have same : m=a := by unfold Fork at f; omega
  subst m
  rcases (show (l=x ∧ k=z) ∨ (l=z ∧ k=x) by unfold Fork at f; omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g.fan (by omega) tw
  · exact g.fan (by omega) ⟨fun i hi => ⟨(tw.1 i hi).1,(tw.1 i hi).2.symm⟩,tw.2⟩

theorem Side.sort (g : Side n s G x y z q Z b c d) (a : Tile n s P A)
    (big : D c d < A.card) :
    Special s n x y A ∨ Color (input n s) A x q ∨ Color (input n s) A q x ∨
    ∃ r, r ≠ y ∧ r ≠ q ∧ r ≠ z ∧ r ≠ Z ∧ Color (input n s) A r x ∧
      Twin (after n s G z) A r x r z := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨l,k,col⟩ := a.round.color
  have hn : i < n := (col i hi).1
  have e : s i = l := (col i hi).2.1
  have j : s (i+1) = k := (col i hi).2.2
  have lz : l ≠ z := e ▸ g.fresh _ (by omega)
  have lf : l ≠ Z := e ▸ g.new2 _ (by omega)
  have kf : k ≠ Z := j ▸ g.new2 _ (by omega)
  clear e j
  have eq := g.ext
  by_cases f : Flip x y l k
  · exact .inl (specialOf col f)
  by_cases h : k=x
  · subst k
    by_cases u : l=q
    · subst l; exact .inr (.inr (.inl col))
    rcases split_pair g.toRun.step col a.round.space f with ⟨m,tw⟩|⟨m,_⟩
    · exact .inr (.inr (.inr ⟨_,m,u,lz,lf,col,tw⟩))
    · exact (m rfl).elim
  by_cases h' : l=y
  · subst l
    have := g.ne
    rcases split_pair g.toRun.step col a.round.space f with ⟨m,_⟩|⟨_,tw⟩
    · exact (m rfl).elim
    have := g.fx
    exact (Nat.not_le_of_gt big (skipTwin g.step2 g.last ⟨.inr rfl,.inl g.fy⟩ tw
      (by omega) (by omega))).elim
  by_cases a' : l=x ∧ k=q
  · obtain ⟨rfl,rfl⟩ := a'
    exact .inr (.inl col)
  obtain ⟨ca,sa⟩ := still g.toRun.step col a.round.space h' h (by unfold Flip at f; omega)
  exact (Nat.not_le_of_gt big (good g.step2 g.last ca sa (by unfold Flip; omega) ⟨lf,kf⟩)).elim

theorem Side.narrow (g : Side n s G x y z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (rq : r ≠ q) (rz : r ≠ z) (rf : r ≠ Z)
    (tw : Twin (after n s G z) A r x r z)
    (big : c+2*d < A.card) : r = (if v=z ∨ v=Z then x else v) := by
  have fx := g.fx
  have xf := g.xf
  have zf := g.diff
  have eq := g.ext
  by_contra bad
  apply Nat.not_le_of_gt big
  apply divide tw
  intro U V ca sa cb sb
  obtain ⟨k,m⟩ := still g.step2 cb sb rq fx.symm (by omega)
  rcases split_pair g.step2 ca sa (by unfold Flip; omega) with ⟨_,p⟩|⟨e,_⟩
  · suffices U.card ≤ c+2*d-V.card ∧ V.card ≤ c+2*d by omega
    have hv := g.last.cap _ _ _ k m
    refine ⟨?_,by omega⟩
    apply divide p
    intro L R l sl h sh
    have cv := g.last.cap _ _ _ l sl
    have ch := g.last.cap _ _ _ h sh
    have rv : r ≠ v := by split at bad <;> omega
    have narrow {S : Cuts} {a : ℕ} (co : Color g.w S r a) (sp : Spaced g.w S)
        (b' : d < S.card) : a=u ∨ (r=u ∧ a=v) := by
      by_contra no
      have := stillBound st cap co sp rv (by omega) (by omega)
      omega
    by_cases a : d < L.card
    · have := narrow l sl a
      by_cases e : d < R.card
      · have := narrow h sh e; split at bad <;> omega
      by_cases e' : d < V.card
      · have := narrow k m e'; split at bad <;> omega
      omega
    by_cases e : d < R.card
    · have := narrow h sh e
      by_cases e' : d < V.card
      · have := narrow k m e'; split at bad <;> omega
      omega
    omega
  · exact (e rfl).elim
end BPE.Four
