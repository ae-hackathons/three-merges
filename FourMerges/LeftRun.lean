import FourMerges.LastLetter
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem Priority.matchLimit (g : Priority n s G x z q Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) (cr : c ≤ r) :
    Limit n s r (Match n s x z q Z u)
      (max (min G.card (b+c)-r) (b+(c+D c d)-2*r)) := by
  intro A e w
  have a : ∀ i ∈ A, Form n s x z q Z u i := by
    induction w with
    | nil => simp
    | add _ _ _ tag _ ih =>
      intro i hi
      rcases mem_union.mp hi with m|m
      · exact ih _ m
      rcases tag with co|⟨k,l,r,s,co⟩
      · exact ⟨(co _ m).1,.inl (co _ m).2⟩
      · exact ⟨(co _ m).1,.inr ⟨k,l,r,s,(co _ m).2⟩⟩
  have gap : CrossFree s x q A := by
    clear a
    induction w with
    | nil => simp [CrossFree]
    | add _ t sub _ big ih => exact g.extend t ih sub (by omega)
  have sparse : Sparse A := by
    intro i hi j hj lt
    by_contra bad
    have : j=i+1 := by omega
    subst j
    have e := (a _ hi).2
    have f := (a _ hj).2
    have := g.ext.1
    apply gap _ hi hj
    change s i=q ∧ s (i+1)=x ∧ s (i+1+1)≠x ∧ s (i+1+1)≠q
    omega
  have total := g.matchCost a sparse
  cases w with
  | nil => omega
  | add w t sub tag big =>
    rw [sumcard t sub] at total
    rcases w.count with ⟨eq,zero⟩|⟨_,l⟩|⟨_,l⟩|l
    · have := g.single st cap tag t.round.space;omega
    · omega
    · omega
    · omega

theorem runCost {a U : ℕ} (bc : c≤b) (big : U≤4*a)
    (est : let R:=S3 b c d
           U≤4*R+((a-R)+((min a (2*b)-R)+max (min a (b+c)-R) (b+(c+D c d)-2*R)))) :
    9*U≤16*(a+b+c+d) := by
  dsimp only [S3,D] at est
  by_cases e : a≤b+c <;> by_cases f : b+c≤c+2*d <;> omega

theorem self_then_right (tr : Trace n s G H J K x x z q x Z u v o i j w t)
    (ext : Away x x z q) (xf : x ≠ Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g : Priority n s G x z q Z H.card J.card K.card := ⟨bundle tr,ext,xf,tr.second,rfl⟩
  let R := S3 H.card J.card K.card
  have mono := g.mono
  have le : D J.card K.card ≤ R := by unfold R S3 D; omega
  have cr : J.card≤R := by unfold R S3;omega
  have first : Limit n s R (Special s n x x) (G.card-R) := fun w => Stack.first g.pay le w
  have xq {S : Cuts} (co : Color (input n s) S x q) : S.card ≤ min G.card (2*H.card) := by
    have := ext.1
    have sp := sepcol co ext.1.symm
    exact le_min (g.cap _ _ _ co sp) ((regularM g.toFourRun co sp
      (by unfold Flip;omega)).trans (min_le_left ..))
  apply runCost mono
  · have := t1.round.third g.toRun
    have := t2.round.third g.toRun
    have := t3.round.third g.toRun
    have := t4.round.third g.toRun
    omega
  exact total (splitLimit first (splitLimit (colorLimit xq)
    (g.matchLimit tr.third.step tr.fourth.best cr)))
    (fun w h => g.sort tr.third.step tr.fourth.best w h) t1 t2 t3 t4
end BPE.Four
