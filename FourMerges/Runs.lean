import FourMerges.Shared
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

/-- Alternate from the right end of each consecutive run of selected cuts. -/
def alt (A : Cuts) (n : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => ¬(n-k ∈ A ∧ alt A n k)

theorem alternating (lim : ∀ i ∈ A, i<n) :
    ∃ B C : Cuts, B ⊆ A ∧ C ⊆ A ∧ Sparse B ∧ Sparse C ∧
      (∀ i ∈ C, i+1 ∈ A) ∧ B.card+C.card=A.card := by
  classical
  let p := fun i => alt A n (n-i)
  have step (i) (hi : i ∈ A) : p i ↔ ¬(i+1 ∈ A ∧ p (i+1)) := by
    have := lim i hi
    unfold p
    rw [show n-i=n-(i+1)+1 by omega,alt,show n-(n-(i+1))=i+1 by omega]
  refine ⟨A.filter p,A.filter (fun i => ¬p i),filter_subset ..,filter_subset ..,
    ?_,?_,?_,card_filter_add_card_filter_not _⟩
  · intro i hi j hj lt
    by_contra bad
    have : j=i+1 := by omega
    subst j
    obtain ⟨k,l⟩ := mem_filter.mp hi
    exact (step i k).mp l (mem_filter.mp hj)
  · intro i hi j hj lt
    by_contra bad
    have : j=i+1 := by omega
    subst j
    obtain ⟨k,l⟩ := mem_filter.mp hi
    exact l ((step i k).mpr (fun h => (mem_filter.mp hj).2 h.2))
  · intro i hi
    obtain ⟨k,l⟩ := mem_filter.mp hi
    by_contra a
    exact l ((step i k).mpr (fun h => a h.1))

theorem Side.single (g : Side n s G x y z x Z b c d) (co : Color (input n s) A x x)
    (sp : Spaced (input n s) A) : A.card ≤ min G.card (2*b) := by
  have := g.ne
  exact le_min (g.cap _ _ _ co sp) ((regularM g.toFourRun co sp (by unfold Flip; omega)).trans
    (min_le_left ..))

theorem Side.runs (g : Side n s G x y z x Z b c d) (co : Color (input n s) A x x) :
    A.card ≤ min G.card (2*b)+b := by
  obtain ⟨B,C,l,k,bl,ck,next,card⟩ := alternating (A:=A) (n:=n) (fun i hi => (co i hi).1)
  have m := g.single (A:=B) (fun i hi => co _ (l hi)) (fun i hi j hj lt =>
    interval (co _ (l hj)).1 (bl _ hi _ hj lt))
  have no (i) (hi : i ∈ A) : i ∉ G :=
    fun h => g.ne ((co _ hi).2.2.symm.trans (g.chosen i h).2.2)
  have a : C.card ≤ b := by
    apply g.tail.cap _ x x
    · intro i hi
      have prev : ¬(0<i ∧ i-1 ∈ G) := by
        rintro ⟨p,h⟩
        have e : s (i-1+1)=y := (g.chosen _ h).2.2
        rw [Nat.sub_add_cancel p] at e
        exact g.ne ((co _ (k hi)).2.1.symm.trans e)
      exact ⟨⟨(co _ (k hi)).1,no _ (k hi)⟩,(ite_eq_right prev).trans (co _ (k hi)).2.1,
        (ite_eq_right (no _ (next i hi))).trans (co _ (k hi)).2.2⟩
    · intro i hi j hj lt
      exact ⟨i+1,by omega,ck _ hi _ hj lt,(co _ (next i hi)).1,no _ (next i hi)⟩
  omega

theorem Side.selfSpace (g : Side n s G x y z x Z b c d) {e : ℕ} (br : b ≤ r)
    (st : Stack n s r (fun S => Color (input n s) S x x) A e) : Spaced (input n s) A := by
  have reg : ¬Flip x y x x := by have := g.ne; unfold Flip; omega
  induction st with
  | nil => simp [Spaced]
  | add w t sub col big ih =>
    have thin : Sparse _ := fun _ hi _ hj lt => gap ih hi hj lt
    have all := join_thin thin t.round.thin (noRepeat g.toFourRun reg t sub col w.color
      (by omega)) (Subset.refl _)
    have full := (Stack.add w t sub col big).color
    exact fun i hi j hj lt => interval (full j hj).1 (all i hi j hj lt)

theorem Side.selfLimit (g : Side n s G x y z x Z b c d) :
    Limit n s r (fun S => Color (input n s) S x x) ((b-r)+(min G.card (2*b)-r)) := by
  intro A e w
  by_cases h : b ≤ r
  · have := g.single w.color (g.selfSpace h w)
    have := w.mass
    omega
  have := g.runs w.color
  rcases w.count with ⟨_,zero⟩|⟨⟨P,t⟩,l⟩|⟨_,l⟩|l
  · omega
  · have := g.single w.color t.round.space; omega
  · omega
  · omega
end BPE.Four
