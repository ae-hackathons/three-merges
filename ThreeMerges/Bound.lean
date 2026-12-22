import ThreeMerges.Rounds
namespace BPE
open Finset
variable {n x y z b c : ℕ} {s : ℕ → ℕ} {r A B C P Q : Cuts}

theorem two_short (f : Round n s P A) (h : Round n s Q B) (sub : A ⊆ Q) :
    Short (A ∪ B) := by
  intro k h0 h1 h2 h3
  have dich (i) (hi : i ∈ A ∪ B) (hj : i+1 ∈ A ∪ B) :
      (i ∈ A ∧ i+1 ∈ B) ∨ (i ∈ B ∧ i+1 ∈ A) := by
    rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj with l|l
    · exact (lt_irrefl _ (f.thin _ m _ l (by omega))).elim
    · exact .inl ⟨m,l⟩
    · exact .inr ⟨m,l⟩
    · exact (lt_irrefl _ (h.thin _ m _ l (by omega))).elim
  have no (i) (a : i ∈ B) (d : i+1 ∈ A) (e : i+2 ∈ B) : False := by
    obtain ⟨j,l,r,miss⟩ := h.sep i a _ e (by omega)
    exact miss (by rw [show j = i+1 by omega]; exact sub d)
  rcases dich k h0 h1 with ⟨_,w⟩|⟨w,v⟩
  · rcases dich (k+1) h1 h2 with ⟨bad,_⟩|⟨_,a⟩
    · exact h.newcut _ w (sub bad)
    rcases dich (k+2) h2 h3 with ⟨_,d⟩|⟨bad,_⟩
    · exact no _ w a d
    · exact h.newcut _ bad (sub a)
  · rcases dich (k+1) h1 h2 with ⟨_,d⟩|⟨bad,_⟩
    · exact no _ w v d
    · exact h.newcut _ bad (sub v)

theorem combine {A B : Cuts} (f : Special s n x y A) (h : Special s n x y B) :
    Special s n x y (A ∪ B) := by
  intro i hi
  exact (mem_union.mp hi).elim (f i) (h i)

theorem join_thin (a : Sparse A) (d : Sparse B) (e : Dimer Q B) (sub : A ⊆ Q) :
    Sparse (A ∪ B) := by
  intro i hi j hj lt
  rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj with l|l
  · exact a i m j l lt
  · have := (e j l i (sub m)).2; omega
  · have := (e i m j (sub l)).1; omega
  · exact d i m j l lt

theorem pair_bound (g : Run n s r x y z b c)
    (f : Round n s P A) (h : Round n s Q B) (sub : A ⊆ Q)
    (ha : Hard n s P A x y) (hb : Hard n s Q B x y) :
    A.card + B.card ≤ r.card + D b c := by
  rw [← card_union_of_disjoint (show Disjoint A B from
    disjoint_left.mpr (fun i m l => h.newcut i l (sub m)))]
  apply charge g (combine ha.1 hb.1)
  by_cases ne : x = y
  · exact .inl ⟨ne,two_short f h sub⟩
  · exact .inr ⟨ne,join_thin f.thin h.thin (hb.2.resolve_left ne) sub⟩

structure Plan (n : ℕ) (s : ℕ → ℕ) (A B C : Cuts) : Prop where
  fst : Round n s ∅ A
  snd : Round n s A B
  last : Round n s (A ∪ B) C

theorem cases_bound (g : Run n s r x y z b c) (w : Plan n s A B C) :
    A.card + B.card + C.card ≤ r.card + 2 * D b c := by
  obtain ⟨f,h,k⟩ := w
  have aa := f.third g
  have bb := h.third g
  have cc := k.third g
  have va : ∀ i ∈ A, i < n := by
    obtain ⟨_,_,col⟩ := f.color; exact fun i hi => (col i hi).1
  have vb : ∀ i ∈ B, i < n := by
    obtain ⟨_,_,col⟩ := h.color; exact fun i hi => (col i hi).1
  have ab : A ⊆ A ∪ B := subset_union_left
  have bc : B ⊆ A ∪ B := subset_union_right
  have l := classify g f (by simp)
  have m := classify g h va
  have e := classify g k (fun i hi => (mem_union.mp hi).elim (va i) (vb i))
  by_cases a : D b c < A.card
  · by_cases d : D b c < B.card
    · by_cases t : D b c < C.card
      · have sp := combine (combine (l a).1 (m d).1) (e t).1
        have u : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
          rw [card_union_of_disjoint (show Disjoint (A ∪ B) C from
            disjoint_left.mpr (fun i p q => k.newcut i q p)),
            card_union_of_disjoint (show Disjoint A B from
            disjoint_left.mpr (fun i p q => h.newcut i q p))]
        rw [← u]
        by_cases eq : x = y
        · subst y; exact all_self g sp
        · have sm := join_thin f.thin h.thin ((m d).2.resolve_left eq) (Subset.refl _)
          have sm' := join_thin sm k.thin ((e t).2.resolve_left eq) (Subset.refl _)
          have := charge g sp (.inr ⟨eq,sm'⟩)
          omega
      · have := pair_bound g f h (Subset.refl _) (l a) (m d); omega
    · by_cases t : D b c < C.card
      · have := pair_bound g f k ab (l a) (e t); omega
      · omega
  · by_cases d : D b c < B.card
    · by_cases t : D b c < C.card
      · have := pair_bound g h k bc (m d) (e t); omega
      · omega
    · omega

/-- The exact three-merge guarantee, in the original-gap representation. -/
theorem seven_twelfths (g : Run n s r x y z b c) (w : Plan n s A B C) :
    7 * (A.card + B.card + C.card) ≤ 12 * (r.card + b + c) := by
  have u := cases_bound g w
  have a := w.fst.third g
  have d := w.snd.third g
  have t := w.last.third g
  unfold D at u
  omega

end BPE
