import ThreeMerges.Charge
namespace BPE
open Finset
variable {n x y z b c u v : ℕ} {s : ℕ → ℕ} {r A B P : Cuts}

def Dimer (P A : Cuts) := ∀ i ∈ A, ∀ j ∈ P, i+1 ≠ j ∧ j+1 ≠ i
/-- Necessary local properties of a partial merge. P contains earlier erased gaps.
The final disjunction remembers just one extra letter if either operand is compound. -/
structure Round (n : ℕ) (s : ℕ → ℕ) (P A : Cuts) : Prop where
  color : ∃ u v, Color (input n s) A u v
  newcut : ∀ i ∈ A, i ∉ P
  sep : ∀ i ∈ A, ∀ j ∈ A, i < j → ∃ k, i < k ∧ k < j ∧ k ∉ P
  edge : Dimer P A ∨ (∃ t, ∀ i ∈ A, 0 < i ∧ i-1 ∈ P ∧ s (i-1) = t) ∨
                     (∃ t, ∀ i ∈ A, i+1 ∈ P ∧ s (i+2) = t)

theorem Round.space (h : Round n s P A) : Spaced (input n s) A := by
  intro i hi j hj lt
  obtain ⟨u,v,col⟩ := h.color
  obtain ⟨k,l,d,_⟩ := h.sep i hi j hj lt
  exact interval (col j hj).1 (by omega)

theorem Round.thin (h : Round n s P A) : Sparse A := fun _ hi _ hj l => gap h.space hi hj l

theorem Round.third (g : Run n s r x y z b c) (h : Round n s P A) : A.card ≤ r.card := by
  obtain ⟨u,v,col⟩ := h.color
  exact g.cap _ _ _ col h.space

theorem left_case (g : Run n s r x y z b c) (ne : x ≠ y)
    (col : Color (input n s) A u v) (flip : Flip x y u v)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j)
    {t : ℕ} (left : ∀ i ∈ A, 0 < i ∧ s (i-1) = t) :
    A.card ≤ D b c := by
  let I := A.image (fun i => i-1)
  have card : I.card = A.card := by
    apply card_image_iff.mpr
    intro i hi j hj e
    have := (left i hi).1
    have := (left j hj).1
    change i-1=j-1 at e
    omega
  have shift : Color (input n s) I t u := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hn : i < n := (col i hi).1
    have l := left i hi
    refine ⟨show i-1 < n by omega,l.2,?_⟩
    change s (i-1+1) = u
    rw [Nat.sub_add_cancel l.1]
    exact (col i hi).2.1
  have far : ∀ i ∈ I, ∀ j ∈ I, i < j → i+2 < j := by
    intro i hi j hj lt
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    have := (left p hp).1
    have := sep p hp q hq (by omega)
    omega
  by_cases f : Flip x y t u
  · rcases flip with ⟨eu,ev⟩|⟨eu,ev⟩ <;> subst u <;> subst v
    · have te : t = y := by unfold Flip at f; omega
      subst t
      rw [←card]
      apply triple g ne shift far
      right
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      rw [Nat.sub_add_cancel (left p hp).1]
      exact g.forced ne (col p hp).1 (col p hp).2.1 (col p hp).2.2
    · have te : t = x := by unfold Flip at f; omega
      subst t
      apply triple g ne col sep
      left
      intro i hi
      have k : i-1 ∈ I := mem_image_of_mem _ hi
      exact ⟨(left i hi).1,g.forced ne (shift _ k).1 (shift _ k).2.1 (shift _ k).2.2⟩
  · rw [←card]
    exact regular g shift (fun i hi j hj lt => interval (shift j hj).1
      (by have := far i hi j hj lt; omega)) f

theorem right_case (g : Run n s r x y z b c) (ne : x ≠ y)
    (col : Color (input n s) A u v) (flip : Flip x y u v)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j)
    {t : ℕ} (right : ∀ i ∈ A, i+1 < n ∧ s (i+2) = t) :
    A.card ≤ D b c := by
  let I := A.image (fun i => i+1)
  have card : I.card = A.card := card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)
  have shift : Color (input n s) I v t := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact ⟨(right i hi).1,(col i hi).2.2,(right i hi).2⟩
  have far : ∀ i ∈ I, ∀ j ∈ I, i < j → i+2 < j := by
    intro i hi j hj lt
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    have := sep p hp q hq (by omega)
    omega
  by_cases f : Flip x y v t
  · rcases flip with ⟨eu,ev⟩|⟨eu,ev⟩ <;> subst u <;> subst v
    · have te : t = x := by unfold Flip at f; omega
      subst t
      rw [←card]
      apply triple g ne shift far
      left
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact ⟨by omega,g.forced ne (col p hp).1 (col p hp).2.1 (col p hp).2.2⟩
    · have te : t = y := by unfold Flip at f; omega
      subst t
      apply triple g ne col sep
      right
      intro i hi
      have k : i+1 ∈ I := mem_image_of_mem _ hi
      exact g.forced ne (shift _ k).1 (shift _ k).2.1 (shift _ k).2.2
  · rw [←card]
    exact regular g shift (fun i hi j hj lt => interval (shift j hj).1
      (by have := far i hi j hj lt; omega)) f

def Hard (n : ℕ) (s : ℕ → ℕ) (P A : Cuts) (x y : ℕ) :=
    Special s n x y A ∧ (x = y ∨ Dimer P A)

theorem classify (g : Run n s r x y z b c) (h : Round n s P A)
    (valid : ∀ i ∈ P, i < n) (large : D b c < A.card) : Hard n s P A x y := by
  obtain ⟨u,v,col⟩ := h.color
  have f : Flip x y u v := by
    by_contra no
    exact (Nat.not_le_of_gt large) (regular g col h.space no)
  constructor
  · intro i hi
    obtain ⟨l,a,d⟩ := col i hi
    change s i = u at a
    change s (i+1) = v at d
    exact ⟨l,by rw [a,d]; exact f⟩
  · by_cases ne : x = y
    · exact .inl ne
    rcases h.edge with dm|⟨t,e⟩|⟨t,e⟩
    · exact .inr dm
    · exfalso
      apply Nat.not_le_of_gt large
      apply left_case g ne col f _ (t:=t) (fun i hi => ⟨(e i hi).1,(e i hi).2.2⟩)
      intro i hi j hj lt
      obtain ⟨k,a,d,no⟩ := h.sep i hi j hj lt
      by_contra bad
      exact no (by rw [show k = j-1 by omega]; exact (e j hj).2.1)
    · exfalso
      apply Nat.not_le_of_gt large
      apply right_case g ne col f _ (t:=t) (fun i hi => ⟨valid _ (e i hi).1,(e i hi).2⟩)
      intro i hi j hj lt
      obtain ⟨k,a,d,no⟩ := h.sep i hi j hj lt
      by_contra bad
      exact no (by rw [show k = i+1 by omega]; exact (e i hi).1)
end BPE
