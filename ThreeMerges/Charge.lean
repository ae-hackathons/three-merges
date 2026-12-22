import ThreeMerges.First
namespace BPE
open Finset
variable {n x y z b c : ℕ} {s : ℕ → ℕ} {r A B : Cuts}

def Special (s : ℕ → ℕ) (n x y : ℕ) (A : Cuts) :=
  ∀ i ∈ A, i < n ∧ Flip x y (s i) (s (i+1))
def Sparse (A : Cuts) := ∀ i ∈ A, ∀ j ∈ A, i < j → i+1 < j
def Short (A : Cuts) := ∀ k, k ∈ A → k+1 ∈ A → k+2 ∈ A → k+3 ∈ A → False
def Prev (r : Cuts) (i : ℕ) := 0 < i ∧ i-1 ∈ r

/-- Pay for a selected first cut, or, if it is unused, the following cut. -/
theorem pay {d : ℕ}
    (bound : ∀ E : Cuts, (∀ i ∈ E, i ∈ A ∧ i ∉ r ∧ (Prev r i → i-1 ∈ A)) →
     E.card ≤ d) : A.card ≤ r.card + d := by
  classical
  let p := fun i => Prev r i ∧ i-1 ∉ A
  let P := (A \ r).filter p
  have h (i) (hi : i ∈ P) : 0 < i ∧ i-1 ∈ r \ A := by
    obtain ⟨_,⟨pos,m⟩,a⟩ := mem_filter.mp hi
    exact ⟨pos,mem_sdiff.mpr ⟨m,a⟩⟩
  have k : P.card ≤ (r \ A).card := by
    apply card_le_card_of_injOn (fun i => i-1) (fun i hi => (h i hi).2)
    intro i hi j hj e
    have := (h i hi).1
    have := (h j hj).1
    change i-1 = j-1 at e
    omega
  have small := bound ((A \ r).filter (fun i => ¬p i)) (by
    intro i hi
    obtain ⟨t,no⟩ := mem_filter.mp hi
    exact ⟨(mem_sdiff.mp t).1,(mem_sdiff.mp t).2,fun m => by
      by_contra a; exact no ⟨m,a⟩⟩)
  have f := card_filter_add_card_filter_not (s:=A \ r) p
  have u := card_sdiff_add_card_inter r A
  rw [inter_comm] at u
  have v := card_sdiff_add_card_inter A r
  unfold P at k
  omega

theorem charge (g : Run n s r x y z b c) (h : Special s n x y A)
    (kind : (x = y ∧ Short A) ∨ (x ≠ y ∧ Sparse A)) :
    A.card ≤ r.card + D b c := by
  apply pay
  intro E he
  have rev (i) (hi : i ∈ E) : s i = y ∧ s (i+1) = x := by
    obtain ⟨m,no,_⟩ := he i hi
    rcases (h i m).2 with a|a
    · by_cases ne : x = y
      · exact ⟨a.1.trans ne,a.2.trans ne.symm⟩
      exact (no (g.forced ne (h i m).1 a.1 a.2)).elim
    · exact a
  have common (i) (hi : i ∈ E) : (after n s r z).live i ∧
      ((after n s r z).R i = x ∨ (after n s r z).R i = z) := by
    refine ⟨⟨(h i (he i hi).1).1,(he i hi).2.1⟩,?_⟩
    simp only [after,(rev i hi).2]
    split <;> simp
  rcases kind with ⟨eq,short⟩|⟨ne,thin⟩
  · have pr (i) (hi : i ∈ E) : Prev r i ∧ i-1 ∈ A := by
      obtain ⟨m,no,e⟩ := he i hi
      have t := rev i hi
      have p := (g.scan i (h i m).1 (t.1.trans eq.symm) (t.2.trans eq)).resolve_left no
      exact ⟨p,e p⟩
    apply twin_bound (u:=z) (v:=x) (p:=z) (q:=z) g.tail ⟨.inl rfl,.inr g.fx⟩
    constructor
    · intro i hi
      have l : (after n s r z).L i = z := ite_eq_left (pr i hi).1
      exact ⟨(common i hi).1,Or.imp (fun t => ⟨l,t⟩) (fun t => ⟨l,t⟩) (common i hi).2⟩
    · intro i hi j hj lt _ _
      obtain ⟨⟨a,b'⟩,d⟩ := pr i hi
      obtain ⟨⟨_,e⟩,f⟩ := pr j hj
      have l := gap g.sep b' e (by omega)
      apply apart g (common j hj).1.1
      by_contra contra
      apply short (i-1) d
      · convert (he i hi).1 using 1; omega
      · convert f using 1; omega
      · convert (he j hj).1 using 1; omega
  · have pr (i) (hi : i ∈ E) : ¬Prev r i := by
      intro t
      have := thin _ ((he i hi).2.2 t) i (he i hi).1 (by have := t.1; omega)
      omega
    apply twin_bound (u:=y) (v:=x) (p:=y) (q:=z) g.tail ⟨.inl rfl,.inr g.fx⟩
    constructor
    · intro i hi
      have l : (after n s r z).L i = y := (ite_eq_right (pr i hi)).trans (rev i hi).1
      exact ⟨(common i hi).1,Or.imp (fun t => ⟨l,t⟩) (fun t => ⟨l,t⟩) (common i hi).2⟩
    · intro i hi j hj lt _ _
      have t := thin _ (he i hi).1 _ (he j hj).1 lt
      exact ⟨j-1,by omega,by omega,by have := (common j hj).1.1; omega,
        fun m => pr j hj ⟨by omega,m⟩⟩

theorem all_self (g : Run n s r x x z b c) (h : Special s n x x A) :
    A.card ≤ r.card + 2 * D b c := by
  apply pay
  intro E he
  have pr (i) (hi : i ∈ E) : Prev r i ∧ s (i+1) = x := by
    obtain ⟨m,no,_⟩ := he i hi
    obtain ⟨l,t⟩ := h i m
    have e : s i = x ∧ s (i+1) = x := t.elim id id
    exact ⟨(g.scan i l e.1 e.2).resolve_left no,e.2⟩
  have bound (S : Cuts) (sub : S ⊆ E)
      (mod : ∀ i ∈ S, ∀ j ∈ S, i % 4 < 2 ↔ j % 4 < 2) : S.card ≤ D b c := by
    apply twin_bound (u:=z) (v:=x) (p:=z) (q:=z) g.tail ⟨.inl rfl,.inr g.fx⟩
    constructor
    · intro i hi
      obtain ⟨m,no,_⟩ := he i (sub hi)
      obtain ⟨l,t⟩ := pr i (sub hi)
      refine ⟨⟨(h i m).1,no⟩,?_⟩
      unfold Prev at l
      simp only [At,after,ite_eq_left l,t]
      split <;> simp
    · intro i hi j hj lt _ _
      obtain ⟨a,d⟩ := (pr i (sub hi)).1
      have e := (pr j (sub hj)).1.2
      have := gap g.sep d e (by omega)
      have := mod i hi j hj
      apply apart g (h j (he j (sub hj)).1).1
      omega
  have a := bound (E.filter (fun i => i%4 < 2)) (filter_subset ..)
    (fun i hi j hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have d := bound (E.filter (fun i => ¬ i%4 < 2)) (filter_subset ..)
    (fun i hi j hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have := card_filter_add_card_filter_not (s:=E) (fun i => i%4 < 2)
  omega
end BPE
