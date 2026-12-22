import ThreeMerges.Core
namespace BPE
open Finset
def input (n : ℕ) (s : ℕ → ℕ) : Row := ⟨(· < n),s,fun i => s (i+1)⟩
def after (n : ℕ) (s : ℕ → ℕ) (r : Cuts) (z : ℕ) : Row :=
  ⟨fun i => i < n ∧ i ∉ r,fun i => if 0 < i ∧ i-1 ∈ r then z else s i,
   fun i => if i+1 ∈ r then z else s (i+1)⟩

variable {n x y z b c : ℕ} {s : ℕ → ℕ} {r A B : Cuts}
structure Run (n : ℕ) (s : ℕ → ℕ) (r : Cuts) (x y z b c : ℕ) : Prop where
  cap : Cap (input n s) r.card
  chosen : Color (input n s) r x y
  sep : Spaced (input n s) r
  scan : ∀ i, i < n → s i = x → s (i+1) = y → i ∈ r ∨ (0 < i ∧ i-1 ∈ r)
  fresh : ∀ i, i ≤ n → s i ≠ z
  fx : x ≠ z
  fy : y ≠ z
  tail : Tail (after n s r z) b c

theorem gap {i j : ℕ} (h : Spaced (input n s) A) (hi : i ∈ A)
    (hj : j ∈ A) (lt : i < j) : i+1 < j := by
  obtain ⟨k,hk,lk,_⟩ := h _ hi _ hj lt
  omega

theorem interval {i j : ℕ} (h : j < n) (lt : i+1 < j) :
    Between (input n s) i j := ⟨i+1, by omega,lt,by exact Nat.lt_trans lt h⟩

theorem apart (g : Run n s r x y z b c) {i j : ℕ} (hj : j < n)
    (lt : i+2 < j) : Between (after n s r z) i j := by
  by_cases h : i+1 ∈ r
  · exact ⟨i+2,by omega,lt,by omega,fun bad => by have := gap g.sep h bad (by omega); omega⟩
  · exact ⟨i+1,by omega,by omega,by omega,h⟩

theorem Run.step (g : Run n s r x y z b c) :
    Step (input n s) (after n s r z) r x y z := by
  refine ⟨g.chosen,g.sep,fun _ => Iff.rfl,?_,?_,?_⟩
  · intro i _
    simp only [after,input]
    split
    · next e =>
        have q : s (i-1+1) = y := (g.chosen _ e.2).2.2
        rw [Nat.sub_add_cancel e.1] at q
        exact .inr ⟨q,rfl⟩
    · exact .inl rfl
  · intro i _
    simp only [after,input]
    split
    · next e => exact .inr ⟨(g.chosen _ e).2.1,rfl⟩
    · exact .inl rfl
  · intro i j _ hj lt he no
    obtain ⟨k,hk,lk,_⟩ := he
    have jn : j < n := hj.1
    have l : j = i+2 := by
      by_contra hn
      exact no (apart g jn (by omega))
    have e : i+1 ∈ r := by
      by_contra hn
      exact no ⟨i+1,by omega,by omega,by omega,hn⟩
    subst j
    exact (g.chosen _ e).2

theorem Run.forced (g : Run n s r x y z b c) (ne : x ≠ y) {i : ℕ}
    (h : i < n) (l : s i = x) (d : s (i+1) = y) : i ∈ r := by
  rcases g.scan i h l d with m|⟨pos,m⟩
  · exact m
  have f : s (i-1+1) = y := (g.chosen _ m).2.2
  rw [Nat.sub_add_cancel pos] at f
  exact (ne (l.symm.trans f)).elim

theorem regular (g : Run n s r x y z b c) {u v : ℕ}
    (col : Color (input n s) A u v) (sp : Spaced (input n s) A)
    (ok : ¬Flip x y u v) : A.card ≤ D b c := by
  by_cases ha : A.Nonempty
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨hn,eu,ev⟩ := col i hi
    change i < n at hn
    apply good g.step g.tail col sp ok
    rw [← eu,← ev]
    exact ⟨g.fresh i (by omega),g.fresh (i+1) (by omega)⟩
  · rw [not_nonempty_iff_eq_empty.mp ha]; simp

/-- A copy of xyx or yxy has a surviving seam with a new token on one side. -/
theorem triple (g : Run n s r x y z b c) (ne : x ≠ y)
    (col : Color (input n s) A y x)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j)
    (side : (∀ i ∈ A, 0 < i ∧ i-1 ∈ r) ∨ (∀ i ∈ A, i+1 ∈ r)) :
    A.card ≤ D b c := by
  have live (i) (hi : i ∈ A) : (after n s r z).live i :=
    ⟨(col i hi).1,fun m => ne ((g.chosen _ m).2.1.symm.trans (col i hi).2.1)⟩
  have dist : ∀ i ∈ A, ∀ j ∈ A, i < j → Between (after n s r z) i j :=
    fun i hi j hj lt => apart g (live j hj).1 (sep i hi j hj lt)
  rcases side with h|h
  · apply twin_bound (u:=z) (v:=x) (p:=z) (q:=z) g.tail ⟨.inl rfl,.inr g.fx⟩
    refine ⟨?_,fun i hi j hj lt _ _ => dist i hi j hj lt⟩
    intro i hi
    refine ⟨live i hi,?_⟩
    have e : s (i+1) = x := (col i hi).2.2
    simp only [At,after,ite_eq_left (h i hi), e]
    split <;> simp
  · apply twin_bound (u:=y) (v:=z) (p:=z) (q:=z) g.tail ⟨.inr rfl,.inl g.fy⟩
    refine ⟨?_,fun i hi j hj lt _ _ => dist i hi j hj lt⟩
    intro i hi
    refine ⟨live i hi,?_⟩
    have e : s i = y := (col i hi).2.1
    simp only [At,after,ite_eq_left (h i hi), e]
    split <;> simp

end BPE
