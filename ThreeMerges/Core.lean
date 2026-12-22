import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Push

namespace BPE
open Finset
abbrev Cuts := Finset ℕ
structure Row where
  live : ℕ → Prop
  L : ℕ → ℕ
  R : ℕ → ℕ

def Between (w : Row) (i j : ℕ) := ∃ k, i < k ∧ k < j ∧ w.live k
def Spaced (w : Row) (s : Cuts) :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → Between w i j
def Color (w : Row) (s : Cuts) (u v : ℕ) :=
  ∀ i ∈ s, w.live i ∧ w.L i = u ∧ w.R i = v
def Cap (w : Row) (a : ℕ) :=
  ∀ s u v, Color w s u v → Spaced w s → s.card ≤ a
def Flip (x y u v : ℕ) := (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- Only shared endpoints can change. Rows are indexed by the original gaps. -/
structure Step (w t : Row) (s : Cuts) (x y z : ℕ) : Prop where
  chosen : Color w s x y
  separate : Spaced w s
  keep : ∀ i, t.live i ↔ w.live i ∧ i ∉ s
  left : ∀ i, t.live i → t.L i = w.L i ∨ (w.L i = y ∧ t.L i = z)
  right : ∀ i, t.live i → t.R i = w.R i ∨ (w.R i = x ∧ t.R i = z)
  mid : ∀ i j, t.live i → t.live j → i < j → Between w i j →
    ¬Between t i j → w.R i = x ∧ w.L j = y

def D (b c : ℕ) := min (2*b) (b+2*c)
def Fork (u v p q : ℕ) := (u = p ∨ v = q) ∧ (u ≠ p ∨ v ≠ q)
def At (w : Row) (i u v : ℕ) := w.L i = u ∧ w.R i = v
def Twin (w : Row) (s : Cuts) (u v p q : ℕ) :=
  (∀ i ∈ s, w.live i ∧ (At w i u v ∨ At w i p q)) ∧
  (∀ i ∈ s, ∀ j ∈ s, i < j → w.L i = w.L j → w.R i = w.R j → Between w i j)

variable {w t : Row} {s r : Cuts} {u v p q x y z b c : ℕ}
theorem divide (ht : Twin w s u v p q) {n : ℕ}
    (bound : ∀ A B, Color w A u v → Spaced w A → Color w B p q → Spaced w B →
     A.card + B.card ≤ n) : s.card ≤ n := by
  classical
  let A := s.filter (fun i => At w i u v)
  let B := s.filter (fun i => ¬ At w i u v)
  have ha : Color w A u v := by
    intro i h
    obtain ⟨hi,hc⟩ := mem_filter.mp h
    exact ⟨(ht.1 i hi).1, hc⟩
  have hb : Color w B p q := by
    intro i h
    obtain ⟨hi,hc⟩ := mem_filter.mp h
    exact ⟨(ht.1 i hi).1, (ht.1 i hi).2.resolve_left hc⟩
  have aux : ∀ {S : Cuts} {a d}, S ⊆ s → Color w S a d → Spaced w S := by
    intro S a d sub h i hi j hj lt
    exact ht.2 i (sub hi) j (sub hj) lt ((h i hi).2.1.trans (h j hj).2.1.symm)
      ((h i hi).2.2.trans (h j hj).2.2.symm)
  have E : A.card+B.card=s.card := card_filter_add_card_filter_not _
  rw [← E]
  exact bound A B ha (aux (filter_subset ..) ha) hb (aux (filter_subset ..) hb)

theorem split_pair (h : Step w t r x y z) (col : Color w s u v) (sp : Spaced w s)
    (ok : ¬Flip x y u v) :
    ((u ≠ y ∧ Twin t s u v u z) ∨ (v ≠ x ∧ Twin t s u v z v)) := by
  have surv (i) (hi : i ∈ s) : t.live i := by
    refine (h.keep i).mpr ⟨(col i hi).1, fun hr => ?_⟩
    exact ok (.inl ⟨(col i hi).2.1.symm.trans (h.chosen i hr).2.1,
      (col i hi).2.2.symm.trans (h.chosen i hr).2.2⟩)
  have sep : ∀ i ∈ s, ∀ j ∈ s, i < j → t.L i = t.L j → t.R i = t.R j → Between t i j := by
    intro i hi j hj lt _ _
    by_contra hn
    obtain ⟨a,d⟩ := h.mid i j (surv i hi) (surv j hj) lt (sp i hi j hj lt) hn
    exact ok (.inr ⟨(col j hj).2.1.symm.trans d,(col i hi).2.2.symm.trans a⟩)
  by_cases hu : u = y
  · have hv : v ≠ x := fun e => ok (.inr ⟨hu,e⟩)
    refine .inr ⟨hv, ?_, sep⟩
    intro i hi
    have li := surv i hi
    obtain ⟨_,a,d⟩ := col i hi
    have ri := (h.right i li).resolve_right (fun e => hv (d.symm.trans e.1))
    rcases h.left i li with l|l
    · exact ⟨li,.inl ⟨l.trans a,ri.trans d⟩⟩
    · exact ⟨li,.inr ⟨l.2,ri.trans d⟩⟩
  · refine .inl ⟨hu, ?_, sep⟩
    intro i hi
    have li := surv i hi
    obtain ⟨_,a,d⟩ := col i hi
    have le := (h.left i li).resolve_right (fun e => hu (a.symm.trans e.1))
    rcases h.right i li with l|l
    · exact ⟨li,.inl ⟨le.trans a,l.trans d⟩⟩
    · exact ⟨li,.inr ⟨le.trans a,l.2⟩⟩

structure Tail (w : Row) (b c : ℕ) : Prop where
  cap : Cap w b
  next : ∃ t r x y z, Step w t r x y z ∧ Cap t c

theorem twin_bound (tail : Tail w b c) (f : Fork u v p q) (ht : Twin w s u v p q) :
    s.card ≤ D b c := by
  obtain ⟨cap, t, r, x, y, z, h, last⟩ := tail
  have small : ∀ S l m, Color w S l m → Spaced w S → ¬Flip x y l m → S.card ≤ 2*c := by
    intro S l m col sp ok
    rcases split_pair h col sp ok with ⟨_,tw⟩|⟨_,tw⟩ <;>
      apply divide tw <;> intro A B ha sa hb sb <;>
      have aa := last _ _ _ ha sa <;> have bb := last _ _ _ hb sb <;> omega
  apply divide ht
  intro A B ha sa hb sb
  have aa := cap _ _ _ ha sa
  have bb := cap _ _ _ hb sb
  unfold D
  by_cases e : Flip x y u v
  · have ne : ¬Flip x y p q := by unfold Flip at *; unfold Fork at f; omega
    have := small _ _ _ hb sb ne
    omega
  · have := small _ _ _ ha sa e
    omega

theorem good (h : Step w t r x y z) (tail : Tail t b c) (col : Color w s u v)
    (sp : Spaced w s) (ok : ¬Flip x y u v) (fresh : u ≠ z ∧ v ≠ z) :
    s.card ≤ D b c := by
  rcases split_pair h col sp ok with ⟨_,tw⟩|⟨_,tw⟩
  · exact twin_bound tail ⟨.inl rfl,.inr fresh.2⟩ tw
  · exact twin_bound tail ⟨.inr rfl,.inl fresh.1⟩ tw

end BPE
