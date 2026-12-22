import FourMerges.Shield
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p : ℕ}

theorem roomDistinct (g : FourRun n s G x y z p q Z b c d)
    (_ne : x≠y) (ha : Special s n x y A) (co : Color (input n s) B u v)
    (sp : Spaced (input n s) B) (fl : ¬Flip x y u v) (safe : Shield s x y (A ∪ B)) :
    A.card+B.card ≤ 2*G.card+b := by
  classical
  let changed := fun i => (0<i ∧ i-1∈G) ∨ i+1∈G
  let V := B.filter changed
  let W := B.filter (fun i => ¬changed i)
  have e : V.card + W.card = B.card := card_filter_add_card_filter_not changed
  have live (i) (hi : i∈B) : (after n s G z).live i := by
    refine ⟨(co _ hi).1,fun m => fl (.inl ⟨?_,?_⟩)⟩
    · exact (co i hi).2.1.symm.trans (g.chosen _ m).2.1
    · exact (co i hi).2.2.symm.trans (g.chosen _ m).2.2
  have sm : W.card≤b := by
    apply g.tail.cap _ u v
    · intro i hi
      obtain ⟨h,no⟩ := mem_filter.mp hi
      exact ⟨live _ h,(ite_eq_right (fun a => no (.inl a))).trans (co _ h).2.1,
        (ite_eq_right (fun a => no (.inr a))).trans (co _ h).2.2⟩
    intro i hi j hj lt
    have h := (mem_filter.mp hi).1
    have k := (mem_filter.mp hj).1
    have := gap sp h k lt
    have := (live j k).1
    exact ⟨i+1,by omega,by omega,by omega,fun a => (mem_filter.mp hi).2 (.inr a)⟩
  have aux (f : ℕ → ℕ) (inj : ∀ i∈V, ∀ j∈V, f i=f j → i=j)
      (use : ∀ i∈V, f i∈G ∧ f i∉A) : A.card+V.card≤2*G.card := by
    have ds : Disjoint A (V.image f) := by
      apply disjoint_left.mpr
      intro i hi h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (use j hj).2 hi
    have all : Special s n x y (V.image f) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have m := g.chosen _ (use j hj).1
      exact ⟨m.1,.inl m.2⟩
    have m := twice g (combine ha all)
    rw [card_union_of_disjoint ds,card_image_iff.mpr (fun i hi j hj => inj i hi j hj)] at m
    exact m
  have goal : A.card+V.card≤2*G.card := by
    unfold Flip at fl
    by_cases h : u=y
    · apply aux (fun i => i-1)
      · have pos (k) (hk : k∈V) : 0<k := by
          obtain ⟨a,t⟩ := mem_filter.mp hk
          rcases t with l|l
          · exact l.1
          · have : v=x := (co k a).2.2.symm.trans (g.chosen _ l).2.1;omega
        intro i hi j hj e; have := pos i hi; have := pos j hj; omega
      intro i hi
      obtain ⟨a,t⟩ := mem_filter.mp hi
      have p := t.resolve_right (fun k => fl (.inr ⟨h,(co i a).2.2.symm.trans (g.chosen _ k).2.1⟩))
      refine ⟨p.2,fun k => safe (i-1) (mem_union_left _ k) (by rw [Nat.sub_add_cancel p.1]; exact mem_union_right _ a) (.inr ⟨(g.chosen _ p.2).2.1,(g.chosen _ p.2).2.2,?_⟩)⟩
      rw [show i-1+2=i+1 by have := p.1;omega]
      exact fun l => fl (.inr ⟨h,(co i a).2.2.symm.trans l⟩)
    apply aux (fun i => i+1) (fun _ _ _ _ => Nat.succ.inj)
    intro i hi
    obtain ⟨a,t⟩ := mem_filter.mp hi
    have p := t.resolve_left (by
      rintro ⟨pos,k⟩
      have l : s (i-1+1)=y := (g.chosen _ k).2.2
      rw [Nat.sub_add_cancel pos] at l
      exact h ((co i a).2.1.symm.trans l))
    exact ⟨p,fun k => safe i (mem_union_right _ a) (mem_union_left _ k)
      (.inl ⟨fun e => h ((co i a).2.1.symm.trans e),(g.chosen _ p).2⟩)⟩
  omega

theorem roomSelf (g : FourRun n s G x x z p q Z b c d)
    (ha : Special s n x x A) (co : Color (after n s G z) B z r) (rx : r≠x) (rz : r≠z) :
    A.card+B.card ≤ 2*G.card := by
  let U := G.image (fun i => i+1)
  have k : U.card = G.card := card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
  have ds : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hj
    have e : s (i+1)=x := ((ha i hi).2.elim id id).2
    have no : i+1 ∉ G := by
      intro m
      have f : (after n s G z).R i=z := ite_eq_left m
      have l := (co i hj).2.2
      omega
    exact rx ((co i hj).2.2.symm.trans ((ite_eq_right no).trans e))
  have sub : A ∪ B ⊆ G ∪ U := by
    intro i hi
    by_cases h : i∈G
    · exact mem_union_left _ h
    have p : 0<i ∧ i-1∈G := by
      rcases mem_union.mp hi with a|a
      · have b := (ha i a).2.elim id id
        exact (g.scan i (ha i a).1 b.1 b.2).resolve_left h
      · by_contra no
        exact g.fresh i (Nat.le_of_lt (co i a).1.1) ((ite_eq_right no).symm.trans (co i a).2.1)
    exact mem_union_right _ (mem_image.mpr ⟨i-1,p.2,Nat.sub_add_cancel p.1⟩)
  have e := (card_le_card sub).trans (card_union_le ..)
  rw [card_union_of_disjoint ds] at e
  omega
end BPE.Four
