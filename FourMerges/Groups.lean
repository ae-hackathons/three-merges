import FourMerges.Stack
namespace BPE.Four
open Finset
variable {A B G H J P Q : Cuts} {n x y z p q Z b c d u v R e : ℕ} {s : ℕ → ℕ}

theorem sepcol (h : Color (input n s) A u v) (ne : u ≠ v) : Spaced (input n s) A := by
  intro i hi j hj lt
  apply interval (h j hj).1
  by_contra bad
  have eq : j=i+1 := by omega
  subst j
  exact ne ((h _ hj).2.1.symm.trans (h _ hi).2.2)

theorem secondCap (g : Two n s G x y z p q Z b c d) (h : Color (input n s) A u v)
    (sp : Spaced (input n s) A) (f : Flip p q u v) : A.card ≤ b := by
  have l := g.left2
  have r := g.right2
  unfold Away at l r
  unfold Flip at f
  obtain ⟨col,ss⟩ := still g.toRun.step h sp (by omega) (by omega) (by omega)
  exact g.tail.cap _ _ _ col ss

theorem secondAll (g : Two n s G x y z p q Z b c d) (m : Special s n p q A) :
    A.card ≤ 2*b := by
  by_cases eq : p = q
  · subst q
    have cut (S : Cuts) (sub : S ⊆ A)
        (par : ∀ i ∈ S, ∀ j ∈ S, i%2=0 ↔ j%2=0) : S.card ≤ b := by
      apply secondCap g (u:=p) (v:=p) _ _ (.inl ⟨rfl,rfl⟩)
      · intro i hi
        obtain ⟨l,f⟩ := m i (sub hi)
        exact ⟨l,f.elim id id⟩
      · intro i hi j hj lt
        exact interval (m _ (sub hj)).1 (by have := par i hi j hj; omega)
    have := cut (A.filter (fun i => i%2=0)) (filter_subset ..)
      (fun i hi j hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    have := cut (A.filter (fun i => ¬ i%2=0)) (filter_subset ..)
      (fun i hi j hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    have := card_filter_add_card_filter_not (s:=A) (fun i => i%2=0)
    omega
  · let f := fun i => s i = p ∧ s (i+1) = q
    have l : Color (input n s) (A.filter f) p q :=
      fun i hi => ⟨(m _ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    have r : Color (input n s) (A.filter (fun i => ¬ f i)) q p := by
      intro i hi
      obtain ⟨a,no⟩ := mem_filter.mp hi
      exact ⟨(m i a).1,(m i a).2.resolve_left no⟩
    have := secondCap g l (sepcol l eq) (.inl ⟨rfl,rfl⟩)
    have := secondCap g r (sepcol r (Ne.symm eq)) (.inr ⟨rfl,rfl⟩)
    have := card_filter_add_card_filter_not (s:=A) f
    omega

theorem secondLimit (g : Two n s G x y z p q Z b c d) :
    Limit n s R (Special s n p q) (2*(b-R)) := by
  intro A e w
  have m := w.special
  have := secondAll g m
  rcases w.count with ⟨_,zero⟩|⟨⟨P,t⟩,l⟩|⟨_,l⟩|l
  · omega
  · by_cases non : A.Nonempty
    · obtain ⟨i,hi⟩ := non
      obtain ⟨u,v,col⟩ := t.round.color
      have f := (m i hi).2
      have a : s i = u := (col i hi).2.1
      have r : s (i+1) = v := (col i hi).2.2
      rw [a,r] at f
      have := secondCap g col t.round.space f
      omega
    · rw [not_nonempty_iff_eq_empty.mp non,card_empty] at l; omega
  · omega
  · omega

theorem skipTwin {w t : Row} {l r : ℕ} (st : Step w t H p q Z) (tail : Tail t c d)
    (f : Fork u v l r) (tw : Twin w A u v l r)
    (left : u ≠ q ∧ v ≠ p ∧ (u ≠ p ∨ v ≠ q))
    (right : l ≠ q ∧ r ≠ p ∧ (l ≠ p ∨ r ≠ q)) : A.card ≤ D c d := by
  apply divide tw
  intro L M a i k j
  obtain ⟨lc,ls⟩ := still st a i left.1 left.2.1 left.2.2
  obtain ⟨rc,rs⟩ := still st k j right.1 right.2.1 right.2.2
  have no : Disjoint L M := by
    apply disjoint_left.mpr
    intro i li ri
    obtain ⟨_,a1,a2⟩ := lc i li
    obtain ⟨_,b1,b2⟩ := rc i ri
    unfold Fork at f
    omega
  rw [← card_union_of_disjoint no]
  apply twin_bound tail f
  constructor
  · intro i hi
    rcases mem_union.mp hi with m|m
    · exact ⟨(lc i m).1,.inl (lc i m).2⟩
    · exact ⟨(rc i m).1,.inr (rc i m).2⟩
  · intro i hi j' hj' lt d1 d2
    unfold Fork at f
    rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj' with r|r
    · exact ls _ m _ r lt
    · obtain ⟨_,a1,a2⟩ := lc i m
      obtain ⟨_,b1,b2⟩ := rc j' r
      omega
    · obtain ⟨_,a1,a2⟩ := rc i m
      obtain ⟨_,b1,b2⟩ := lc j' r
      omega
    · exact rs _ m _ r lt
def Kinds (n : ℕ) (s : ℕ → ℕ) (x y p q : ℕ) (A : Cuts) :=
  Special s n x y A ∨ Special s n p q A ∨ Color (input n s) A y p ∨ Color (input n s) A q x

theorem sort (g : Two n s G x y z p q Z b c d) (w : Tile n s P A)
    (large : D c d < A.card) : Kinds n s x y p q A := by
  obtain ⟨u,v,col⟩ := w.round.color
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have a : s i = u := (col i hi).2.1
  have r : s (i+1) = v := (col i hi).2.2
  have hn : i < n := (col i hi).1
  have spec {l m} (h : Flip l m u v) : Special s n l m A := by
    intro k hk
    have a' : s k = u := (col k hk).2.1
    have r' : s (k+1) = v := (col k hk).2.2
    exact ⟨(col k hk).1,by rw [a',r']; exact h⟩
  by_cases f : Flip x y u v
  · exact .inl (spec f)
  by_cases f' : Flip p q u v
  · exact .inr (.inl (spec f'))
  have l := g.left2
  have e := g.right2
  unfold Away at l e
  have sp := w.round.space
  by_cases j : u = y
  · subst j
    by_cases k : v = p
    · subst k; exact .inr (.inr (.inl col))
    exfalso
    apply Nat.not_le_of_gt large
    rcases split_pair g.toRun.step col sp f with ⟨no,_⟩|⟨_,tw⟩
    · exact (no rfl).elim
    exact skipTwin g.step2 g.last ⟨.inr rfl,.inl g.fy⟩ tw
      (by omega) (by omega)
  by_cases k : v = x
  · subst k
    by_cases m : u = q
    · subst m; exact .inr (.inr (.inr col))
    exfalso
    apply Nat.not_le_of_gt large
    rcases split_pair g.toRun.step col sp f with ⟨_,tw⟩|⟨no,_⟩
    · exact skipTwin g.step2 g.last ⟨.inl rfl,.inr g.fx⟩ tw (by omega) (by omega)
    · exact (no rfl).elim
  obtain ⟨ca,sa⟩ := still g.toRun.step col sp j k (by unfold Flip at f; omega)
  have fr : u ≠ Z ∧ v ≠ Z := by
    rw [←a,←r]; exact ⟨g.new2 _ (by omega),g.new2 _ (by omega)⟩
  exact (Nat.not_le_of_gt large (good g.step2 g.last ca sa f' fr)).elim

theorem colorLimit {M : ℕ} (bound : ∀ {A}, Color (input n s) A u v → A.card ≤ M) :
    Limit n s R (fun S => Color (input n s) S u v) (M-R) := by
  intro A e w
  have := bound w.color
  have := w.mass
  omega

theorem budget {C F : Cuts} (g : Two n s G x y z p q Z b c d) (l : D c d ≤ R)
    {M N : ℕ}
    (m : ∀ {A}, Color (input n s) A y p → A.card ≤ M)
    (r : ∀ {A}, Color (input n s) A q x → A.card ≤ N)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 4*R+((G.card-R)+(2*(b-R)+((M-R)+(N-R)))) := by
  have w : Limit n s R (Kinds n s x y p q)
      ((G.card-R)+(2*(b-R)+((M-R)+(N-R)))) :=
    splitLimit (fun st => Stack.first g.pay l st) (splitLimit (secondLimit g)
      (splitLimit (colorLimit m) (colorLimit r)))
  exact total w (fun t h => sort g t (by omega)) t1 t2 t3 t4
end BPE.Four
