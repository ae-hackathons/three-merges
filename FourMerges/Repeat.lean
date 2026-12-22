import FourMerges.General
namespace BPE.Four
open Finset
variable {A B C F G H J P Q : Cuts} {n x y z p q Z b c d u v R e : ℕ} {s : ℕ → ℕ}

theorem threeSame (g : FourRun n s G x y z p q Z b c d) (reg : ¬ Flip x y u u)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i = u ∧ s (i+1) = u ∧ s (i+2) = u)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) : A.card ≤ b := by
  have no (i) (hi : i ∈ A) : i ∉ G ∧ i+1 ∉ G := by
    obtain ⟨_,a,r,t⟩ := copies i hi
    constructor
    · intro e
      have f : s i = x := (g.chosen i e).2.1
      have k : s (i+1) = y := (g.chosen i e).2.2
      exact reg (.inl ⟨a.symm.trans f,r.symm.trans k⟩)
    · intro e
      have f : s (i+1) = x := (g.chosen _ e).2.1
      have k : s (i+2) = y := (g.chosen _ e).2.2
      exact reg (.inl ⟨r.symm.trans f,t.symm.trans k⟩)
  by_cases eq : u=y
  · have ne : u ≠ x := fun e => reg (.inl ⟨e,eq⟩)
    let I := A.image (fun i => i+1)
    have card : I.card=A.card := card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
    rw [←card]
    apply g.tail.cap _ u u
    · intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      obtain ⟨hn,_,l,r⟩ := copies k hk
      have m : k+2 ∉ G := fun t => ne (r.symm.trans (g.chosen _ t).2.1)
      refine ⟨⟨hn,(no k hk).2⟩,?_,?_⟩
      · simp [after,(no k hk).1,l]
      · exact (ite_eq_right m).trans r
    · intro i hi j hj lt
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      exact apart g.toRun (copies l hl).1 (by have := far k hk l hl (by omega); omega)
  · apply g.tail.cap _ u u
    · intro i hi
      obtain ⟨hn,l,r,_⟩ := copies i hi
      have m : ¬(0<i ∧ i-1 ∈ G) := by
        rintro ⟨pos,h⟩
        have e : s (i-1+1)=y := (g.chosen _ h).2.2
        rw [Nat.sub_add_cancel pos] at e
        exact eq (l.symm.trans e)
      exact ⟨⟨by omega,(no i hi).1⟩,(ite_eq_right m).trans l,(ite_eq_right (no i hi).2).trans r⟩
    · intro i hi j hj lt
      exact apart g.toRun (by have := (copies j hj).1; omega) (far i hi j hj lt)

theorem noRepeat (g : FourRun n s G x y z p q Z b c d) (reg : ¬ Flip x y u u)
    (t : Tile n s P A) (sub : B ⊆ P)
    (ha : Color (input n s) A u u) (hb : Color (input n s) B u u)
    (large : b < A.card) : Dimer B A := by
  intro i hi j hj
  obtain ⟨live,l,r,L,V,sh,sp⟩ := t
  obtain ⟨li,_,hl,hr,_,_,a,b'⟩ := sh i hi
  constructor
  · intro e
    subst j
    have pos : 0 < r := by
      by_contra no; have : r = 0 := by omega
      subst r; exact b' (sub hj)
    apply Nat.not_le_of_gt large
    apply threeSame g reg
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,(ha k hk).2.1,(ha k hk).2.2,
        ((sh k hk).2.2.2.1 1 pos).trans ((hr 1 pos).symm.trans (hb _ hj).2.2)⟩
    · intro k hk m hm lt; have := sp k hk m hm lt; omega
  · intro e
    subst i
    have pos : 0 < l := by
      by_contra no; have : l = 0 := by omega
      subst l; exact a (by omega) (sub hj)
    let I := A.image (fun i => i-1)
    have card : I.card=A.card := by
      apply card_image_iff.mpr
      intro k hk m hm eq
      have := (sh k hk).1
      have := (sh m hm).1
      change k-1=m-1 at eq; omega
    apply Nat.not_le_of_gt large
    rw [←card]
    apply threeSame g reg
    · intro k hk
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
      have := (sh m hm).1
      rw [show m-1+2=m+1 by omega,Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact ⟨(live m hm).1,((sh m hm).2.2.1 1 pos).trans ((hl 1 pos).symm.trans (hb _ hj).2.1),
         (ha m hm).2⟩
    · intro k hk m hm lt
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      have := (sh w hw).1
      have := (sh v hv).1
      have := sp w hw v hv (by omega)
      omega
def Huge (n : ℕ) (s : ℕ → ℕ) (x y b c u v : ℕ) (A : Cuts) :=
  b+c < A.card ∧ ¬ Flip x y u v ∧ Color (input n s) A u v

theorem hugeLimit (g : FourRun n s G x y z p q Z b c d) :
    Limit n s R (Huge n s x y b c u v) (min G.card (M b c d) - R) := by
  intro A e w
  have h : Color (input n s) A u v ∧
      (A=∅ ∨ (¬ Flip x y u v ∧ Spaced (input n s) A)) := by
    induction w with
    | nil => exact ⟨by simp [Color],.inl rfl⟩
    | @add S L P _ _ t sub tag big ih =>
      obtain ⟨la,reg,col⟩ := tag
      obtain ⟨cl,old⟩ := ih
      have full : Color (input n s) (L ∪ S) u v :=
        fun i hi => (mem_union.mp hi).elim (cl i) (col i)
      refine ⟨full,.inr ⟨reg,?_⟩⟩
      by_cases ne : u=v
      · subst v
        have thin : Sparse L := by
          rcases old with eq|⟨_,sp⟩
          · rw [eq]; simp [Sparse]
          · exact fun _ hi _ hj lt => gap sp hi hj lt
        have all := join_thin thin t.round.thin (noRepeat g reg t sub col cl (by omega)) (Subset.refl _)
        exact fun i hi j hj lt => interval (full j hj).1 (all i hi j hj lt)
      · exact sepcol full ne
  have := w.mass
  rcases h with ⟨co,eq|⟨reg,sp⟩⟩
  · have z0 : A.card = 0 := by simp [eq]
    omega
  · have := g.cap _ _ _ co sp
    have := regularM g co sp reg
    omega

theorem twice (g : FourRun n s G x y z p q Z b c d) (m : Special s n x y A) :
    A.card ≤ 2*G.card := by
  by_cases eq : x = y
  · subst y
    have cut (S : Cuts) (sub : S ⊆ A)
        (par : ∀ i ∈ S, ∀ j ∈ S, i%2=0 ↔ j%2=0) : S.card ≤ G.card := by
      apply g.cap _ x x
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
  · let f := fun i => s i = x ∧ s (i+1) = y
    have l : Color (input n s) (A.filter f) x y :=
      fun i hi => ⟨(m _ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    have r : Color (input n s) (A.filter (fun i => ¬ f i)) y x := by
      intro i hi
      obtain ⟨a,no⟩ := mem_filter.mp hi
      exact ⟨(m i a).1,(m i a).2.resolve_left no⟩
    have := g.cap _ _ _ l (sepcol l eq)
    have := g.cap _ _ _ r (sepcol r (Ne.symm eq))
    have := card_filter_add_card_filter_not (s:=A) f
    omega

end BPE.Four
