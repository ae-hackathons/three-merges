import FourMerges.Contest
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem smallTriple (g : FourRun n s G x y z p q Z b c d) (dif : p≠q) (reg : ¬ Flip x y u u)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i = u ∧ s (i+1) = u ∧ s (i+2) = u)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) : A.card ≤ min b (D c d) := by
  have both {S : Cuts} (col : Color (after n s G z) S u u) (sp : Spaced (after n s G z) S) :
      S.card ≤ min b (D c d) := by
    refine le_min (g.tail.cap _ _ _ col sp) ?_
    by_cases h : S.Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨⟨hn,_⟩,l,r⟩ := col _ hi
      have := g.new2 i (by omega)
      have := g.diff
      have uf : u≠Z := by simp only [after] at l;split at l <;> omega
      exact good g.step2 g.last col sp (by unfold Flip;omega) ⟨uf,uf⟩
    simp [not_nonempty_iff_eq_empty.mp h]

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
    apply both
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
  · apply both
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

theorem twoSeparate (g : FourRun n s G x y z p q Z b c d) (dif : p≠q) (reg : ¬ Flip x y u u)
    (t : Tile n s P A) (sub : B ⊆ P)
    (ha : Color (input n s) A u u) (hb : Color (input n s) B u u)
    (large : min b (D c d) < A.card) : Dimer B A := by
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
    apply smallTriple g dif reg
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
    apply smallTriple g dif reg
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


theorem Loss.distinct (g : FourRun n s G x y z p q Z b c d) (dif : p≠q)
    (a : Contest n s A B C F) (bad : Loss G.card b c d A B C F)
    (ca : Color (input n s) A l r) (cb : Color (input n s) B l r)
    (hi : min b (D c d) < A.card) (hj : min b (D c d) < B.card)
    (ok : x≠y ∨ ¬Flip x y l r) : False := by
  obtain ⟨_,sa⟩ := a.a
  obtain ⟨_,sb⟩ := a.b
  have full : Color (input n s) (A ∪ B) l r := fun i h => (mem_union.mp h).elim (ca i) (cb i)
  have spaced : Spaced (input n s) (A ∪ B) := by
    by_cases same : l=r
    case neg => exact sepcol full same
    subst r
    have ne : ¬ Flip x y l l := by unfold Flip at *;omega
    have thin : Sparse (A ∪ B) := by
      rcases a.ab with ⟨_,t,s⟩|⟨_,t,s⟩
      · exact join_thin sa.round.thin sb.round.thin (twoSeparate g dif ne t s cb ca hj) (Subset.refl _)
      rw [union_comm]
      exact join_thin sb.round.thin sa.round.thin (twoSeparate g dif ne t s ca cb hi) (Subset.refl _)
    exact fun i h j k lt => interval (full j k).1 (thin i h j k lt)
  have m : M b c d ≤ D c d + max b (D c d) := by unfold M;omega
  by_cases fl : Flip x y l r
  case neg =>
    have := regularM g full spaced fl
    rw [card_union_of_disjoint a.ab.sep] at this
    have := bad.pair;omega
  have l1 := g.cap _ _ _ full spaced
  rw [card_union_of_disjoint a.ab.sep] at l1
  have both {S : Cuts} (h : Rule n s S) : Special s n x y S ∨ S.card ≤ M b c d := by
    obtain ⟨_,t⟩ := h
    obtain ⟨u,v,c⟩ := t.round.color
    by_cases k : Flip x y u v
    · exact .inl (specialOf c k)
    exact .inr (regularM g c t.round.space k)
  have k := bad.strong
  have := bad.three
  have := bad.four
  rcases both a.c with h|h
  · rcases both a.f with j|j
    · have := twice g (combine (combine (specialOf full fl) h) j)
      rw [a.count] at this; omega
    omega
  omega
end BPE.Four
