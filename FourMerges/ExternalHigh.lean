import FourMerges.ExternalLow
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem threeTypes {a' : ℕ} {L M R : Cuts → Prop}
    (left : ∀ {B C F}, Contest n s A B C F → Loss a' b c d A B C F → L B → L C → False)
    (mid : ∀ {B C F}, Contest n s A B C F → Loss a' b c d A B C F → M B → M C → False)
    (right : ∀ {B C F}, Contest n s A B C F → Loss a' b c d A B C F → R B → R C → False)
    (mixed : ∀ {B C F}, Contest n s A B C F → Loss a' b c d A B C F → L B → M C → R F → False)
    (a : Contest n s A B C F) (b : Loss a' b c d A B C F)
    (t1 : L B ∨ M B ∨ R B) (t2 : L C ∨ M C ∨ R C) (t3 : L F ∨ M F ∨ R F) : False := by
  rcases t1 with h1|h1|h1 <;> rcases t2 with h2|h2|h2 <;> rcases t3 with h3|h3|h3
  · exact left a b h1 h2
  · exact left a b h1 h2
  · exact left a b h1 h2
  · exact left a.last b.last h1 h3
  · exact mid a.mid.last b.mid.last h2 h3
  · exact mixed a b h1 h2 h3
  · exact left a.last b.last h1 h3
  · exact mixed a.last b.last h1 h3 h2
  · exact right a.mid.last b.mid.last h2 h3
  · exact left a.mid.last b.mid.last h2 h3
  · exact mid a.last b.last h1 h3
  · exact mixed a.mid b.mid h2 h1 h3
  · exact mid a b h1 h2
  · exact mid a b h1 h2
  · exact mid a b h1 h2
  · exact mixed a.last.mid b.last.mid h3 h1 h2
  · exact mid a.last b.last h1 h3
  · exact right a.mid.last b.mid.last h2 h3
  · exact left a.mid.last b.mid.last h2 h3
  · exact mixed a.mid.last b.mid.last h2 h3 h1
  · exact right a.last b.last h1 h3
  · exact mixed a.mid.last.mid b.mid.last.mid h3 h2 h1
  · exact mid a.mid.last b.mid.last h2 h3
  · exact right a.last b.last h1 h3
  · exact right a b h1 h2
  · exact right a b h1 h2
  · exact right a b h1 h2

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr

theorem allHigh (ne : x≠y) (ext : Away x y z q)
    (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A)
    (hb : BranchHigh n s x y q H.card J.card K.card B) : False := by
  let high := fun S : Cuts => max H.card (D J.card K.card)<S.card
  let L := fun S => high S ∧ Color (input n s) S y x
  let V := fun S => high S ∧ Color (input n s) S y q
  let R := fun S => high S ∧ ∃ r, r≠y ∧ Color (input n s) S r x
  have ty {U W S} (g : Contest n s A U W S) (l : Loss G.card H.card J.card K.card A U W S)
      (big : high U) : L U ∨ V U ∨ R U := by
    rcases rowList tr ne ext g l lead big with (h|h)|h
    · exact .inr (.inr ⟨big,h⟩)
    · exact .inr (.inl ⟨big,h⟩)
    exact .inl ⟨big,h⟩
  have bound := rowBudget tr ne ext a.b a.ab lead hb
  have := bad.strong; have := bad.three; have := bad.four
  refine threeTypes (L:=L) (M:=V) (R:=R) ?_ ?_ ?_ ?_ a bad (ty a bad hb.1)
    (ty a.mid bad.mid (by unfold high;omega)) (ty a.last.mid bad.last.mid (by unfold high;omega))
  · intro B C F g l p r
    exact Loss.distinct (bundle tr) ext.2.2.symm g.swap.mid l.swap.mid p.2 r.2
      (by have := p.1;unfold high at this;omega) (by have := r.1;unfold high at this;omega) (.inl ne)
  · intro B C F g l p r
    exact Loss.distinct (bundle tr) ext.2.2.symm g.swap.mid l.swap.mid p.2 r.2
      (by have := p.1;unfold high at this;omega) (by have := r.1;unfold high at this;omega) (.inl ne)
  · rintro B C F g l ⟨p,r,ry,cb⟩ ⟨h,m,my,cc⟩
    unfold high at p h
    obtain ⟨sb,bb⟩ := externalTx tr ne ext g.b g.ab lead (by omega) cb ry
    obtain ⟨sc,bc⟩ := externalTx tr ne ext g.c g.ac lead (by omega) cc my
    have k := card_le_card (union_subset (union_subset (leadSub tr ne lead)
      (spendSub (G:=G) (A:=B))) (spendSub (G:=G) (A:=C)))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sc,spendApart g.bc.sep⟩),
      card_union_of_disjoint sb] at k
    have := l.strong;have := l.four;omega
  rintro B C F g l ⟨_,rev⟩ ⟨v',cv⟩ ⟨_,r,ry,cf⟩
  unfold high at v'
  have no : ¬Lead n s x y H.card C := fun h =>
    Loss.distinct (bundle tr) ext.2.2.symm g.mid l.mid lead.1 h.1
      (by have := lead.2;omega) (by omega) (.inl ne)
  have col : ¬GoodEnd n s x H.card J.card K.card C := by
    rintro ⟨_,r,c⟩
    obtain ⟨k,hk⟩ := card_pos.mp (show 0<C.card by omega)
    exact ext.1 ((cv _ hk).2.2.symm.trans (c _ hk).2.2)
  rcases outsideColumn tr ne ext g.c no col with (h|h)|h
  · have := h.1;omega
  · have := h.1;omega
  obtain ⟨_,tf⟩ := g.f
  have reg := regularM (bundle tr) cf tf.round.space (by unfold Flip;omega)
  have d := touchImpossible tr ne ext g l lead rev h reg
  have m := (backPay tr ne ext lead g.b rev d g.c cv
    (cleanY tr ne ext g.ac lead (by omega) cv) g.bc.sep).1
  have := l.strong;have := l.four;omega

theorem noExternalLead (ne : x≠y) (ext : Away x y z q)
    (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) : False := by
  rcases someHigh tr ne ext a bad lead with b|b|b
  · exact allHigh tr ne ext a bad lead b
  · exact allHigh tr ne ext a.mid bad.mid lead b
  exact allHigh tr ne ext a.last.mid bad.last.mid lead b

theorem threeDistinct (ne : x≠y) (ext : Away x y z q)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have a := contest t1 t2 t3 t4
  have b := loss (bundle tr) t1 t2 t3 t4 fail
  rcases external_needs_lead tr ne ext t1 t2 t3 t4 fail with h|h|h|h
  · exact noExternalLead tr ne ext a b h
  · exact noExternalLead tr ne ext a.swap b.swap h
  · exact noExternalLead tr ne ext a.mid.swap b.mid.swap h
  exact noExternalLead tr ne ext a.last.mid.swap b.last.mid.swap h
end BPE.Four

