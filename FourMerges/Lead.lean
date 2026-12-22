import FourMerges.Spend
import FourMerges.TailCount
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

variable (tr : Trace n s G H J K x y z z x Z u v o i j w t)
include tr

theorem withTwo (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A)
    (b : Collect n s x y H.card J.card K.card B)
    (c : Collect n s x y H.card J.card K.card C ∨
      C.card≤max H.card (D J.card K.card)) : False := by
  have sub : A⊆G := fun i h => (bundle tr).toRun.forced ne (lead.1 i h).1
    (lead.1 i h).2.1 (lead.1 i h).2.2
  obtain ⟨sb,cb⟩ := leadSpend (bundle tr) ne a.b a.ab lead.1 lead.2 b
  have e := bad.strong
  have f := bad.four
  rcases c with c|c
  · obtain ⟨sc,cc⟩ := leadSpend (bundle tr) ne a.c a.ac lead.1 lead.2 c
    have l := card_le_card (union_subset (union_subset sub (spendSub (G:=G) (A:=B))) (spendSub (G:=G) (A:=C)))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sc,spendApart a.bc.sep⟩),
      card_union_of_disjoint sb] at l
    omega
  have l := card_le_card (union_subset sub (spendSub (G:=G) (A:=B)))
  rw [card_union_of_disjoint sb] at l
  omega

def Spare (n : ℕ) (s : ℕ → ℕ) (x b c d : ℕ) (B : Cuts) :=
  B.card≤D c d ∨ (B.card≤b ∧ Color (input n s) B x x)

theorem lead_other (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) :
    Collect n s x y H.card J.card K.card B ∨
    Spare n s x H.card J.card K.card B ∨
    (D J.card K.card<B.card ∧ Color (input n s) B y x) := by
  by_cases low : B.card≤D J.card K.card
  · exact .inr (.inl (.inl low))
  have no : ¬Color (input n s) B x y := fun co =>
    Loss.distinct (bundle tr) tr.fx.symm a bad lead.1 co
      ((min_le_left ..).trans_lt lead.2) ((min_le_right ..).trans_lt (Nat.lt_of_not_ge low)) (.inl ne)
  have e : Ends n s x B := by
    by_contra h
    exact low (sideways tr ne a.b no h).1
  obtain ⟨r,co⟩ := e
  by_cases k : r=y
  · subst r;exact .inr (.inr ⟨by omega,co⟩)
  by_cases v : r=x ∧ B.card≤H.card
  · obtain ⟨rfl,h⟩ := v;exact .inr (.inl (.inr ⟨h,co⟩))
  exact .inl ⟨r,co,k,by omega,by omega⟩

theorem has_lead (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A) : False := by
  let T := D J.card K.card
  let pay := Collect n s x y H.card J.card K.card
  let spare := Spare n s x H.card J.card K.card
  let rev := fun S : Cuts => T<S.card ∧ Color (input n s) S y x
  have low {U : Cuts} (v : spare U) : U.card≤max H.card T := by
    unfold spare Spare at v;unfold T;omega
  have distinct {U V W L : Cuts} (g : Contest n s U V W L)
      (l : Loss G.card H.card J.card K.card U V W L) :
      (rev U → rev V → False) ∧ (spare U → spare V → False) := by
    constructor
    · intro p q
      exact Loss.distinct (bundle tr) tr.fx.symm g l p.2 q.2
        ((min_le_right ..).trans_lt p.1) ((min_le_right ..).trans_lt q.1) (.inl ne)
    intro p q
    have e := l.pair
    have u := low p
    have v := low q
    rcases p with p|p
    · unfold T at v;omega
    rcases q with q|q
    · unfold T at u;omega
    exact Loss.distinct (bundle tr) tr.fx.symm g l p.2 q.2 (by omega) (by omega) (.inl ne)
  have pair {U V W : Cuts} (g : Contest n s A U V W)
      (l : Loss G.card H.card J.card K.card A U V W)
      (f : pay U ∨ spare U) (h : pay V ∨ spare V) : False := by
    rcases f with f|f
    · exact withTwo tr ne g l lead f (h.imp_right low)
    rcases h with h|h
    · exact withTwo tr ne g.mid l.mid lead h (.inr (low f))
    exact (distinct g.swap.mid l.swap.mid).2 f h
  have b := lead_other tr ne a bad lead
  have c := lead_other tr ne a.mid bad.mid lead
  have f := lead_other tr ne a.last.mid bad.last.mid lead
  by_cases rb : rev B
  · exact pair a.mid.last bad.mid.last
      ((or_assoc.symm.mp c).resolve_right ((distinct a.swap.mid bad.swap.mid).1 rb))
      ((or_assoc.symm.mp f).resolve_right ((distinct a.swap.last.mid bad.swap.last.mid).1 rb))
  have b' := (or_assoc.symm.mp b).resolve_right rb
  by_cases rc : rev C
  · exact pair a.last bad.last b'
      ((or_assoc.symm.mp f).resolve_right ((distinct a.mid.swap.last.mid bad.mid.swap.last.mid).1 rc))
  exact pair a bad b' ((or_assoc.symm.mp c).resolve_right rc)

theorem zigzag (ne : x≠y)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have a := contest t1 t2 t3 t4
  have b := loss (bundle tr) t1 t2 t3 t4 fail
  exact no_lead tr ne a b (has_lead tr ne a b) (has_lead tr ne a.swap b.swap)
    (has_lead tr ne a.mid.swap b.mid.swap) (has_lead tr ne a.last.mid.swap b.last.mid.swap)

end BPE.Four
