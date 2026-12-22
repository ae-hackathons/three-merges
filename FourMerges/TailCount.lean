import FourMerges.TailSmall
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


def GoodEnd (n : ℕ) (s : ℕ → ℕ) (x b c d : ℕ) (A : Cuts) :=
    min b (D c d)<A.card ∧ Ends n s x A

theorem Contest.firstThree (g : Contest n s A B C F) :
    (A ∪ B ∪ C).card=A.card+B.card+C.card := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨g.ac.sep,g.bc.sep⟩),
    card_union_of_disjoint g.ab.sep]

variable (tr : Trace n s G H J K x y z z x Z u v o i j w t)
include tr
theorem three_tails (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (ta : GoodEnd n s x H.card J.card K.card A)
    (tb : GoodEnd n s x H.card J.card K.card B)
    (tc : GoodEnd n s x H.card J.card K.card C)
    (tf : GoodEnd n s x H.card J.card K.card F ∨ Sideways H.card J.card K.card u x F) : False := by
  obtain ⟨ha,l,ca⟩ := ta
  obtain ⟨hb,r,cb⟩ := tb
  obtain ⟨hc,m,cc⟩ := tc
  have dif {A B C F : Cuts} (cfg : Contest n s A B C F)
      (b : Loss G.card H.card J.card K.card A B C F) {i j}
      (col : Color (input n s) A i x) (col' : Color (input n s) B j x)
      (e : min H.card (D J.card K.card)<A.card) (f : min H.card (D J.card K.card)<B.card) :
      j≠i := by
    rintro rfl
    exact Loss.distinct (bundle tr) tr.fx.symm cfg b col col' e f (.inl ne)
  have rl := dif a bad ca cb ha hb
  have ml := dif a.mid bad.mid ca cc ha hc
  have mr := dif a.swap.mid bad.swap.mid cb cc hb hc
  have p := (TailSet.single a.a ca).extend a.b cb (by simp [rl])
  have three := p.extend a.c cc (by simp [ml,mr])
  rcases tf with ⟨hf,k,cf⟩|side
  · have kl := dif a.last.mid bad.last.mid ca cf ha hf
    have kr := dif a.swap.last.mid bad.swap.last.mid cb cf hb hf
    have km := dif a.mid.swap.last.mid bad.mid.swap.last.mid cc cf hc hf
    have four := three.extend a.f cf (by simp [kl,kr,km])
    have e := (right_column tr ne four (k:=5) (by
      rw [card_insert_of_notMem (by simp [kl,kr,km]),card_insert_of_notMem (by simp [ml,mr]),
        card_insert_of_notMem (by simp [rl]),card_singleton]) (by decide)).1
    rw [a.count] at e
    obtain ⟨l,k,p,i,j,m,n⟩ := bad
    omega
  have e := right_column tr ne three (k:=4) (by
    rw [card_insert_of_notMem (by simp [ml,mr]),card_insert_of_notMem (by simp [rl]),
      card_singleton]) (by decide)
  rw [a.firstThree] at e
  have reg : A.card+B.card+C.card≤2*G.card+2*H.card := by
    have := bad.one
    have := bad.two
    have := bad.three
    by_cases h : l=y
    · obtain ⟨_,t⟩ := a.b
      have := (regularM (bundle tr) cb t.round.space (by unfold Flip; omega)).trans (min_le_left ..)
      omega
    obtain ⟨_,t⟩ := a.a
    have := (regularM (bundle tr) ca t.round.space (by unfold Flip; omega)).trans (min_le_left ..)
    omega
  exact tail_arith reg bad e.1 e.2 side

def Lead (n : ℕ) (s : ℕ → ℕ) (x y b : ℕ) (A : Cuts) :=
  Color (input n s) A x y ∧ b<A.card

theorem no_lead (ne : x≠y) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (na : ¬Lead n s x y H.card A) (nb : ¬Lead n s x y H.card B)
    (nc : ¬Lead n s x y H.card C) (nf : ¬Lead n s x y H.card F) : False := by
  let ok := GoodEnd n s x H.card J.card K.card
  let D' := D J.card K.card
  have classify {S : Cuts} (rule : Rule n s S) (no : ¬Lead n s x y H.card S) (lo : ¬ok S) :
      S.card ≤ max H.card D' ∧ (D'<S.card → Color (input n s) S x y) ∧ Sideways H.card J.card K.card u x S := by
    by_cases low : S.card≤H.card
    · exact ⟨le_max_of_le_left low,by
        intro high;by_contra k
        exact Nat.not_le_of_gt high (sideways tr ne rule k
          (fun t => lo ⟨(min_le_right ..).trans_lt high,t⟩)).1,.inl low⟩
    have e := sideways tr ne rule (fun k => no ⟨k,by omega⟩)
      (fun t => lo ⟨(min_le_left ..).trans_lt (Nat.lt_of_not_ge low),t⟩)
    exact ⟨le_max_of_le_right e.1,fun t => (Nat.not_le_of_gt t e.1).elim,e.2⟩
  have done {U V W S : Cuts} (cfg : Contest n s U V W S)
      (b : Loss G.card H.card J.card K.card U V W S)
      (n1 : ¬Lead n s x y H.card U) (n2 : ¬Lead n s x y H.card V)
      (n3 : ¬Lead n s x y H.card W) (n4 : ¬Lead n s x y H.card S)
      (small : ¬ok S) : False := by
    have e := classify cfg.f n4 small
    have hi {T L M : Cuts} (a : Contest n s T S L M)
        (z : Loss G.card H.card J.card K.card T S L M) (no : ¬Lead n s x y H.card T)
        (bound : D' + max H.card D'<T.card+S.card) : ok T := by
      have high : D'<T.card := by have := e.1;omega
      by_cases yes : Color (input n s) T x y
      · have m : T.card≤H.card := by by_contra h;exact no ⟨yes,by omega⟩
        have big : D'<S.card := by omega
        exact (Loss.distinct (bundle tr) tr.fx.symm a z yes (e.2.1 big)
          ((min_le_right ..).trans_lt high) ((min_le_right ..).trans_lt big) (.inl ne)).elim
      refine ⟨(min_le_right ..).trans_lt high,?_⟩
      by_contra h
      exact Nat.not_le_of_gt high (sideways tr ne a.a yes h).1
    exact three_tails tr ne cfg b (hi cfg.last.mid b.last.mid n1 b.last.mid.pair)
      (hi cfg.swap.last.mid b.swap.last.mid n2 b.swap.last.mid.pair) (hi cfg.mid.swap.last.mid b.mid.swap.last.mid n3 b.mid.swap.last.mid.pair) (.inr e.2.2)
  by_cases aa : ok A
  case neg => exact done a.swap.mid.last bad.swap.mid.last nb nc nf na aa
  by_cases bb : ok B
  case neg => exact done a.mid.last bad.mid.last na nc nf nb bb
  by_cases cc : ok C
  case neg => exact done a.last bad.last na nb nf nc cc
  by_cases ff : ok F
  · exact three_tails tr ne a bad aa bb cc (.inl ff)
  exact done a bad na nb nc nf ff
end BPE.Four
