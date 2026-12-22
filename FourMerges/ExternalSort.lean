import FourMerges.ExternalCount
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem sortFour {a' : ℕ} {L Q R : Cuts → Prop}
    (light : ∀ {A B C F}, Contest n s A B C F → Loss a' b c d A B C F → Q A → Q B → False)
    (link : ∀ {A B C F}, Contest n s A B C F → Loss a' b c d A B C F → R A → R B → False)
    (cols : ∀ {A B C F}, Contest n s A B C F → Loss a' b c d A B C F → L A → L B → L C →
      (L F ∨ Q F ∨ R F) → False)
    (two : ∀ {A B C F}, Contest n s A B C F → Loss a' b c d A B C F → L A → L B → R C → Q F → False)
    (a : Contest n s A B C F) (b : Loss a' b c d A B C F)
    (t0 : L A ∨ Q A ∨ R A) (t1 : L B ∨ Q B ∨ R B) (t2 : L C ∨ Q C ∨ R C)
    (t3 : L F ∨ Q F ∨ R F) : False := by
  rcases t0 with h0|h0|h0
  · rcases t1 with h1|h1|h1
    · rcases t2 with h2|h2|h2
      · rcases t3 with h3|h3|h3
        · exact cols a b h0 h1 h2 (.inl h3)
        · exact cols a b h0 h1 h2 (.inr (.inl h3))
        · exact cols a b h0 h1 h2 (.inr (.inr h3))
      · rcases t3 with h3|h3|h3
        · exact cols a.last b.last h0 h1 h3 (.inr (.inl h2))
        · exact light a.mid.swap.last.mid b.mid.swap.last.mid h2 h3
        · exact two a.last b.last h0 h1 h3 h2
      · rcases t3 with h3|h3|h3
        · exact cols a.last b.last h0 h1 h3 (.inr (.inr h2))
        · exact two a b h0 h1 h2 h3
        · exact link a.mid.swap.last.mid b.mid.swap.last.mid h2 h3
    · rcases t2 with h2|h2|h2
      · rcases t3 with h3|h3|h3
        · exact cols a.mid.last b.mid.last h0 h2 h3 (.inr (.inl h1))
        · exact light a.swap.last.mid b.swap.last.mid h1 h3
        · exact two a.mid.last b.mid.last h0 h2 h3 h1
      · exact light a.swap.mid b.swap.mid h1 h2
      · rcases t3 with h3|h3|h3
        · exact two a.last.mid.last b.last.mid.last h0 h3 h2 h1
        · exact light a.swap.last.mid b.swap.last.mid h1 h3
        · exact link a.mid.swap.last.mid b.mid.swap.last.mid h2 h3
    · rcases t2 with h2|h2|h2
      · rcases t3 with h3|h3|h3
        · exact cols a.mid.last b.mid.last h0 h2 h3 (.inr (.inr h1))
        · exact two a.mid b.mid h0 h2 h1 h3
        · exact link a.swap.last.mid b.swap.last.mid h1 h3
      · rcases t3 with h3|h3|h3
        · exact two a.last.mid b.last.mid h0 h3 h1 h2
        · exact light a.mid.swap.last.mid b.mid.swap.last.mid h2 h3
        · exact link a.swap.last.mid b.swap.last.mid h1 h3
      · exact link a.swap.mid b.swap.mid h1 h2
  · rcases t1 with h1|h1|h1
    · rcases t2 with h2|h2|h2
      · rcases t3 with h3|h3|h3
        · exact cols a.swap.mid.last b.swap.mid.last h1 h2 h3 (.inr (.inl h0))
        · exact light a.last.mid b.last.mid h0 h3
        · exact two a.swap.mid.last b.swap.mid.last h1 h2 h3 h0
      · exact light a.mid b.mid h0 h2
      · rcases t3 with h3|h3|h3
        · exact two a.swap.last.mid.last b.swap.last.mid.last h1 h3 h2 h0
        · exact light a.last.mid b.last.mid h0 h3
        · exact link a.mid.swap.last.mid b.mid.swap.last.mid h2 h3
    · exact light a b h0 h1
    · rcases t2 with h2|h2|h2
      · rcases t3 with h3|h3|h3
        · exact two a.mid.swap.last.mid.last b.mid.swap.last.mid.last h2 h3 h1 h0
        · exact light a.last.mid b.last.mid h0 h3
        · exact link a.swap.last.mid b.swap.last.mid h1 h3
      · exact light a.mid b.mid h0 h2
      · exact link a.swap.mid b.swap.mid h1 h2
  · rcases t1 with h1|h1|h1
    · rcases t2 with h2|h2|h2
      · rcases t3 with h3|h3|h3
        · exact cols a.swap.mid.last b.swap.mid.last h1 h2 h3 (.inr (.inr h0))
        · exact two a.swap.mid b.swap.mid h1 h2 h0 h3
        · exact link a.last.mid b.last.mid h0 h3
      · rcases t3 with h3|h3|h3
        · exact two a.swap.last.mid b.swap.last.mid h1 h3 h0 h2
        · exact light a.mid.swap.last.mid b.mid.swap.last.mid h2 h3
        · exact link a.last.mid b.last.mid h0 h3
      · exact link a.mid b.mid h0 h2
    · rcases t2 with h2|h2|h2
      · rcases t3 with h3|h3|h3
        · exact two a.mid.swap.last.mid b.mid.swap.last.mid h2 h3 h0 h1
        · exact light a.swap.last.mid b.swap.last.mid h1 h3
        · exact link a.last.mid b.last.mid h0 h3
      · exact light a.swap.mid b.swap.mid h1 h2
      · exact link a.mid b.mid h0 h2
    · exact link a b h0 h1

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr
theorem external_needs_lead (ne : x≠y) (ext : Away x y z q)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card)<9*(A.card+B.card+C.card+F.card)) :
    Lead n s x y H.card A ∨ Lead n s x y H.card B ∨
    Lead n s x y H.card C ∨ Lead n s x y H.card F := by
  by_contra! no
  have a := contest t1 t2 t3 t4
  have b := loss (bundle tr) t1 t2 t3 t4 fail
  let L := GoodEnd n s x H.card J.card K.card
  let Q := Light n s x y q u v H.card J.card K.card
  let R := LinkCost n s x y q u v H.card J.card K.card
  have ty {S : Cuts} (g : Rule n s S) (e : ¬Lead n s x y H.card S) : L S ∨ Q S ∨ R S :=
    or_iff_not_imp_left.mpr (outsideColumn tr ne ext g e)
  refine sortFour (L:=L) (Q:=Q) (R:=R) ?_ ?_ (threeColumns tr ne ext) (twoColumns tr ne ext)
    a b (ty a.a no.1) (ty a.b no.2.1) (ty a.c no.2.2.1) (ty a.f no.2.2.2)
  · intro A B C F g k l r
    have := k.pair
    rcases l with ⟨h,p⟩|⟨h,_⟩ <;> rcases r with ⟨j,f⟩|⟨j,_⟩
    · exact Loss.distinct (bundle tr) ext.2.2.symm g k (p (by omega)) (f (by omega))
        (by omega) (by omega) (.inl ne)
    all_goals omega
  intro A B C F g k l r
  exact Loss.distinct (bundle tr) ext.2.2.symm g k l.2.1 r.2.1 l.1 r.1 (.inl ne)
end BPE.Four

