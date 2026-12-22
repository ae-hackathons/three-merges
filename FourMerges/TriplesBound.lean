import FourMerges.Triple
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


def HeavySelf (n : ℕ) (s : ℕ → ℕ) (x c d : ℕ) (A : Cuts) :=
  D c d<A.card ∧ Color (input n s) A x x

def FirstKind (n : ℕ) (s : ℕ → ℕ) (x z v : ℕ) (A : Cuts) :=
  v≠x ∧ v≠z ∧ Color (input n s) A v x
def LastKind (n : ℕ) (s : ℕ → ℕ) (x z u : ℕ) (A : Cuts) :=
  u≠x ∧ u≠z ∧ Color (input n s) A x u

structure LeanRule (n : ℕ) (s : ℕ → ℕ) (x z u v b c d : ℕ) (A : Cuts) : Prop where
  cap : A.card≤b+c
  wide : c+2*d<A.card → FirstKind n s x z v A ∨ LastKind n s x z u A
  narrow : b+2*d<A.card → (FirstKind n s x z v A ∧ u=x) ∨ (LastKind n s x z u A ∧ v=z)

variable (tr : Trace n s G H J K x x z z x Z u v o i j w t)
include tr

theorem outsideSelf (xf : x≠Z) (a : Rule n s A)
    (no : ¬HeavySelf n s x J.card K.card A) :
    LeanRule n s x z u v H.card J.card K.card A := by
  obtain ⟨_,ta⟩ := a
  have := bc tr
  by_cases low : A.card≤D J.card K.card
  · unfold D at low
    exact ⟨by omega,by intro;omega,by intro;omega⟩
  obtain ⟨l,r,co⟩ := ta.round.color
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : m<n := (co m hm).1
  have e : s m=l := (co m hm).2.1
  have h : s (m+1)=r := (co m hm).2.2
  have lz : l≠z := e ▸ tr.fresh _ (by omega)
  have lf : l≠Z := e ▸ tr.fresh2 _ (by omega)
  have rz : r≠z := h ▸ tr.fresh _ (by omega)
  have rf : r≠Z := h ▸ tr.fresh2 _ (by omega)
  clear e h
  have fl : ¬Flip x x l r := by
    intro f
    have eq : l=x ∧ r=x := f.elim id id
    exact no ⟨by omega,by rw [eq.1,eq.2] at co;exact co⟩
  let g := bundle tr
  by_cases ax : l=x
  · subst l
    have rx : r≠x := by unfold Flip at fl;omega
    rcases split_pair g.toRun.step co ta.round.space fl with ⟨m,_⟩|⟨_,tw⟩
    · exact (m rfl).elim
    have k := tripL tr rx rz rf xf tw
    have tag (e : r=u) : LastKind n s x z u A := e ▸ (show LastKind n s x z r A from ⟨rx,rz,co⟩)
    exact ⟨k.one,fun a => .inr (tag (k.two a)),fun a => .inr ⟨tag (k.three a).1,(k.three a).2⟩⟩
  by_cases bx : r=x
  · subst r
    rcases split_pair g.toRun.step co ta.round.space fl with ⟨_,tw⟩|⟨m,_⟩
    case inr => exact (m rfl).elim
    have k := tripR tr ax lz lf xf tw
    have tag (e : l=v) : FirstKind n s x z v A := e ▸ (show FirstKind n s x z l A from ⟨ax,lz,co⟩)
    exact ⟨k.one,fun a => .inl (tag (k.two a)),fun a => .inl ⟨tag (k.three a).1,(k.three a).2⟩⟩
  obtain ⟨k,p⟩ := still g.toRun.step co ta.round.space ax bx (.inl ax)
  exact (low (good g.step2 g.last k p (by unfold Flip;omega) ⟨lf,rf⟩)).elim

theorem rare (a : Contest n s A B C F) (bad : Loss G.card H.card J.card K.card A B C F) :
    (FirstKind n s x z v A → FirstKind n s x z v B → False) ∧
    (LastKind n s x z u A → LastKind n s x z u B → False) := by
  have aux {p q} (dif : p≠q) (ca : Color (input n s) A p q) (cb : Color (input n s) B p q) : False := by
    have co : Color (input n s) (A ∪ B) p q := fun i hi => (mem_union.mp hi).elim (ca i) (cb i)
    have := regularM (bundle tr) co (sepcol co dif) (by unfold Flip;omega)
    rw [card_union_of_disjoint a.ab.sep] at this
    have := bad.pair
    unfold M at *
    omega
  exact ⟨fun e f => aux e.1 e.2.2 f.2.2,fun e f => aux e.1.symm e.2.2 f.2.2⟩

theorem threeRegular (xf : x≠Z) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (pa : ¬HeavySelf n s x J.card K.card A) (pb : ¬HeavySelf n s x J.card K.card B)
    (pc : ¬HeavySelf n s x J.card K.card C) : False := by
  have ca := outsideSelf tr xf a.a pa
  have cb := outsideSelf tr xf a.b pb
  have cc := outsideSelf tr xf a.c pc
  have ab := rare tr a bad
  have ac := rare tr a.mid bad.mid
  have bc := rare tr a.swap.mid bad.swap.mid
  have low : A.card≤J.card+2*K.card ∨ B.card≤J.card+2*K.card ∨ C.card≤J.card+2*K.card := by
    by_contra! k
    rcases ca.wide k.1 with aa|aa <;> rcases cb.wide k.2.1 with bb|bb <;>
      rcases cc.wide k.2.2 with dd|dd
    all_goals first | exact ab.1 aa bb | exact ab.2 aa bb | exact ac.1 aa dd |
      exact ac.2 aa dd | exact bc.1 bb dd | exact bc.2 bb dd
  have two {A B : Cuts} (a : LeanRule n s x z u v H.card J.card K.card A)
      (b : LeanRule n s x z u v H.card J.card K.card B)
      (distinct : (FirstKind n s x z v A → FirstKind n s x z v B → False) ∧
        (LastKind n s x z u A → LastKind n s x z u B → False)) :
      A.card≤H.card+2*K.card ∨ B.card≤H.card+2*K.card := by
    by_contra! hi
    rcases a.narrow hi.1 with ⟨p,l⟩|⟨p,l⟩ <;> rcases b.narrow hi.2 with ⟨q,r⟩|⟨q,r⟩
    · exact distinct.1 p q
    · exact q.1 l
    · exact p.1 r
    · exact distinct.2 p q
  have s1 := two ca cb ab
  have s2 := two ca cc ac
  have s3 := two cb cc bc
  have e1 := ca.cap
  have e2 := cb.cap
  have e3 := cc.cap
  have f := bad.four
  have l : A.card+B.card+C.card+F.card≤G.card+2*H.card+3*J.card+2*K.card := by omega
  have m : A.card+B.card+C.card+F.card≤G.card+3*H.card+J.card+4*K.card := by omega
  have k : A.card+B.card+C.card+F.card≤G.card+3*H.card+3*J.card := by omega
  clear s1 s2 s3 low
  obtain ⟨_,_,_,_,_,_,_⟩ := bad
  omega
end BPE.Four
