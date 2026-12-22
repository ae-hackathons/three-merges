import FourMerges.RightColumn
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


def Ends (n : ℕ) (s : ℕ → ℕ) (x : ℕ) (A : Cuts) :=
    ∃ l, Color (input n s) A l x

def Sideways (b c d u x : ℕ) (A : Cuts) :=
  A.card ≤ b ∨ (A.card ≤ D c d ∧ (u=x → A.card≤c+d))

variable (tr : Trace n s G H J K x y z z x Z u v o i j w t)
include tr
theorem sideways (ne : x≠y) (a : Rule n s A) (no : ¬ Color (input n s) A x y)
    (end' : ¬Ends n s x A) :
    A.card≤D J.card K.card ∧ Sideways H.card J.card K.card u x A := by
  let g := bundle tr
  obtain ⟨_,tile⟩ := a
  obtain ⟨l,r,co⟩ := tile.round.color
  have sp := tile.round.space
  have rx : r≠x := by rintro rfl;exact end' ⟨l,co⟩
  have diff : ¬ Flip x y l r := by
    rintro (⟨e,f⟩|⟨_,e⟩)
    · exact no (e ▸ f ▸ co)
    exact rx e
  by_cases empty : A=∅
  · simp [empty,Sideways]
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have hn : m<n := (co m hm).1
  have h : s m=l := (co m hm).2.1
  have e : s (m+1)=r := (co m hm).2.2
  have rz : r≠z := e ▸ tr.fresh _ (by omega)
  have lz : l≠z := h ▸ tr.fresh _ (by omega)
  have rf : r≠Z := e ▸ tr.fresh2 _ (by omega)
  have lf : l≠Z := h ▸ tr.fresh2 _ (by omega)
  clear h e
  have fx := tr.fx
  have fy := tr.fy
  by_cases h' : l=y
  case neg =>
    obtain ⟨a,b⟩ := still g.toRun.step co sp h' rx (by unfold Flip at diff;omega)
    exact ⟨good g.step2 g.last a b (by unfold Flip;omega) ⟨lf,rf⟩,.inl (g.tail.cap _ _ _ a b)⟩
  subst l
  rcases split_pair g.toRun.step co sp diff with ⟨m,_⟩|⟨_,tw⟩
  · exact (m rfl).elim
  have cap := skipTwin g.step2 g.last ⟨.inr rfl,.inl fy⟩ tw (by omega) (by omega)
  refine ⟨cap,.inr ⟨cap,?_⟩⟩
  intro eq
  apply divide tw
  intro L M a b c d
  obtain ⟨ka,sa⟩ := still tr.second.step a b (by omega) rz (by omega)
  obtain ⟨kb,sb⟩ := still tr.second.step c d (by omega) rz (by omega)
  have ca := tr.third.choice.best _ _ _ ka sa
  have cb := tr.third.choice.best _ _ _ kb sb
  by_cases l : y=v
  · have := stillBound tr.third.step tr.fourth.best kb sb (by omega) (by omega) (by omega)
    omega
  have := stillBound tr.third.step tr.fourth.best ka sa l (by omega) (by omega)
  omega

omit tr in
theorem tail_arith {a : ℕ} (reg : A.card+B.card+C.card≤2*a+2*b) (bad : Loss a b c d A B C F)
    (first : A.card+B.card+C.card≤a+b+(c+3*min c (2*d)))
    (second : u≠x → A.card+B.card+C.card≤a+b+(2*c+2*min c d))
    (side : Sideways b c d u x F) : False := by
  obtain ⟨l,t,e,f,h,k,m⟩ := bad
  have big : A.card+B.card+C.card+F.card≤4*a := by omega
  have cases {U : ℕ} (b1 : 16*(a+b+c+d)<9*U) (b2 : U≤a+6*b) (b3 : U≤4*a)
      (low : (U ≤ a+2*b+4*c ∧ U ≤ a+2*b+c+6*d) ∨
        (U ≤ a+b+5*c+d ∧ U ≤ a+b+2*c+7*d ∧ U≤2*a+2*b+c+d) ∨
        (U ≤ a+b+4*c+2*d ∧ U ≤ a+b+3*c+4*d)) : False := by
    clear l t e f h k m reg first second side big
    rcases low with v|v|v <;> omega
  apply cases l t big
  clear l t e f h k m big
  unfold Sideways D at side
  rcases side with p|⟨q,z⟩
  · left;omega
  right
  by_cases neq : u=x
  · have := z neq;left; omega
  have := second neq;right;omega
end BPE.Four
