import FourMerges.Extension
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

def Light (n : ℕ) (s : ℕ → ℕ) (x y q u v b c d : ℕ) (A : Cuts) :=
  (A.card≤b ∧ (D c d<A.card → Color (input n s) A x y)) ∨
  (A.card≤D c d ∧ (u=x ∨ u=q → A.card≤c+d) ∧ (u=y → v=q → A.card≤4*d))

def LinkCost (n : ℕ) (s : ℕ → ℕ) (x y q u v b c d : ℕ) (A : Cuts) :=
  min b (D c d)<A.card ∧ Color (input n s) A y q ∧
  A.card≤b+c ∧ (u=x → A.card≤b+d) ∧ (u≠q → ¬(u=y ∧ v=q) → A.card≤b+2*d)

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr

theorem noReturn (ne : x≠y) (ux : u=x) (vy : v=y) : J.card=0 := by
  by_contra e
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<J.card by omega)
  obtain ⟨li,l,r⟩ := tr.third.choice.pair _ hm
  have ⟨⟨hn,g⟩,_⟩ := (tr.second.live m).mp li
  have p := tr.second.step.left m li
  have h := tr.second.step.right m li
  have a := tr.fx
  have b := tr.fy
  have := ab tr; have := bc tr
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<G.card by omega)
  have lt : k<n := (tr.first.pair k hk).1
  have lx : x≠Z := fun e => tr.fresh2 k (by omega) ((tr.first.pair k hk).2.1.trans e)
  have ly : y≠Z := fun e => tr.fresh2 (k+1) (by omega) ((tr.first.pair k hk).2.2.trans e)
  have pl : (after n s G z).L m=x := by omega
  have pr : (after n s G z).R m=y := by omega
  simp only [after] at pl pr
  exact g ((bundle tr).toRun.forced ne hn (by split at pl <;> omega) (by split at pr <;> omega))

theorem outsideColumn (ne : x≠y) (ext : Away x y z q) (a : Rule n s A)
    (no : ¬Lead n s x y H.card A) (small : ¬GoodEnd n s x H.card J.card K.card A) :
    Light n s x y q u v H.card J.card K.card A ∨ LinkCost n s x y q u v H.card J.card K.card A := by
  by_cases low : A.card≤min H.card (D J.card K.card)
  · exact .inl (.inl ⟨by omega,by intro;omega⟩)
  by_cases e : Color (input n s) A x y
  · exact .inl (.inl ⟨by by_contra! h;exact no ⟨e,h⟩,fun _ => e⟩)
  let g := bundle tr
  obtain ⟨_,t'⟩ := a
  obtain ⟨l,r,co⟩ := t'.round.color
  have sp := t'.round.space
  have rx : r≠x := by rintro rfl;exact small ⟨by omega,l,co⟩
  have diff : ¬ Flip x y l r := by
    rintro (⟨f,h⟩|⟨_,f⟩)
    · rw [f,h] at co;exact e co
    exact rx f
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : m<n := (co m hm).1
  have h : s m=l := (co m hm).2.1
  have f : s (m+1)=r := (co m hm).2.2
  have rz : r≠z := f ▸ tr.fresh _ (by omega)
  have lz : l≠z := h ▸ tr.fresh _ (by omega)
  have rf : r≠Z := f ▸ tr.fresh2 _ (by omega)
  have lf : l≠Z := h ▸ tr.fresh2 _ (by omega)
  clear h f
  have fy := tr.fy
  obtain ⟨qx,qy,qz⟩ := ext
  by_cases h : l=y
  case neg =>
    obtain ⟨ca,sa⟩ := still g.toRun.step co sp h rx (by unfold Flip at diff;omega)
    have := good g.step2 g.last ca sa (by unfold Flip;omega) ⟨lf,rf⟩
    exact .inl (.inl ⟨g.tail.cap _ _ _ ca sa,by intro;omega⟩)
  subst l
  rcases split_pair g.toRun.step co sp diff with ⟨m,_⟩|⟨_,tw⟩
  · exact (m rfl).elim
  by_cases eq : r=q
  · subst r
    right
    refine ⟨by omega,co,?_,?_,?_⟩
    · apply divide tw
      intro L M a b c d
      obtain ⟨ka,sa⟩ := still tr.second.step a b (by omega) qz (by omega)
      have := tr.third.choice.best _ _ _ ka sa
      have := tr.second.choice.best _ _ _ c d
      omega
    · intro ux
      apply divide tw
      intro L M a b c d
      obtain ⟨ka,sa⟩ := still tr.second.step a b (by omega) qz (by omega)
      have := tr.second.choice.best _ _ _ c d
      by_cases vy : v=y
      · have := noReturn tr ne ux vy
        have := tr.third.choice.best _ _ _ ka sa; omega
      have := stillBound tr.third.step tr.fourth.best ka sa (by omega) (by omega) (by omega)
      omega
    intro neq miss
    apply divide tw
    intro L M a b c d
    obtain ⟨ka,sa⟩ := still tr.second.step a b (by omega) qz (by omega)
    have := tr.second.choice.best _ _ _ c d
    have := ordinary tr.third.step tr.fourth.best ka sa (by unfold Flip;omega)
    omega
  have cap := skipTwin g.step2 g.last ⟨.inr rfl,.inl fy⟩ tw (by omega) (by omega)
  refine .inl (.inr ⟨cap,?_,?_⟩)
  · intro ux
    apply divide tw
    intro L M a b c d
    obtain ⟨ka,sa⟩ := still tr.second.step a b (by omega) rz (by omega)
    obtain ⟨kb,sb⟩ := still tr.second.step c d (by omega) rz (by omega)
    have := tr.third.choice.best _ _ _ ka sa
    have := tr.third.choice.best _ _ _ kb sb
    have := tr.fx
    by_cases vy : y=v
    · have := stillBound tr.third.step tr.fourth.best kb sb (by omega) (by omega) (by omega)
      omega
    have := stillBound tr.third.step tr.fourth.best ka sa (by omega) (by omega) (by omega)
    omega
  intro uy vq
  apply divide tw
  intro L M a b c d
  obtain ⟨ka,sa⟩ := still tr.second.step a b (by omega) rz (by omega)
  obtain ⟨kb,sb⟩ := still tr.second.step c d (by omega) rz (by omega)
  have := ordinary tr.third.step tr.fourth.best ka sa (by unfold Flip;omega)
  have := ordinary tr.third.step tr.fourth.best kb sb (by unfold Flip;omega)
  omega
end BPE.Four

