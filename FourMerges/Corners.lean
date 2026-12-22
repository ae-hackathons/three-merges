import FourMerges.Boxes
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem shaveStrip {p : ℕ} (h : p≠z) (k : p≠Z)
    (m : u≠p ∧ u≠Z ∧ (u≠z ∨ v≠p)) :
    strip p z Z u v b c d ≤ b+2*d := by
  unfold strip
  apply le_trans (min_le_right ..)
  have safe {l} (a : l≠v ∧ (l≠u ∨ (p≠v ∧ Z≠v))) :
      min b (Cell u v l p c d + Cell u v l Z c d) ≤ 2*d := by
    apply le_trans (min_le_right ..)
    unfold Cell; split_ifs <;> omega
  by_cases e : p≠v
  · have := safe (l:=p) (by omega)
    omega
  · have := safe (l:=z) (by omega)
    omega

theorem midStrip {p : ℕ} (h : v≠p ∧ v≠z) (m : u=p ∨ u=Z) (k : p≠Z)
    (j : z≠Z) (l : u=Z ∨ v≠Z) : strip p z Z u v b c d ≤ 2*c+2*d := by
  unfold strip
  apply le_trans (min_le_right ..)
  have safe {a} (e : a=p ∨ a=z) : min b (Cell u v a p c d + Cell u v a Z c d) ≤ c+d := by
    apply le_trans (min_le_right ..)
    unfold Cell; split_ifs <;> omega
  have := safe (.inl rfl)
  have := safe (.inr rfl)
  omega

theorem Turn.corners (g : Turn n s G x y z Z b c d) (u v : ℕ) :
    let S := threshold x y Z u v b c d
    let m := min (strip y z Z u v b c d) (strip x z Z v u b c d)
    (m ≤ b+2*d ∧ S ≤ max b (D c d)) ∨ (m ≤ 2*c+2*d ∧ S ≤ max b (c+d)) := by
  have ne := g.ne
  have xf := g.xf
  have yf := g.yf
  have fx := g.fx
  have fy := g.fy
  have zf := g.diff
  dsimp only [threshold]; split
  · right
    refine ⟨?_,by omega⟩
    by_cases e : u=Z ∨ v≠Z
    · exact le_trans (min_le_left ..) (midStrip (by omega) (by omega) yf zf e)
    exact le_trans (min_le_right ..) (midStrip (by omega) (by omega) xf zf (by omega))
  · left
    refine ⟨?_,by omega⟩
    by_cases e : u≠y ∧ u≠Z ∧ (u≠z ∨ v≠y)
    · exact le_trans (min_le_left ..) (shaveStrip fy yf e)
    exact le_trans (min_le_right ..) (shaveStrip fx xf (by omega))

theorem Turn.outside (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (co : Color (after n s G z) A i j) (sp : Spaced (after n s G z) A)
    (l : i≠x) (r : j≠y) (f : i≠y ∨ j≠x)
    (a : (i=y ∨ i=z) ∧ j≠Z ∧ j≠z ∧ j≠x ∨ (j=x ∨ j=z) ∧ i≠Z ∧ i≠z ∧ i≠y) :
    A.card ≤ c ∧ ((u=y ∨ u=Z) ∧ (v=x ∨ v=Z) → A.card ≤ d) := by
  obtain ⟨e,k⟩ := still g.step2 co sp l r f
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have zf := g.diff
  have xf := g.xf
  have yf := g.yf
  refine ⟨g.last.cap _ _ _ e k,fun h => ?_⟩
  exact stillBound st cap e k (by omega) (by omega) (by omega)

set_option maxHeartbeats 900000 in
theorem Turn.sort (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (h : threshold x y Z u v b c d < A.card) :
    Special s n x y A ∨ Color (input n s) A x x ∨ Color (input n s) A y y := by
  obtain ⟨l,k,col⟩ := a.round.color
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have zf := g.diff
  have xf := g.xf
  have yf := g.yf
  have big : b < A.card := (le_max_left ..).trans_lt h
  obtain ⟨a',ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have hn : a' < n := (col a' ha).1
  have eq : s a'=l := (col a' ha).2.1
  have eq' : s (a'+1)=k := (col a' ha).2.2
  have lz : l≠z := eq ▸ g.fresh _ (by omega)
  have kz : k≠z := eq' ▸ g.fresh _ (by omega)
  have lf : l≠Z := eq ▸ g.new2 _ (by omega)
  have kf : k≠Z := eq' ▸ g.new2 _ (by omega)
  clear eq eq'
  by_cases m : Flip x y l k
  · exact .inl (specialOf col m)
  by_cases j : l=x ∧ k=x
  · obtain ⟨rfl,rfl⟩ := j; exact .inr (.inl col)
  by_cases j' : l=y ∧ k=y
  · obtain ⟨rfl,rfl⟩ := j'; exact .inr (.inr col)
  exfalso
  have f := m
  unfold Flip at f
  apply Nat.not_le_of_gt h
  by_cases p : l≠y ∧ k≠x
  · obtain ⟨e,k⟩ := still g.toRun.step col a.round.space p.1 p.2 (by omega)
    exact (g.tail.cap _ _ _ e k).trans (le_max_left ..)
  clear big h
  rcases split_pair g.toRun.step col a.round.space m with ⟨q,tw⟩|⟨q,tw⟩
  · have e := skipTwin g.step2 g.last ⟨.inl rfl,.inr kz⟩ tw (by omega) (by omega)
    unfold threshold; split
    · apply le_max_of_le_right
      refine le_min e ?_
      apply divide tw
      intro L R ca sa cb sb
      clear e
      have := (g.outside st cap ca sa (by omega) (by omega) (by omega) (by omega)).2 (by assumption)
      have := (g.outside st cap cb sb (by omega) (by omega) (by omega) (by omega)).1
      omega
    · exact e.trans (le_max_of_le_right (le_min le_rfl le_rfl))
  · have e := skipTwin g.step2 g.last ⟨.inr rfl,.inl lz⟩ tw (by omega) (by omega)
    unfold threshold; split
    · apply le_max_of_le_right
      refine le_min e ?_
      apply divide tw
      intro L R ca sa cb sb
      clear e
      have := (g.outside st cap ca sa (by omega) (by omega) (by omega) (by omega)).2 (by assumption)
      have := (g.outside st cap cb sb (by omega) (by omega) (by omega) (by omega)).1
      omega
    · exact e.trans (le_max_of_le_right (le_min le_rfl le_rfl))
end BPE.Four
