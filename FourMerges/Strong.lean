import FourMerges.Costs
import FourMerges.Model
namespace BPE.Four
open Finset
variable {A B C F G H J K : Cuts} {n x y z p q Z b c d u v o i j : ℕ} {s : ℕ → ℕ}
  {t w : Row}

theorem pairwise (g : Two n s G x y z p q Z b c d) (ab' : b ≤ G.card)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (fx : x ≠ Z) (fy : y ≠ Z) (fp : p ≠ Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+b+c+d) := by
  let h := W G.card b c
  have ha : h ≤ G.card := min_le_left _ _
  have hb : h ≤ 2*b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc : h ≤ 4*c := le_trans (min_le_right _ _) (min_le_right _ _)
  have big : A.card+B.card+C.card+F.card ≤ 4*G.card := by
    have := t1.round.third g.toRun
    have := t2.round.third g.toRun
    have := t3.round.third g.toRun
    have := t4.round.third g.toRun
    omega
  have box {i j l r : ℕ} : Box g.w i j l r c := fun _ _ co sp => g.last.cap _ _ _ co sp
  have lcap {S : Cuts} (co : Color (input n s) S y p) : S.card ≤ h := by
    have a := g.left2
    unfold Away at a
    have sp := sepcol co (by omega)
    have := g.cap _ _ _ co sp
    have e := regular g.toRun co sp (by unfold Flip; omega)
    have := crossLeft g co box
    change S.card ≤ W G.card b c
    unfold W; unfold D at e; omega
  have rcap {S : Cuts} (co : Color (input n s) S q x) : S.card ≤ h := by
    have a := g.right2
    unfold Away at a
    have sp := sepcol co (by omega)
    have := g.cap _ _ _ co sp
    have e := regular g.toRun co sp (by unfold Flip; omega)
    have := crossRight g co box
    change S.card ≤ W G.card b c
    unfold W; unfold D at e; omega
  by_cases un : u=p ∨ u=Z
  · by_cases vn : v=q ∨ v=Z
    · let m := min h (2*c+2*d)
      have lim {S : Cuts} (col : Color (input n s) S y p) : S.card ≤ m :=
        le_min (lcap col) (inside g st cap fy fp un vn col)
      refine tally ab' g.mono big ha hb hc (show m ≤ h from min_le_left ..) ?_
        (.inr ⟨min_le_right ..,?_⟩)
      · intro R l
        exact budget g l lim rcap t1 t2 t3 t4
      · let R := max b (2*d)
        have e : Limit n s R (Special s n x y) (G.card-R) :=
          fun st' => Stack.first (insidePay g st cap fx fy un vn) (le_max_right ..) st'
        have est := total (splitLimit e (splitLimit (colorLimit lim) (colorLimit rcap)))
          (fun a r => insideSort g st cap un vn a r) t1 t2 t3 t4
        unfold Cost
        rw [Nat.sub_eq_zero_of_le (le_max_left b (2*d)),Nat.mul_zero,Nat.zero_add]
        exact est
    · let m := min h (b+2*d)
      have lim {S : Cuts} (col : Color (input n s) S q x) : S.card ≤ m :=
        le_min (rcap col) (shaveRight g st cap fx (not_or.mp vn) col)
      refine tally ab' g.mono big ha hb hc (show m ≤ h from min_le_left ..) ?_
        (.inl (min_le_right ..))
      intro R l
      unfold Cost
      rw [Nat.add_comm (m-R)]
      exact budget g l lcap lim t1 t2 t3 t4
  · let m := min h (b+2*d)
    have lim {S : Cuts} (col : Color (input n s) S y p) : S.card ≤ m :=
      le_min (lcap col) (shaveLeft g st cap fy (not_or.mp un) col)
    refine tally ab' g.mono big ha hb hc (show m ≤ h from min_le_left ..) ?_
      (.inl (min_le_right ..))
    intro R l
    exact budget g l lim rcap t1 t2 t3 t4

/-- Only the first two greedy choices need separate operands. -/
theorem disjoint_four (r : Trace n s G H J K x y z p q Z u v o i j w t)
    (lp : Away x y z p) (lq : Away x y z q)
    (fx : x ≠ Z) (fy : y ≠ Z) (fp : p ≠ Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B)
    (t3 : Tile n s (A ∪ B) C) (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g : Two n s G x y z p q Z H.card J.card K.card := ⟨bundle r,lp,lq⟩
  exact pairwise g (ab r) r.third.step r.fourth.best fx fy fp t1 t2 t3 t4
end BPE.Four
