import FourMerges.ChainCosts
import FourMerges.ChainSort
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem Chain.joined (g : Chain n s G x y z q Z b c d) (st : Step g.w t J u v o) (cap : Cap t d)
    (re : Rewrite (after n s G z) g.w H y q Z)
    (ar : r ≤ G.card) (br : b ≤ r ∨ r=peak G.card b c d) :
    Limit n s r (Both n s y q) (joint G.card b c d (min G.card (strip y z Z u v b c d)) r) := by
  intro A e w
  have vcost {S : Cuts} (h : Color (input n s) S y q) : S.card ≤ min G.card (b+c) :=
    le_min (g.cap _ _ _ h (sepcol h g.ext.2.1.symm)) (g.yq h)
  by_cases m : b ≤ r
  · obtain ⟨sp,a,k⟩ := g.pooled m w
    rcases k with k|k|⟨p,e',col,l⟩
    · have := g.poolCost re sp a
      unfold joint; rw [ite_eq_left m]; omega
    · omega
    rcases e' with h|h <;> subst p
    · have line : Spaced (input n s) A := fun _ hi _ hj lt => interval (col _ hj).1 (sp _ hi _ hj lt)
      have := g.cap _ _ _ col line
      have := g.bb st cap col line
      unfold joint; rw [ite_eq_left m]; omega
    · have := vcost col; unfold joint; omega
  have eq := br.resolve_left m
  have c : Color (input n s) A y q := by
    clear ar
    induction w with
    | nil => simp [Color]
    | add _ t _ tag big ih =>
      rcases tag with col|col
      · have := t.round.third g.toRun
        have bound := (g.bb st cap col t.round.space).trans (min_le_left ..)
        unfold peak at eq
        omega
      exact fun i hi => (mem_union.mp hi).elim (ih _) (col _)
  have := vcost c
  have := w.mass
  unfold joint; rw [ite_eq_right m]; omega

theorem chain_left_four (tr : Trace n s G H J K x y z y q Z u v o i j w t)
    (ne : x ≠ y) (ext : Away x y z q) (xf : x ≠ Z) (yf : y ≠ Z) (qf : q ≠ Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g : Chain n s G x y z q Z H.card J.card K.card := ⟨bundle tr,ne,ext,xf,yf,qf⟩
  have st := tr.third.step
  have cap := tr.fourth.best
  let a := G.card
  let b := H.card
  let c := J.card
  let d := K.card
  let S := threshold q y Z u v b c d
  let h := peak a b c d
  let l := min a (strip y z Z u v b c d)
  let k := min a (rect x q z Z v u b c d)
  let R := min S h
  have big : A.card+B.card+C.card+F.card ≤ 4*G.card := by
    have := t1.round.third g.toRun
    have := t2.round.third g.toRun
    have := t3.round.third g.toRun
    have := t4.round.third g.toRun
    omega
  have ab' : b≤a := ab tr
  have bc' : c≤b := bc tr
  by_cases ta : D c d ≤ a
  case neg =>
    unfold D at ta
    change 9*_ ≤ 16*(a+b+c+d)
    change _ ≤ 4*a at big
    omega
  have lh : l ≤ h := min_le_min le_rfl (min_le_left ..)
  have kh : k ≤ h := min_le_min le_rfl (min_le_left ..)
  have sb : b ≤ S := le_max_left ..
  have ss : S ≤ max b (D c d) := max_le_max le_rfl (min_le_left ..)
  refine linkSmall ab' bc' ta big rfl lh kh sb ss ?_ ?_
  · have le : min l k ≤ min (strip y z Z u v b c d) (rect x q z Z v u b c d) :=
      min_le_min (min_le_right ..) (min_le_right ..)
    rcases g.corners u v with ⟨e,f⟩|⟨e,f⟩
    · exact .inl ⟨le.trans e,f⟩
    · exact .inr ⟨le.trans e,f⟩
  have ht : D c d ≤ h := by unfold h peak; unfold D at ta ⊢; omega
  have hi : min b (D c d) ≤ R := le_min ((min_le_left ..).trans sb) ((min_le_right ..).trans ht)
  have lo : floorC q y Z u v c d ≤ R := le_min (le_max_right ..) ((min_le_left ..).trans ht)
  have first : Limit n s R (Special s n x y) (a-R) := fun w => Stack.first (g.pay st cap) lo w
  have qy {S : Cuts} (co : Color (input n s) S q y) : S.card ≤ b := by
    have ex := ext
    unfold Away at ex
    exact stillBound g.toRun.step g.tail.cap co (sepcol co ex.2.1) ex.2.1 ne.symm (.inl ex.1)
  have qx {S : Cuts} (co : Color (input n s) S q x) : S.card ≤ k := by
    have sp := sepcol co ext.1
    exact le_min (g.cap _ _ _ co sp) (g.qx st cap co sp)
  have both : Limit n s R (Both n s y q) (joint a b c d l R) := g.joined (r:=R) st cap tr.second
    ((min_le_right ..).trans (min_le_left ..)) (by change b≤R ∨ R=h; unfold R; omega)
  exact total (splitLimit first (splitLimit (colorLimit qy) (splitLimit (colorLimit qx) both)))
    (fun t h => g.sort st cap t (hi.trans_lt h) (lo.trans_lt h)) t1 t2 t3 t4
end BPE.Four
