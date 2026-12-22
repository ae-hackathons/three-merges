import FourMerges.Budget
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem turnNumbers {a U h S m : ℕ} (big : U ≤ 4*a) (sml : U ≤ 3*a+S)
    (a6 : U ≤ a+6*b)
    (ha : h≤a) (hb : h≤2*b) (hc : h≤2*D c d)
    (ma : m≤h)
    (corner : (m≤b+2*d ∧ S≤max b (D c d)) ∨ (m≤2*c+2*d ∧ S≤max b (c+d)))
    (bound : U≤2*a+h ∨ U≤a+h+max (b+c) m+S) :
    9*U ≤ 16*(a+b+c+d) := by
  unfold D at *
  rcases bound with bound|bound
  · omega
  rcases corner with ⟨l,k⟩|⟨l,k⟩
  · by_cases s : S≤b <;> by_cases e : b+c≤m <;> omega
  · by_cases s : S≤b <;> by_cases e : b+c≤m <;> omega

theorem Turn.small (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (small : let S := threshold x y Z u v b c d
             ¬(S < A.card ∧ S < B.card ∧ S < C.card ∧ S < F.card)) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+b+c+d) := by
  let h := peak G.card b c d
  let m₁ := min G.card (strip x z Z v u b c d)
  let m₂ := min G.card (strip y z Z u v b c d)
  let m := min m₁ m₂
  let S := threshold x y Z u v b c d
  let U := A.card+B.card+C.card+F.card
  have mono := g.mono
  have ne := g.ne
  have fx := g.fx
  have fy := g.fy
  have pay := openPay g.toFourRun (by unfold Open; omega)
  have big : U ≤ 4*G.card := by
    have := t1.round.third g.toRun
    have := t2.round.third g.toRun
    have := t3.round.third g.toRun
    have := t4.round.third g.toRun
    unfold U; omega
  have a6 : U ≤ G.card+6*b := by
    have base : Limit n s (M b c d) (Special s n x y) (G.card-M b c d) :=
      fun w => Stack.first (basicPay g.toFourRun) le_rfl w
    have est := total base (fun a b => basicSort g.toFourRun a b) t1 t2 t3 t4
    change U ≤ _ at est
    have : M b c d ≤ 2*b := min_le_left ..
    omega
  have short : U ≤ 3*G.card+S := shortArith small (t1.round.third g.toRun)
    (t2.round.third g.toRun) (t3.round.third g.toRun) (t4.round.third g.toRun)
  have xh : m₁ ≤ h := min_le_min le_rfl (min_le_left ..)
  have yh : m₂ ≤ h := min_le_min le_rfl (min_le_left ..)
  have ha : h ≤ G.card := min_le_left ..
  have mm : m ≤ min (strip y z Z u v b c d) (strip x z Z v u b c d) :=
    le_min ((min_le_right ..).trans (min_le_right ..)) ((min_le_left ..).trans (min_le_right ..))
  refine turnNumbers big short a6 ha ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..)) (show m≤h from (min_le_left ..).trans xh) ?_ ?_
  · rcases g.corners u v with ⟨e,k⟩|⟨e,k⟩
    · exact .inl ⟨mm.trans e,k⟩
    · exact .inr ⟨mm.trans e,k⟩
  by_cases l : h < b+c
  · have est := account (specialBudget g.toFourRun pay l) t1 t2 t3 t4
      (g.allSort st cap t1) (g.allSort st cap t2) (g.allSort st cap t3) (g.allSort st cap t4)
    have res : U ≤ 3*h+min h S+max ((G.card-h)+(b+c-h)) (2*G.card-3*h) :=
      est.trans (Nat.add_le_add (clip small) le_rfl)
    clear est small
    omega
  let R := max (b+c) m
  have br : b≤R := by unfold R; omega
  have sr : S≤R := by
    have ss : S ≤ max b (D c d) := max_le_max le_rfl (min_le_left ..)
    have sc : D c d ≤ 2*c := min_le_left ..
    unfold R; omega
  have first : Limit n s R (Special s n x y) (G.card-R) :=
    fun w => Stack.first pay (le_max_left ..) w
  have aa : Limit n s R (fun T => Color (input n s) T x x) (m₁-R) :=
    g.selfBound br (by unfold Flip; omega) _ (g.aa st cap)
  have bb : Limit n s R (fun T => Color (input n s) T y y) (m₂-R) :=
    g.selfBound br (by unfold Flip; omega) _ (g.bb st cap)
  have cl {P T : Cuts} (a : Tile n s P T) (e : R<T.card) := g.sort st cap a (sr.trans_lt e)
  have est := account (splitLimit first (splitLimit aa bb)) t1 t2 t3 t4
    (cl t1) (cl t2) (cl t3) (cl t4)
  have res : U ≤ 3*R+min R S+((G.card-R)+((m₁-R)+(m₂-R))) :=
    est.trans (Nat.add_le_add (clip small) le_rfl)
  clear est small
  right
  have le : m₁ ≤ R ∨ m₂ ≤ R := by unfold R m; omega
  have hr : R ≤ h := max_le (by omega) ((min_le_left ..).trans xh)
  change U ≤ G.card+h+R+S
  omega
end BPE.Four
