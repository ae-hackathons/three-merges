import FourMerges.ChainBound
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

open Reflect in
theorem chain_right_four (tr : Trace n s G H J K x y z q x Z u v o i j w t)
    (ne : x ≠ y) (ext : Away x y z q) (xf : x≠Z) (yf : y≠Z) (qf : q≠Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  have a : n ∉ A := fun h => Nat.lt_irrefl _ (t1.live n h).1
  have b : n ∉ B := fun h => Nat.lt_irrefl _ (t2.live n h).1
  have c : n ∉ C := fun h => Nat.lt_irrefl _ (t3.live n h).1
  have t1' := tile (notMem_empty _) t1
  have t3' := tile (by simp [a,b]) t3
  have t4' := tile (by simp [a,b,c]) t4
  rw [show back n ∅=∅ by simp [back]] at t1'
  simp only [join] at t3' t4'
  have h := chain_left_four (trace tr ne) ne.symm ⟨ext.2.1,ext.1,ext.2.2⟩ yf xf qf
    t1' (tile a t2) t3' t4'
  simpa only [size] using h

variable {p : ℕ}

theorem exhausted (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (dead : H.card = 0)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  have base : Limit n s (M H.card J.card K.card) (Special s n x y) (G.card-M H.card J.card K.card) :=
    fun w => Stack.first (basicPay (bundle tr)) le_rfl w
  have := total base (fun a b => basicSort (bundle tr) a b) t1 t2 t3 t4
  unfold M at this; omega

theorem different (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (a : 0<H.card) : ¬(p=x ∧ q=y) := by
  obtain ⟨i,hi⟩ := card_pos.mp a
  obtain ⟨⟨hn,no⟩,l,r⟩ := tr.second.choice.pair i hi
  rintro ⟨e,f⟩
  have fx := tr.fx
  have fy := tr.fy
  simp only [after] at l r
  split at l
  · omega
  rename_i rev
  split at r
  · omega
  exact rev ((tr.scan i hn (l.trans e) (r.trans f)).resolve_left no)

/-- Complete reduction. Any violation must use the first output in round two,
or start with a self-pair and reuse that letter in a mixed pair. -/
theorem counterexample_shape (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card) < 9*(A.card+B.card+C.card+F.card)) :
    p=z ∨ q=z ∨ (x=y ∧ (p=x ∨ q=x) ∧ p≠q) := by
  by_cases e : H.card=0
  · exact (Nat.not_le_of_gt fail (exhausted tr e t1 t2 t3 t4)).elim
  have pos : 0<H.card := by omega
  have dp := different tr pos
  have gp : 0<G.card := pos.trans_le (ab tr)
  obtain ⟨l,hl⟩ := card_pos.mp gp
  obtain ⟨k,hk⟩ := card_pos.mp pos
  have nl : l<n := (tr.first.pair _ hl).1
  have nk : k<n := (tr.second.choice.pair _ hk).1.1
  have xf : x≠Z := fun a => tr.fresh2 l (by omega) ((tr.first.pair _ hl).2.1.trans a)
  have yf : y≠Z := fun a => tr.fresh2 (l+1) (by omega) ((tr.first.pair _ hl).2.2.trans a)
  have pf : p≠Z := by
    have l := (tr.second.choice.pair _ hk).2.1
    have := tr.fresh2 k (by omega)
    have := tr.diff
    simp only [after] at l; split at l <;> omega
  have qf : q≠Z := by
    have r := (tr.second.choice.pair _ hk).2.2
    have := tr.fresh2 (k+1) (by omega)
    have := tr.diff
    simp only [after] at r; split at r <;> omega
  by_contra left
  apply Nat.not_le_of_gt fail
  by_cases both : Away x y z p ∧ Away x y z q
  · exact disjoint_four tr both.1 both.2 xf yf pf t1 t2 t3 t4
  unfold Away at both
  have ne : x≠y := by omega
  by_cases eq : p=x
  · subst p
    by_cases a : q=x
    · subst q; exact double_left_four tr ne yf xf t1 t2 t3 t4
    exact shared_left_four tr ne (by unfold Away; omega) xf t1 t2 t3 t4
  by_cases eq' : q=y
  · subst q
    by_cases a : p=y
    · subst p; exact double_right_four tr ne xf yf t1 t2 t3 t4
    exact shared_right_four tr ne (by unfold Away; omega) yf t1 t2 t3 t4
  by_cases h : p=y
  · subst p
    by_cases a : q=x
    · subst q; exact reverse_pair_four tr ne xf yf t1 t2 t3 t4
    exact chain_left_four tr ne (by unfold Away; omega) xf yf qf t1 t2 t3 t4
  have h' : q=x := by omega
  subst q
  exact chain_right_four tr ne (by unfold Away; omega) xf yf pf t1 t2 t3 t4

theorem distinct_first_four (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (ne : x≠y) (lp : p≠z) (rq : q≠z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_contra! fail
  have := counterexample_shape tr t1 t2 t3 t4 fail
  omega
end BPE.Four
