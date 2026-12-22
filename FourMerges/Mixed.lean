import FourMerges.StockCost
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p : ℕ}

/-- A violating comparator must clear all three thresholds on *every* rule. -/
def Tall (c d k : ℕ) := 10*c+4*d < 9*k ∧ 3*c+2*d < 3*k ∧ 2*d < k

theorem tall_arith {a U k : ℕ} (fails : 16*(a+b+c+d)<9*U)
    (four : U≤4*a) (short : U≤3*a+k)
    (budget : U≤3*M b c d+k+(a-M b c d))
    (_bc : c≤b) : Tall c d k := by
  have l : M b c d ≤ 2*b := min_le_left ..
  have m : M b c d ≤ b+c+2*d := by unfold M D; omega
  have m' : M b c d ≤ b+2*c := by unfold M D; omega
  have cost : U ≤ a+2*M b c d+k := by omega
  unfold Tall
  omega

def Touched (x y z p q l r : ℕ) :=
    (l=x ∧ r=y) ∨ l=y ∨ r=x ∨ (p=z ∧ l=q) ∨ (q=z ∧ r=p)

theorem affected (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (alt : p=z ∨ q=z) (a : Tile n s P A) (high : J.card < A.card) :
    ∃ l r, Color (input n s) A l r ∧ Touched x y z p q l r := by
  obtain ⟨l,r,co⟩ := a.round.color
  refine ⟨l,r,co,?_⟩
  by_contra bad
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : k<n := (co k hk).1
  have e : s k=l := (co k hk).2.1
  have f : s (k+1)=r := (co k hk).2.2
  have lz : l≠z := e ▸ tr.fresh _ (by omega)
  have rz : r≠z := f ▸ tr.fresh _ (by omega)
  unfold Touched at bad
  obtain ⟨ca,sa⟩ := still (bundle tr).toRun.step co a.round.space (by omega) (by omega) (by omega)
  exact Nat.not_le_of_gt high (stillBound tr.second.step tr.third.choice.best ca sa
    (by omega) (by omega) (by omega))

theorem priority_excludes (tr : Trace n s G H J K x x z x z Z u v o i j w t) :
    H.card=0 := by
  by_contra e
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<H.card by omega)
  obtain ⟨⟨m,r⟩,l,f⟩ := tr.second.choice.pair _ hk
  have := tr.fx
  simp only [after] at l f
  split at l
  · omega
  rename_i p
  apply p
  have b : s (k+1)=x := by
    split at f
    · exact (tr.first.pair _ (by assumption)).2.1
    have := tr.fresh (k+1) (by omega)
    omega
  exact (tr.scan k m l b).resolve_left r

def Obstacle (n : ℕ) (s : ℕ → ℕ) (x y z p q c d : ℕ) (A : Cuts) :=
    Tall c d A.card ∧ ∃ l r, Color (input n s) A l r ∧ Touched x y z p q l r

theorem mixed_obstruction (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card) < 9*(A.card+B.card+C.card+F.card)) :
    ((p=z ∧ q≠z) ∨ (q=z ∧ p≠z ∧ (x≠y ∨ p≠x))) ∧
    ∀ S, S=A ∨ S=B ∨ S=C ∨ S=F → Obstacle n s x y z p q J.card K.card S := by
  have side := one_new_required tr t1 t2 t3 t4 fail
  constructor
  · rcases side with m|⟨r,l⟩
    · exact .inl m
    refine .inr ⟨r,l,?_⟩
    by_contra! eq
    obtain ⟨rfl,rfl⟩ := eq
    subst q
    exact Nat.not_le_of_gt fail (exhausted tr (priority_excludes tr) t1 t2 t3 t4)
  let g := bundle tr
  let R := M H.card J.card K.card
  have a := t1.round.third g.toRun
  have b := t2.round.third g.toRun
  have c := t3.round.third g.toRun
  have d := t4.round.third g.toRun
  have l : Limit n s R (Special s n x y) (G.card-R) := fun w => Stack.first (basicPay g) le_rfl w
  have e := account l t1 t2 t3 t4 (basicSort g t1) (basicSort g t2) (basicSort g t3) (basicSort g t4)
  intro S h
  have high : Tall J.card K.card S.card := by
    have small : ¬(S.card<A.card ∧ S.card<B.card ∧ S.card<C.card ∧ S.card<F.card) := by
      rcases h with rfl|rfl|rfl|rfl <;> omega
    have m := clip (R:=R) small
    apply tall_arith fail (by omega) (shortArith small a b c d) _ (bc tr)
    change _ ≤ 3*R+S.card+(G.card-R)
    omega
  refine ⟨high,?_⟩
  have alt : p=z ∨ q=z := by omega
  have big : J.card<S.card := by unfold Tall at high; omega
  rcases h with rfl|rfl|rfl|rfl
  · exact affected tr alt t1 big
  · exact affected tr alt t2 big
  · exact affected tr alt t3 big
  · exact affected tr alt t4 big
end BPE.Four

namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z p q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

/-- Even the two smallest competing rules must together beat two fork allowances. -/
theorem pair_obstruction (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (fail : 16*(G.card+H.card+J.card+K.card) < 9*(A.card+B.card+C.card+F.card)) :
    let L := 2*D J.card K.card
    L < A.card+B.card ∧ L < A.card+C.card ∧ L < A.card+F.card ∧
    L < B.card+C.card ∧ L < B.card+F.card ∧ L < C.card+F.card := by
  let g := bundle tr
  let R := M H.card J.card K.card
  have a := t1.round.third g.toRun
  have b := t2.round.third g.toRun
  have c := t3.round.third g.toRun
  have d := t4.round.third g.toRun
  have l : Limit n s R (Special s n x y) (G.card-R) := fun w => Stack.first (basicPay g) le_rfl w
  have e := total l (basicSort g) t1 t2 t3 t4
  have m : R≤2*H.card := min_le_left ..
  have v : A.card+B.card+C.card+F.card ≤ G.card+6*H.card := by omega
  have high : 2*G.card+2*D J.card K.card < A.card+B.card+C.card+F.card := by
    unfold D;omega
  dsimp; omega
end BPE.Four
