import FourMerges.Unpaid
import FourMerges.Reverse
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem Side.selfCost (g : Side n s G x y z x Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d) (yf : y ≠ Z)
    (cl : Clean s x y A)
    (k : ∀ i ∈ A, i < n ∧ (i ∈ G ∨ (s (i+1)=x ∧
      (s i=y ∨ s i=x ∨ s i=(if v=z ∨ v=Z then x else v))))) :
    A.card ≤ G.card + (b+(D c d+((c+d)+(c+d)))) := by
  apply g.chargeOne cl k
  intro E co sp
  let W := after n s G z
  have pack {S : Cuts} {l : ℕ} (sub : S ⊆ E) (h : Color W S l x) : Spaced W S :=
    fun i hi j hj lt => sp i (sub hi) j (sub hj) lt ((h i hi).2.1.trans (h j hj).2.1.symm)
  have same (i) (hi : i ∈ E) : W.live i ∧ W.R i=x := ⟨(co i hi).1,(co i hi).2.1⟩
  apply peel (w:=W) (r:=x) (fun _ l h => g.tail.cap _ _ _ h (pack l h)) same
  intro F l nx
  apply peel (w:=W) (r:=v) _ (fun _ hi => same _ (l hi))
  · intro T m nv
    have row {S : Cuts} {r : ℕ} (sub : S ⊆ T) (h : Color W S r x)
        (rf : r ≠ Z) : S.card ≤ c+d := by
      by_cases a : S.Nonempty
      · obtain ⟨i,hi⟩ := a
        have f := (h _ hi).2.1
        exact g.row st cap h (pack ((sub.trans m).trans l) h) (fun e => nx _ (m (sub hi)) (f.trans e))
          rf (fun e => nv _ (sub hi) (f.trans e))
      rw [not_nonempty_iff_eq_empty.mp a]; simp
    apply peel (w:=W) (r:=y) (fun _ a h => row a h yf) (fun _ hi => same _ (l (m hi)))
    intro S sub ny
    refine row (r:=z) sub ?_ g.diff
    intro i hi
    obtain ⟨a,b',e⟩ := co i (l (m (sub hi)))
    refine ⟨a,?_,b'⟩
    change W.L i=y ∨ W.L i=z ∨ W.L i=x ∨ W.L i=_ at e
    have := nx _ (m (sub hi))
    have := ny _ hi
    have := nv _ (sub hi)
    split at e <;> omega
  · intro S sub h
    by_cases a : S.Nonempty
    · obtain ⟨i,hi⟩ := a
      have ne : v≠x := fun e => nx _ (sub hi) ((h i hi).2.1.trans e)
      rcases split_pair g.step2 h (pack (sub.trans l) h) (by unfold Flip; omega) with ⟨_,tw⟩|⟨e,_⟩
      · exact twin_bound g.last ⟨.inl rfl,.inr g.xf⟩ tw
      · exact (e rfl).elim
    rw [not_nonempty_iff_eq_empty.mp a]; simp

theorem Side.lowSelf (g : Side n s G x y z x Z b c d)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F)
    (small : ¬(max b (c+2*d) < A.card ∧ max b (c+2*d) < B.card ∧
      max b (c+2*d) < C.card ∧ max b (c+2*d) < F.card)) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+b+c+d) := by
  let R := L3 b c d
  have mono := g.mono
  have l : D c d ≤ R := by unfold R L3 D; omega
  have m : R ≤ 2*b := by unfold R L3; omega
  have first : Limit n s R (Special s n x y) (G.card-R) :=
    fun st => Stack.first g.pay le_rfl st
  let f := fun S => Special s n x y S ∨ Color (input n s) S x x
  have cl {P S : Cuts} (a : Tile n s P S) (h : R < S.card) : f S := by
    rcases g.sort a (l.trans_lt h) with e|e|e|⟨_,_,k,_,_,_,tw⟩
    · exact .inl e
    · exact .inr e
    · exact .inr e
    · exact (Nat.not_le_of_gt h (g.fan k tw)).elim
  have est := account (splitLimit first g.selfLimit)
    t1 t2 t3 t4 (cl t1) (cl t2) (cl t3) (cl t4)
  have big : A.card+B.card+C.card+F.card ≤ 4*G.card := by
    have := t1.round.third g.toRun
    have := t2.round.third g.toRun
    have := t3.round.third g.toRun
    have := t4.round.third g.toRun
    omega
  have l1 : R ≤ b+c := min_le_left ..
  have l2 : R ≤ 2*c+2*d := by unfold R L3 D; omega
  have short := shortArith small (t1.round.third g.toRun) (t2.round.third g.toRun)
    (t3.round.third g.toRun) (t4.round.third g.toRun)
  exact lowArith big short l1 l2 m (est.trans (Nat.add_le_add (clip small) le_rfl))

theorem double_left_four (tr : Trace n s G H J K x y z x x Z u v o i j w t)
    (ne : x ≠ y) (yf : y ≠ Z) (xf : x ≠ Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g : Side n s G x y z x Z H.card J.card K.card := ⟨bundle tr,ne,⟨ne,tr.fx⟩,xf⟩
  let R := max H.card (J.card+2*K.card)
  by_cases h : R < A.card ∧ R < B.card ∧ R < C.card ∧ R < F.card
  case neg => exact g.lowSelf t1 t2 t3 t4 h
  obtain ⟨a,b,c,f⟩ := h
  have l : max H.card (D J.card K.card) ≤ R := by unfold R D; omega
  have m := g.extendClean t1 (by simp [Clean]) (l.trans_lt a)
  rw [empty_union] at m
  have all := g.extendClean t4 (g.extendClean t3 (g.extendClean t2 m
    (l.trans_lt b)) (l.trans_lt c)) (l.trans_lt f)
  have pay := g.selfCost tr.third.step tr.fourth.best yf all (by
    intro i hi
    rcases mem_union.mp hi with e|e
    · rcases mem_union.mp e with e|e
      · rcases mem_union.mp e with e|e
        · exact g.largeSelf tr.third.step tr.fourth.best t1 a _ e
        · exact g.largeSelf tr.third.step tr.fourth.best t2 b _ e
      · exact g.largeSelf tr.third.step tr.fourth.best t3 c _ e
    · exact g.largeSelf tr.third.step tr.fourth.best t4 f _ e)
  rw [sumcard t4 (Subset.refl _),sumcard t3 (Subset.refl _),sumcard t2 (Subset.refl _)] at pay
  have big : A.card+B.card+C.card+F.card ≤ 4*G.card := by
    have := t1.round.third g.toRun
    have := t2.round.third g.toRun
    have := t3.round.third g.toRun
    have := t4.round.third g.toRun
    omega
  suffices h : A.card+B.card+C.card+F.card ≤ G.card + 6*H.card by
    unfold D at pay
    omega
  have base : Limit n s (M H.card J.card K.card) (Special s n x y) (G.card-M H.card J.card K.card) :=
    fun w => Stack.first (basicPay g.toFourRun) le_rfl w
  have := total base (fun a b => basicSort g.toFourRun a b) t1 t2 t3 t4
  have : M H.card J.card K.card ≤ 2*H.card := min_le_left ..
  omega
end BPE.Four

namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

open Reflect in
theorem double_right_four (tr : Trace n s G H J K x y z y y Z u v o i j w t)
    (ne : x ≠ y) (xf : x ≠ Z) (yf : y ≠ Z)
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
  have h := double_left_four (trace tr ne) ne.symm xf yf
    t1' (tile a t2) t3' t4'
  simpa only [size] using h
end BPE.Four
