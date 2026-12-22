import FourMerges.Supply
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem Side.xq (g : Side n s G x y z q Z b c d) (qx : q ≠ x)
    (h : Color (input n s) A x q) : A.card ≤ b := by
  have k := g.ext
  obtain ⟨l,e⟩ := still g.toRun.step h (sepcol h (by omega)) g.ne qx (by omega)
  exact g.tail.cap _ _ _ l e

theorem clip {a b c d L R : ℕ} (h : ¬(L<a ∧ L<b ∧ L<c ∧ L<d)) :
    min R a + min R b + min R c + min R d ≤ 3*R+min R L := by
  have ha := min_le_left R a
  have hb := min_le_left R b
  have hc := min_le_left R c
  have hd := min_le_left R d
  by_cases e : R ≤ L
  · rw [min_eq_left e]; omega
  rw [min_eq_right (by omega : L ≤ R)]
  by_cases m : L<a
  · by_cases n : L<b
    · by_cases p : L<c
      · have := min_le_right R d; omega
      have := min_le_right R c; omega
    have := min_le_right R b; omega
  have := min_le_right R a; omega

theorem lowArith {U a R : ℕ} (big : U ≤ 4*a) (short : U ≤ 3*a+max b (c+2*d)) (l1 : R ≤ b+c) (l2 : R ≤ 2*c+2*d)
    (m : R ≤ 2*b) (es : U ≤ 3*R+min R (max b (c+2*d)) + ((a-R)+((b-R)+(min a (2*b)-R)))) :
    9*U ≤ 16*(a+b+c+d) := by
  by_cases low : a ≤ R
  · by_cases h : b ≤ c+2*d <;> omega
  by_cases k : b ≤ c+2*d <;> by_cases u : b ≤ R <;> omega

theorem shortArith {a b c d U L : ℕ} (h : ¬(L<a ∧ L<b ∧ L<c ∧ L<d))
    (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U) (hd : d ≤ U) : a+b+c+d ≤ 3*U+L := by omega

theorem Side.low (g : Side n s G x y z q Z b c d) (qx : q ≠ x)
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
  have ex := g.ext
  have cx {S : Cuts} (h : Color (input n s) S q x) : S.card ≤ min G.card (2*b) := by
    have sp := sepcol h qx
    exact le_min (g.cap _ _ _ h sp) ((regularM g.toFourRun h sp
      (by unfold Flip; omega)).trans (min_le_left ..))
  let f := fun S => Special s n x y S ∨ Color (input n s) S x q ∨ Color (input n s) S q x
  have cl {P S : Cuts} (a : Tile n s P S) (h : R < S.card) : f S := by
    rcases g.sort a (l.trans_lt h) with e|e|e|⟨_,_,k,_,_,_,tw⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact (Nat.not_le_of_gt h (g.fan k tw)).elim
  have est := account (splitLimit first (splitLimit (colorLimit (g.xq qx)) (colorLimit cx)))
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

theorem Side.large (g : Side n s G x y z q Z b c d) (qx : q ≠ x)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (a : Tile n s P A) (h : max b (c+2*d) < A.card) :
    ∀ i ∈ A, i < n ∧ (i ∈ G ∨ (s (i+1)=x ∧
      (s i=y ∨ s i=q ∨ s i=(if v=z ∨ v=Z then x else v)))) := by
  intro i hi
  refine ⟨(a.live i hi).1,?_⟩
  rcases g.sort a (by unfold D; omega) with e|e|e|⟨r,_,k,l,m,col,tw⟩
  · rcases (e i hi).2 with ⟨p,q⟩|⟨p,q⟩
    · exact .inl (g.forced g.ne (a.live i hi).1 p q)
    · exact .inr ⟨q,.inl p⟩
  · have := g.xq qx e; omega
  · exact .inr ⟨(e i hi).2.2,.inr (.inl (e i hi).2.1)⟩
  · exact .inr ⟨(col i hi).2.2,.inr (.inr ((col i hi).2.1.trans
      (g.narrow st cap k l m tw (by omega))))⟩

theorem supplyArith {a U : ℕ} (h : U ≤ 4*a) (k : U ≤ a+6*b)
    (j : U ≤ a+b+(2*D c d+c)) : 9*U ≤ 16*(a+b+c+d) := by
  unfold D at j
  omega

/-- Greedy initially merges two distinct pairs sharing their first letter. -/
theorem shared_left_four (tr : Trace n s G H J K x y z x q Z u v o i j w t)
    (ne : x ≠ y) (ext : Away x y z q) (xf : x ≠ Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g : Side n s G x y z q Z H.card J.card K.card := ⟨bundle tr,ne,ext.2,xf⟩
  let R := max H.card (J.card+2*K.card)
  by_cases h : R < A.card ∧ R < B.card ∧ R < C.card ∧ R < F.card
  case neg => exact g.low ext.1 t1 t2 t3 t4 h
  obtain ⟨a,b,c,f⟩ := h
  have l : max H.card (D J.card K.card) ≤ R := by unfold R D; omega
  have m := g.extendClean t1 (by simp [Clean]) (l.trans_lt a)
  rw [empty_union] at m
  have all := g.extendClean t4 (g.extendClean t3 (g.extendClean t2 m
    (l.trans_lt b)) (l.trans_lt c)) (l.trans_lt f)
  have pay := g.supply ext.1 (r:=if v=z ∨ v=Z then x else v) tr.second all (by
    intro i hi
    rcases mem_union.mp hi with e|e
    · rcases mem_union.mp e with e|e
      · rcases mem_union.mp e with e|e
        · exact g.large ext.1 tr.third.step tr.fourth.best t1 a _ e
        · exact g.large ext.1 tr.third.step tr.fourth.best t2 b _ e
      · exact g.large ext.1 tr.third.step tr.fourth.best t3 c _ e
    · exact g.large ext.1 tr.third.step tr.fourth.best t4 f _ e)
  rw [sumcard t4 (Subset.refl _),sumcard t3 (Subset.refl _),sumcard t2 (Subset.refl _)] at pay
  have big : A.card+B.card+C.card+F.card ≤ 4*G.card := by
    have := t1.round.third g.toRun
    have := t2.round.third g.toRun
    have := t3.round.third g.toRun
    have := t4.round.third g.toRun
    omega
  apply supplyArith big _ pay
  have base : Limit n s (M H.card J.card K.card) (Special s n x y) (G.card-M H.card J.card K.card) :=
    fun w => Stack.first (basicPay g.toFourRun) le_rfl w
  have := total base (fun a b => basicSort g.toFourRun a b) t1 t2 t3 t4
  have : M H.card J.card K.card ≤ 2*H.card := min_le_left ..
  omega
end BPE.Four
