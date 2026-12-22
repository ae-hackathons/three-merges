import ThreeMerges.Model
namespace BPE.Four
open Finset
variable {w t : Row} {A B G H J P Q : Cuts} {n x y z p q Z b c d u v : ℕ} {s : ℕ → ℕ}

/-- A pack that cannot lose a cut or change either token. -/
theorem still (step : Step w t H p q Z) (col : Color w A u v) (sp : Spaced w A)
    (miss : u ≠ q) (miss' : v ≠ p) (skip : u ≠ p ∨ v ≠ q) :
    Color t A u v ∧ Spaced t A := by
  have surv (i) (hi : i ∈ A) : t.live i := by
    refine (step.keep i).mpr ⟨(col i hi).1,fun m => ?_⟩
    obtain ⟨_,l,r⟩ := step.chosen i m
    obtain ⟨_,e,f⟩ := col i hi
    omega
  constructor
  · intro i hi
    have li := surv i hi
    obtain ⟨_,e,f⟩ := col i hi
    exact ⟨li,((step.left i li).resolve_right (fun a => miss (e.symm.trans a.1))).trans e,
      ((step.right i li).resolve_right (fun a => miss' (f.symm.trans a.1))).trans f⟩
  · intro i hi j hj lt
    by_contra hn
    exact miss' ((col i hi).2.2.symm.trans
      (step.mid i j (surv i hi) (surv j hj) lt (sp i hi j hj lt) hn).1)

def Away (x y z a : ℕ) := a ≠ x ∧ a ≠ y ∧ a ≠ z

/-- Unrestricted four-round data derived from Trace. -/
structure FourRun (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x y z p q Z b c d : ℕ) extends
    Run n s G x y z b c where
  w : Row
  h : Cuts
  step2 : Step (after n s G z) w h p q Z
  new2 : ∀ i, i ≤ n → s i ≠ Z
  diff : z ≠ Z
  last : Tail w c d
  mono : c ≤ b

/-- The second choice uses neither first operand nor the first result. -/
structure Two (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x y z p q Z b c d : ℕ)
    extends FourRun n s G x y z p q Z b c d where
  left2 : Away x y z p
  right2 : Away x y z q

theorem Two.pass (hh : Two n s G x y z p q Z b c d)
    (col : Color (after n s G z) A u v) (sp : Spaced (after n s G z) A)
    (hu : u = x ∨ u = y ∨ u = z) (hv : v = x ∨ v = y ∨ v = z) :
    Color hh.w A u v ∧ Spaced hh.w A := by
  have a := hh.left2
  have e := hh.right2
  unfold Away at *
  exact still hh.step2 col sp (by omega) (by omega) (by omega)

theorem liftTwin (hh : Two n s G x y z p q Z b c d) {j k : ℕ}
    (f : Fork u v j k)
    (hu : u = y ∨ u = z) (hv : v = x ∨ v = z)
    (hj : j = y ∨ j = z) (hk : k = x ∨ k = z)
    (tw : Twin (after n s G z) A u v j k) : A.card ≤ D c d := by
  apply divide tw
  intro L R a l r e
  obtain ⟨lc,ls⟩ := hh.pass a l (by omega) (by omega)
  obtain ⟨rc,rs⟩ := hh.pass r e (by omega) (by omega)
  have no : Disjoint L R := by
    apply disjoint_left.mpr
    intro i li ri
    obtain ⟨_,a1,a2⟩ := lc i li
    obtain ⟨_,b1,b2⟩ := rc i ri
    unfold Fork at f
    omega
  rw [← card_union_of_disjoint no]
  apply twin_bound hh.last f
  constructor
  · intro i hi
    rcases mem_union.mp hi with m|m
    · exact ⟨(lc i m).1,.inl (lc i m).2⟩
    · exact ⟨(rc i m).1,.inr (rc i m).2⟩
  · intro i hi j' hj' lt d1 d2
    unfold Fork at f
    rcases mem_union.mp hi with m|m <;> rcases mem_union.mp hj' with r|r
    · exact ls _ m _ r lt
    · obtain ⟨_,a1,a2⟩ := lc i m
      obtain ⟨_,b1,b2⟩ := rc j' r
      omega
    · obtain ⟨_,a1,a2⟩ := rc i m
      obtain ⟨_,b1,b2⟩ := lc j' r
      omega
    · exact rs _ m _ r lt

structure Pay (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x y z b c R : ℕ) extends Run n s G x y z b c where
  lift : ∀ {u v j k : ℕ} {A : Cuts}, Fork u v j k →
    (u = y ∨ u = z) → (v = x ∨ v = z) → (j = y ∨ j = z) → (k = x ∨ k = z) →
    (u=j ∨ v=z) → Twin (after n s G z) A u v j k → A.card ≤ R

theorem Two.pay (g : Two n s G x y z p q Z b c d) : Pay n s G x y z b c (D c d) :=
  ⟨g.toRun,fun f a b c d _ => liftTwin g f a b c d⟩
variable {R : ℕ}
theorem triple4 (g : Pay n s G x y z b c R) (ne : x ≠ y)
    (col : Color (input n s) A y x)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j)
    (side : (∀ i ∈ A, 0 < i ∧ i-1 ∈ G) ∨ (∀ i ∈ A, i+1 ∈ G)) :
    A.card ≤ R := by
  have live (i) (hi : i ∈ A) : (after n s G z).live i :=
    ⟨(col i hi).1,fun m => ne ((g.chosen _ m).2.1.symm.trans (col i hi).2.1)⟩
  have dist : ∀ i ∈ A, ∀ j ∈ A, i < j → Between (after n s G z) i j :=
    fun i hi j hj lt => apart g.toRun (live j hj).1 (sep i hi j hj lt)
  rcases side with h|h
  · apply Pay.lift (u:=z) (v:=x) (j:=z) (k:=z) g ⟨.inl rfl,.inr g.fx⟩ (by simp) (by simp) (by simp) (by simp) (by simp)
    refine ⟨?_,fun i hi j hj lt _ _ => dist i hi j hj lt⟩
    intro i hi
    refine ⟨live i hi,?_⟩
    have e : s (i+1) = x := (col i hi).2.2
    simp only [At,after,ite_eq_left (h i hi), e]
    split <;> simp
  · apply Pay.lift (u:=y) (v:=z) (j:=z) (k:=z) g ⟨.inr rfl,.inl g.fy⟩ (by simp) (by simp) (by simp) (by simp) (by simp)
    refine ⟨?_,fun i hi j hj lt _ _ => dist i hi j hj lt⟩
    intro i hi
    refine ⟨live i hi,?_⟩
    have e : s i = y := (col i hi).2.1
    simp only [At,after,ite_eq_left (h i hi), e]
    split <;> simp

theorem charge4 (g : Pay n s G x y z b c R) (h : Special s n x y A)
    (kind : (x = y ∧ Short A) ∨ (x ≠ y ∧ Sparse A)) :
    A.card ≤ G.card + R := by
  apply pay
  intro E he
  have rev (i) (hi : i ∈ E) : s i = y ∧ s (i+1) = x := by
    obtain ⟨m,no,_⟩ := he i hi
    rcases (h i m).2 with a|a
    · by_cases ne : x = y
      · exact ⟨a.1.trans ne,a.2.trans ne.symm⟩
      exact (no (g.forced ne (h i m).1 a.1 a.2)).elim
    · exact a
  have common (i) (hi : i ∈ E) : (after n s G z).live i ∧
      ((after n s G z).R i = x ∨ (after n s G z).R i = z) := by
    refine ⟨⟨(h i (he i hi).1).1,(he i hi).2.1⟩,?_⟩
    simp only [after,(rev i hi).2]
    split <;> simp
  rcases kind with ⟨eq,short⟩|⟨ne,thin⟩
  · have pr (i) (hi : i ∈ E) : Prev G i ∧ i-1 ∈ A := by
      obtain ⟨m,no,e⟩ := he i hi
      have t := rev i hi
      have p := (g.scan i (h i m).1 (t.1.trans eq.symm) (t.2.trans eq)).resolve_left no
      exact ⟨p,e p⟩
    apply Pay.lift (u:=z) (v:=x) (j:=z) (k:=z) g ⟨.inl rfl,.inr g.fx⟩ (by simp) (by simp) (by simp) (by simp) (by simp)
    constructor
    · intro i hi
      have l : (after n s G z).L i = z := ite_eq_left (pr i hi).1
      exact ⟨(common i hi).1,Or.imp (fun t => ⟨l,t⟩) (fun t => ⟨l,t⟩) (common i hi).2⟩
    · intro i hi j hj lt _ _
      obtain ⟨⟨a,b'⟩,d⟩ := pr i hi
      obtain ⟨⟨_,e⟩,f⟩ := pr j hj
      have l := gap g.sep b' e (by omega)
      apply apart g.toRun (common j hj).1.1
      by_contra contra
      apply short (i-1) d
      · convert (he i hi).1 using 1; omega
      · convert f using 1; omega
      · convert (he j hj).1 using 1; omega
  · have pr (i) (hi : i ∈ E) : ¬Prev G i := by
      intro t
      have := thin _ ((he i hi).2.2 t) i (he i hi).1 (by have := t.1; omega)
      omega
    apply Pay.lift (u:=y) (v:=x) (j:=y) (k:=z) g ⟨.inl rfl,.inr g.fx⟩ (by simp) (by simp) (by simp) (by simp) (by simp)
    constructor
    · intro i hi
      have l : (after n s G z).L i = y := (ite_eq_right (pr i hi)).trans (rev i hi).1
      exact ⟨(common i hi).1,Or.imp (fun t => ⟨l,t⟩) (fun t => ⟨l,t⟩) (common i hi).2⟩
    · intro i hi j hj lt _ _
      have t := thin _ (he i hi).1 _ (he j hj).1 lt
      exact ⟨j-1,by omega,by omega,by have := (common j hj).1.1; omega,
        fun m => pr j hj ⟨by omega,m⟩⟩

theorem self4 (g : Pay n s G x x z b c R) (h : Special s n x x A) :
    A.card ≤ G.card + 2 * R := by
  apply pay
  intro E he
  have pr (i) (hi : i ∈ E) : Prev G i ∧ s (i+1) = x := by
    obtain ⟨m,no,_⟩ := he i hi
    obtain ⟨l,t⟩ := h i m
    have e : s i = x ∧ s (i+1) = x := t.elim id id
    exact ⟨(g.scan i l e.1 e.2).resolve_left no,e.2⟩
  have bound (S : Cuts) (sub : S ⊆ E)
      (mod : ∀ i ∈ S, ∀ j ∈ S, i % 4 < 2 ↔ j % 4 < 2) : S.card ≤ R := by
    apply Pay.lift (u:=z) (v:=x) (j:=z) (k:=z) g ⟨.inl rfl,.inr g.fx⟩ (by simp) (by simp) (by simp) (by simp) (by simp)
    constructor
    · intro i hi
      obtain ⟨m,no,_⟩ := he i (sub hi)
      obtain ⟨l,t⟩ := pr i (sub hi)
      refine ⟨⟨(h i m).1,no⟩,?_⟩
      unfold Prev at l
      simp only [At,after,ite_eq_left l,t]
      split <;> simp
    · intro i hi j hj lt _ _
      obtain ⟨a,d⟩ := (pr i (sub hi)).1
      have e := (pr j (sub hj)).1.2
      have := gap g.sep d e (by omega)
      have := mod i hi j hj
      apply apart g.toRun (h j (he j (sub hj)).1).1
      omega
  have a := bound (E.filter (fun i => i%4 < 2)) (filter_subset ..)
    (fun i hi j hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have d := bound (E.filter (fun i => ¬ i%4 < 2)) (filter_subset ..)
    (fun i hi j hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have := card_filter_add_card_filter_not (s:=E) (fun i => i%4 < 2)
  omega
theorem left_case4 (g : Pay n s G x y z b c R) (ne : x ≠ y)
    (col : Color (input n s) A u v) (flip : Flip x y u v)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j)
    {t : ℕ} (left : ∀ i ∈ A, 0 < i ∧ s (i-1) = t)
    (f : Flip x y t u) : A.card ≤ R := by
  let I := A.image (fun i => i-1)
  have card : I.card = A.card := by
    apply card_image_iff.mpr
    intro i hi j hj e
    have := (left i hi).1
    have := (left j hj).1
    change i-1=j-1 at e
    omega
  have shift : Color (input n s) I t u := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hn : i < n := (col i hi).1
    have l := left i hi
    refine ⟨show i-1 < n by omega,l.2,?_⟩
    change s (i-1+1) = u
    rw [Nat.sub_add_cancel l.1]
    exact (col i hi).2.1
  have far : ∀ i ∈ I, ∀ j ∈ I, i < j → i+2 < j := by
    intro i hi j hj lt
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    have := (left p hp).1
    have := sep p hp q hq (by omega)
    omega
  · rcases flip with ⟨eu,ev⟩|⟨eu,ev⟩ <;> subst u <;> subst v
    · have te : t = y := by unfold Flip at f; omega
      subst t
      rw [←card]
      apply triple4 g ne shift far
      right
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      rw [Nat.sub_add_cancel (left p hp).1]
      exact g.forced ne (col p hp).1 (col p hp).2.1 (col p hp).2.2
    · have te : t = x := by unfold Flip at f; omega
      subst t
      apply triple4 g ne col sep
      left
      intro i hi
      have k : i-1 ∈ I := mem_image_of_mem _ hi
      exact ⟨(left i hi).1,g.forced ne (shift _ k).1 (shift _ k).2.1 (shift _ k).2.2⟩

theorem right_case4 (g : Pay n s G x y z b c R) (ne : x ≠ y)
    (col : Color (input n s) A u v) (flip : Flip x y u v)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j)
    {t : ℕ} (right : ∀ i ∈ A, i+1 < n ∧ s (i+2) = t)
    (f : Flip x y v t) : A.card ≤ R := by
  let I := A.image (fun i => i+1)
  have card : I.card = A.card := card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)
  have shift : Color (input n s) I v t := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact ⟨(right i hi).1,(col i hi).2.2,(right i hi).2⟩
  have far : ∀ i ∈ I, ∀ j ∈ I, i < j → i+2 < j := by
    intro i hi j hj lt
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    have := sep p hp q hq (by omega)
    omega
  · rcases flip with ⟨eu,ev⟩|⟨eu,ev⟩ <;> subst u <;> subst v
    · have te : t = x := by unfold Flip at f; omega
      subst t
      rw [←card]
      apply triple4 g ne shift far
      left
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact ⟨by omega,g.forced ne (col p hp).1 (col p hp).2.1 (col p hp).2.2⟩
    · have te : t = y := by unfold Flip at f; omega
      subst t
      apply triple4 g ne col sep
      right
      intro i hi
      have k : i+1 ∈ I := mem_image_of_mem _ hi
      exact g.forced ne (shift _ k).1 (shift _ k).2.1 (shift _ k).2.2

theorem noadj (g : Pay n s G x y z b c R) (ne : x ≠ y)
    (t : Tile n s P A) (sub : B ⊆ P)
    (ha : Special s n x y A) (hb : Special s n x y B)
    (large : R < A.card) : Dimer B A := by
  intro i hi j hj
  have flip := (ha i hi).2
  have flip' := (hb j hj).2
  obtain ⟨live,l,r,u,v,sh,sp⟩ := t
  have col : Color (input n s) A (s i) (s (i+1)) := by
    intro m hm
    refine ⟨(live m hm).1,?_,?_⟩
    · exact ((sh m hm).2.2.1 0 (by omega)).trans ((sh i hi).2.2.1 0 (by omega)).symm
    · exact ((sh m hm).2.2.2.1 0 (by omega)).trans ((sh i hi).2.2.2.1 0 (by omega)).symm
  obtain ⟨li,_,hl,hr,_,_,a,b'⟩ := sh i hi
  constructor
  · intro e
    subst j
    have pos : 0 < r := by
      by_contra no; have : r = 0 := by omega
      subst r; exact b' (sub hj)
    apply Nat.not_le_of_gt large
    apply right_case4 g ne col flip _ (t:=v 1) _ _
    · intro i hi j hj lt
      have := sp i hi j hj lt
      omega
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,(sh k hk).2.2.2.1 1 pos⟩
    · rw [←hr 1 pos]; exact flip'
  · intro e
    subst i
    have pos : 0 < l := by
      by_contra no; have : l = 0 := by omega
      subst l; exact a (by omega) (sub hj)
    apply Nat.not_le_of_gt large
    apply left_case4 g ne col flip _ (t:=u 1) _ _
    · intro i hi j hj lt
      have := sp i hi j hj lt
      omega
    · intro k hk
      exact ⟨by have := (sh k hk).1; omega,(sh k hk).2.2.1 1 pos⟩
    · rw [←hl 1 pos]; exact flip'
end BPE.Four
