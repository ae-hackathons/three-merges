import FourMerges.Reduction
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem fullChoice (re : Rewrite w t H x y z) (ne : x≠y)
    (li : w.live i) (l : w.L i=x) (r : w.R i=y) : i ∈ H := by
  by_contra no
  have col : Color w (insert i H) x y := by
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j; exact ⟨li,l,r⟩
    · exact re.choice.pair _ h
  have sep : Spaced w (insert i H) := by
    intro j hj k hk lt
    by_contra bad
    exact ne ((col k hk).2.1.symm.trans
      ((re.coherent j k ⟨(col j hj).1,(col k hk).1,lt,bad⟩).symm.trans (col j hj).2.2))
  have := re.choice.best _ _ _ col sep
  rw [card_insert_of_notMem no] at this
  omega

structure Priority (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x z q Z b c d : ℕ)
    extends FourRun n s G x x z q x Z b c d where
  ext : Away x x z q
  xf : x ≠ Z
  re : Rewrite (after n s G z) w h q x Z
  countH : h.card=b

theorem Priority.pay (g : Priority n s G x z q Z b c d) :
    Pay n s G x x z b c (D c d) := by
  have eq := g.ext
  have fx := g.fx
  unfold Away at eq
  have aux {S : Cuts} {i j : ℕ} (a : i=x ∨ i=z) (h : j=x ∨ j=z)
      (co : Color (after n s G z) S i j) (sp : Spaced (after n s G z) S) :
      Color g.w S i j ∧ Spaced g.w S := by
    by_cases same : i=x
    · have empty : S=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨⟨m,r⟩,l,f⟩ := co _ hk
        simp only [after] at l f
        split at l
        · omega
        rename_i p
        apply p
        have b : s (k+1)=x := by
          split at f
          · exact (g.chosen _ (by assumption)).2.1
          have := g.fresh (k+1) (by omega)
          omega
        exact (g.scan k m (l.trans same) b).resolve_left r
      rw [empty]; simp [Color,Spaced]
    exact still g.step2 co sp same (by omega) (by omega)
  refine ⟨g.toRun,?_⟩
  intro u v j k T f hu hv hj hk _ tw
  apply divide tw
  intro L R a l r e
  obtain ⟨lc,ls⟩ := aux hu hv a l
  obtain ⟨rc,rs⟩ := aux hj hk r e
  have no : Disjoint L R := by
    apply disjoint_left.mpr
    intro i li ri
    obtain ⟨_,a1,a2⟩ := lc i li
    obtain ⟨_,b1,b2⟩ := rc i ri
    unfold Fork at f; omega
  rw [←card_union_of_disjoint no]
  apply twin_bound g.last f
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

theorem Priority.trip (g : Priority n s G x z q Z b c d) {l m k : ℕ}
    (bad : l=q ∧ m=x ∧ k≠x ∧ k≠q)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=m ∧ s (i+2)=k)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) : A.card ≤ c := by
  have ne := g.ext.1
  obtain ⟨e,f,kx,kq⟩ := bad
  subst l m
  have chosen (i) (hi : i ∈ A) : i ∈ g.h ∧ g.w.live (i+1) ∧ g.w.L (i+1)=Z ∧ g.w.R (i+1)=k := by
    obtain ⟨a,l,m,r⟩ := copies i hi
    have no : i ∉ G := fun e => ne (l.symm.trans (g.chosen _ e).2.1)
    have no' : i+1 ∉ G := fun e => kx (r.symm.trans (g.chosen _ e).2.2)
    have no'' : i+2 ∉ G := fun e => kx (r.symm.trans (g.chosen _ e).2.1)
    have prev : ¬(0<i ∧ i-1 ∈ G) := by
      rintro ⟨b,a⟩
      have h : s (i-1+1)=x := (g.chosen _ a).2.2
      rw [Nat.sub_add_cancel b] at h
      exact ne (l.symm.trans h)
    have first : (after n s G z).live i := ⟨by omega,no⟩
    have second : (after n s G z).live (i+1) := ⟨a,no'⟩
    have j := fullChoice g.re ne first ((ite_eq_right prev).trans l) ((ite_eq_right no').trans m)
    have li : g.w.live (i+1) := (g.re.live _).mpr ⟨second,fun v => by
      obtain ⟨a,h,b,_⟩ := g.re.choice.space _ j _ v (by omega); omega⟩
    have le : g.w.L (i+1)=Z := by
      have near : Neighbors (after n s G z) i (i+1) :=
        ⟨first,second,by omega,by rintro ⟨_,_,_,_⟩;omega⟩
      exact ((g.re.before _ li).resolve_right (fun e => e.1 ⟨_,j,near⟩)).2
    have ri : (after n s G z).R (i+1)=k := (ite_eq_right no'').trans r
    exact ⟨j,li,le,((g.step2.right _ li).resolve_right (fun e => kq (ri.symm.trans e.1))).trans ri⟩
  let I := A.image (fun i => i+1)
  have card : I.card=A.card := card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)
  rw [←card]
  apply g.last.cap _ Z k
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (chosen _ ha).2
  · intro i hi j hj lt
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have h := far _ ha _ hl (by omega)
    have mid := apart g.toRun (copies l hl).1 (show a+1+2<l+1 by omega)
    by_contra b
    have eq := g.step2.mid _ _ (chosen _ ha).2.1 (chosen _ hl).2.1 lt mid b
    have e : s (a+2)=k := (copies a ha).2.2.2
    have no : a+2 ∉ G := fun m => kx (e.symm.trans (g.chosen _ m).2.1)
    have p : (after n s G z).R (a+1)=k := (ite_eq_right no).trans e
    exact kq (p.symm.trans eq.1)
end BPE.Four
