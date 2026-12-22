import FourMerges.Collision
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

/-- Count a removed boundary itself, or the boundary immediately to its left.
Only a collision at an actual first-round replacement could double count. -/
theorem Side.charge (g : Side n s G x y z q Z b c d)
    (cl : Clean s x y A) {e : ℕ}
    (bound : ∀ E : Cuts, (∀ i ∈ E, i ∈ A ∧ i ∉ G ∧ i+1 ∉ G ∧ i+1 ∉ H) → E.card ≤ e) :
    A.card ≤ G.card+H.card+e := by
  classical
  let f := fun i => i ∈ G ∨ i+1 ∈ G ∨ i+1 ∈ H
  let S := A.filter f
  let h := fun i => if i ∈ G then i else i+1
  have sub : S.image h ⊆ G ∪ H := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have a := (mem_filter.mp hi).2
    unfold f at a
    apply mem_union.mpr
    unfold h; split <;> grind
  have ok (i) (hi : i ∈ S) (hj : i+1 ∈ S) (m : i+1 ∈ G) : False :=
    cl i (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ⟨(g.chosen _ m).2.1,.inl (g.chosen _ m).2.2⟩
  have card : (S.image h).card = S.card := by
    apply card_image_iff.mpr
    intro i hi j hj eq
    unfold h at eq
    split at eq <;> split at eq
    · exact eq
    · subst i; exact (ok _ hj hi (by assumption)).elim
    · subst j; exact (ok _ hi hj (by assumption)).elim
    · omega
  have l := (card_le_card sub).trans (card_union_le G H)
  rw [card] at l
  have m := bound (A.filter (fun i => ¬ f i)) (by
    intro i hi
    obtain ⟨a,no⟩ := mem_filter.mp hi
    exact ⟨a,fun e => no (.inl e),fun e => no (.inr (.inl e)),fun e => no (.inr (.inr e))⟩)
  have : S.card + (A.filter (fun i => ¬ f i)).card = A.card := card_filter_add_card_filter_not _
  omega

theorem Side.free (g : Side n s G x y z q Z b c d) (qx : q ≠ x)
    (re : Rewrite (after n s G z) g.w H x q Z)
    (cl : Clean s x y A) (sub : B ⊆ A)
    (h : ∀ i ∈ B, i < n ∧ s i=r ∧ s (i+1)=x ∧ i ∉ G ∧ i+1 ∉ G ∧ i+1 ∉ H) :
    (∀ i ∈ B, g.w.live i ∧ g.w.R i=x ∧
      (g.w.L i=r ∨ (r=y ∧ g.w.L i=z) ∨ (r=q ∧ g.w.L i=Z))) ∧ Spaced g.w B := by
  have ext := g.ext
  have li (i) (hi : i ∈ B) : g.w.live i := by
    obtain ⟨a,_,f,l,j,_⟩ := h i hi
    refine (re.live i).mpr ⟨⟨a,l⟩,fun m => ?_⟩
    have p : (after n s G z).R i = x := (ite_eq_right j).trans f
    exact qx ((re.choice.pair i m).2.2.symm.trans p)
  constructor
  · intro i hi
    obtain ⟨_,e,f,_,j,k⟩ := h i hi
    refine ⟨li i hi,?_,?_⟩
    · have p : (after n s G z).R i = x := (ite_eq_right j).trans f
      rcases re.after_ i (li i hi) with ⟨⟨l,m,_,a,lt,no⟩,_⟩|⟨_,d'⟩
      · have hn : l < n := a.1
        have : i+1=l := by
          by_contra ne
          exact no ⟨i+1,by omega,by omega,by omega,j⟩
        exact (k (this.symm ▸ m)).elim
      · exact d'.trans p
    · have p : (after n s G z).L i = r ∨ (r=y ∧ (after n s G z).L i=z) := by
        by_cases a : 0 < i ∧ i-1 ∈ G
        · have l : s (i-1+1)=y := (g.chosen _ a.2).2.2
          rw [Nat.sub_add_cancel a.1] at l
          exact .inr ⟨e.symm.trans l,ite_eq_left a⟩
        · exact .inl ((ite_eq_right a).trans e)
      have := re.step.left i (li i hi)
      omega
  · intro i hi j hj lt
    obtain ⟨_,e,f,_,k,l⟩ := h i hi
    have hn : j < n := (h j hj).1
    have far : i+1 < j := by
      by_contra no
      have : j=i+1 := by omega
      subst j
      exact cl i (sub hi) (sub hj) ⟨f,.inr ⟨e.trans ((h _ hj).2.1.symm.trans f),(h _ hj).2.2.1⟩⟩
    exact ⟨i+1,by omega,far,(re.live _).mpr ⟨⟨by omega,k⟩,l⟩⟩

theorem Side.supply (g : Side n s G x y z q Z b c d) (qx : q ≠ x)
    (re : Rewrite (after n s G z) g.w H x q Z)
    (cl : Clean s x y A)
    (k : ∀ i ∈ A, i < n ∧ (i ∈ G ∨ (s (i+1)=x ∧ (s i=y ∨ s i=q ∨ s i=r)))) :
    A.card ≤ G.card+H.card+(2*D c d+c) := by
  apply g.charge cl
  intro E h
  have ext := g.ext
  have base (i) (hi : i ∈ E) : s (i+1)=x ∧ (s i=y ∨ s i=q ∨ s i=r) :=
    (k _ (h i hi).1).2.resolve_left (h i hi).2.1
  have pack {S : Cuts} {l : ℕ} (sub : S ⊆ E) (col : ∀ i ∈ S, s i=l) :=
    g.free qx (A:=A) (B:=S) (r:=l) re cl (fun _ m => (h _ (sub m)).1)
      (fun i m => ⟨(k _ (h _ (sub m)).1).1,col i m,(base i (sub m)).1,(h _ (sub m)).2⟩)
  let Y := E.filter (fun i => s i=y)
  let F := E.filter (fun i => s i≠y)
  let Q := F.filter (fun i => s i=q)
  let T := F.filter (fun i => s i≠q)
  have yc : Y.card ≤ D c d := by
    obtain ⟨a,sp⟩ := pack (S:=Y) (l:=y) (filter_subset ..) (fun _ m => (mem_filter.mp m).2)
    apply twin_bound g.last (show Fork y x z x from ⟨.inr rfl,.inl g.fy⟩)
    refine ⟨?_,fun i hi j hj lt _ _ => sp i hi j hj lt⟩
    intro i m
    obtain ⟨li,e,k⟩ := a i m
    exact ⟨li,by unfold At; omega⟩
  have qc : Q.card ≤ D c d := by
    obtain ⟨a,sp⟩ := pack (S:=Q) (l:=q) ((filter_subset ..).trans (filter_subset ..))
      (fun _ m => (mem_filter.mp m).2)
    by_cases qf : q=Z
    · have l : Q.card ≤ c := by
        apply g.last.cap _ q x _ sp
        intro i m
        obtain ⟨li,e,k⟩ := a i m
        exact ⟨li,by omega,e⟩
      unfold D; omega
    apply twin_bound g.last (show Fork q x Z x from ⟨.inr rfl,.inl qf⟩)
    refine ⟨?_,fun i hi j hj lt _ _ => sp i hi j hj lt⟩
    intro i m
    obtain ⟨li,e,k⟩ := a i m
    exact ⟨li,by unfold At; omega⟩
  have tc : T.card ≤ c := by
    have tr (i) (m : i ∈ T) : s i=r ∧ r≠y ∧ r≠q := by
      obtain ⟨a,b⟩ := mem_filter.mp m
      obtain ⟨e,f⟩ := mem_filter.mp a
      have := (base _ e).2
      omega
    obtain ⟨a,sp⟩ := pack (S:=T) (l:=r) ((filter_subset ..).trans (filter_subset ..))
      (fun i m => (tr i m).1)
    apply g.last.cap _ r x _ sp
    intro i m
    obtain ⟨li,e,k⟩ := a i m
    have := tr i m
    exact ⟨li,by omega,e⟩
  have : Y.card + F.card = E.card := card_filter_add_card_filter_not (fun i => s i=y)
  have : Q.card + T.card = F.card := card_filter_add_card_filter_not (fun i => s i=q)
  omega
end BPE.Four
