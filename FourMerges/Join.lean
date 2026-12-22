import FourMerges.Link
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def Both (n : ℕ) (s : ℕ → ℕ) (y q : ℕ) (A : Cuts) :=
  Color (input n s) A y y ∨ Color (input n s) A y q

theorem Chain.pooled (g : Chain n s G x y z q Z b c d) (br : b≤r) {e}
    (w : Stack n s r (Both n s y q) A e) :
    Sparse A ∧ (∀ i ∈ A, i<n ∧ s i=y ∧ (s (i+1)=y ∨ s (i+1)=q)) ∧
    (e+2*r ≤ A.card ∨ e=0 ∨ ∃ p, (p=y ∨ p=q) ∧ Color (input n s) A y p ∧ e+r ≤ A.card) := by
  have hg : Gap s y q A := by
    induction w with
    | nil => simp [Gap]
    | add _ t sub _ big ih => exact g.extend t ih sub (by omega)
  have a : ∀ i ∈ A, i<n ∧ s i=y ∧ (s (i+1)=y ∨ s (i+1)=q) := by
    clear hg
    induction w with
    | nil => simp
    | add _ _ _ h _ ih =>
      intro i hi
      rcases mem_union.mp hi with m|m
      · exact ih i m
      rcases h with c|c
      · exact ⟨(c i m).1,(c i m).2.1,.inl (c i m).2.2⟩
      · exact ⟨(c i m).1,(c i m).2.1,.inr (c i m).2.2⟩
  refine ⟨?_,a,?_⟩
  · intro i hi j hj lt
    by_contra no
    have : j=i+1 := by omega
    subst j
    exact hg i hi hj ⟨(a _ hi).2.1,(a _ hj).2⟩
  · cases w with
    | nil => exact .inr (.inl rfl)
    | add old t sub tag big =>
      rcases old.count with ⟨eq,zero⟩|⟨_,h⟩|⟨_,h⟩|h
      · rw [eq,empty_union]
        rcases tag with c|c
        · exact .inr (.inr ⟨_,.inl rfl,c,by omega⟩)
        · exact .inr (.inr ⟨_,.inr rfl,c,by omega⟩)
      all_goals left; rw [sumcard t sub]; omega

theorem Chain.yq (g : Chain n s G x y z q Z b c d)
    (co : Color (input n s) A y q) : A.card ≤ b+c := by
  have eq := g.ext
  unfold Away at eq
  have ne := g.ne
  have fy := g.fy
  rcases split_pair g.toRun.step co (sepcol co (by omega)) (by unfold Flip; omega) with ⟨e,_⟩|⟨_,tw⟩
  · exact (e rfl).elim
  apply divide tw
  intro L R a k h sp
  exact Nat.add_le_add (g.tail.cap _ _ _ a k)
    (stillBound g.step2 g.last.cap h sp (by omega) (by omega) (by omega))

theorem Chain.poolCost (g : Chain n s G x y z q Z b c d)
    (re : Rewrite (after n s G z) g.w H y q Z)
    (sp : Sparse A)
    (a : ∀ i ∈ A, i<n ∧ s i=y ∧ (s (i+1)=y ∨ s (i+1)=q)) :
    A.card ≤ b+(c+D c d) := by
  classical
  let W := after n s G z
  have ex := g.ext
  unfold Away at ex
  have ne := g.ne
  have fy := g.fy
  have co (i) (hi : i ∈ A) :
      W.live i ∧ (W.L i=y ∨ W.L i=z) ∧ (W.R i=y ∨ W.R i=q) ∧ i+1 ∉ G := by
    obtain ⟨l,k,r⟩ := a i hi
    have no : i+1 ∉ G := by
      intro m
      have : s (i+1)=x := (g.chosen _ m).2.1
      omega
    refine ⟨⟨l,fun m => ne ((g.chosen _ m).2.1.symm.trans k)⟩,?_,?_,no⟩
    · simp only [W,after,k]; split <;> simp
    · simpa only [W,after,ite_eq_right no] using r
  let p := fun i => (W.L i=y ∧ W.R i=q) ∨ i+1 ∈ H
  let P := A.filter p
  let E := A.filter (fun i => ¬p i)
  have pc : P.card ≤ b := by
    let f := fun i => if i+1 ∈ H then i+1 else i
    have inj : (P.image f).card=P.card := by
      apply card_image_iff.mpr
      intro i hi j hj h
      have e := (mem_filter.mp hi).1
      have k := (mem_filter.mp hj).1
      by_contra no
      rcases lt_or_gt_of_ne no with l|l
      · have := sp _ e _ k l; unfold f at h; split_ifs at h <;> omega
      · have := sp _ k _ e l; unfold f at h; split_ifs at h <;> omega
    have pack : Color W (P.image f) y q := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨m,k⟩ := mem_filter.mp hi
      unfold f
      split
      · exact re.choice.pair _ (by assumption)
      · exact ⟨(co _ m).1,k.resolve_right (by assumption)⟩
    rw [←inj]
    apply g.tail.cap _ _ _ pack
    intro i hi j hj lt
    by_contra h
    have hq := re.coherent i j ⟨(pack _ hi).1,(pack _ hj).1,lt,h⟩
    exact ex.2.1 ((pack _ hi).2.2.symm.trans (hq.trans (pack _ hj).2.1))
  have safe (i) (hi : i ∈ E) : g.w.live i ∧ g.w.L i=W.L i ∧ g.w.R i=W.R i := by
    obtain ⟨l,k⟩ := mem_filter.mp hi
    obtain ⟨li,left,_,no⟩ := co _ l
    have m : g.w.live i := (re.live _).mpr ⟨li,fun e => k (.inl (re.choice.pair _ e).2)⟩
    refine ⟨m,(re.step.left i m).resolve_right (fun h => ?_),?_⟩
    · have eq : W.L i=q := h.1; omega
    rcases re.after_ _ m with ⟨⟨j,hj,_,lj,lt,bad⟩,_⟩|⟨_,e⟩
    · have hn : j<n := lj.1
      have : j=i+1 := by
        by_contra n
        exact bad ⟨i+1,by omega,by omega,by omega,no⟩
      subst j; exact (k (.inr hj)).elim
    exact e
  have se : Spaced g.w E := by
    intro i hi j hj lt
    obtain ⟨l,no⟩ := mem_filter.mp hi
    have h := (mem_filter.mp hj).1
    have hn := (a j h).1
    have far := sp i l j h lt
    exact ⟨i+1,by omega,far,(re.live _).mpr
      ⟨⟨by omega,(co _ l).2.2.2⟩,fun m => no (.inr m)⟩⟩
  let F := E.filter (fun i => W.R i=q)
  let T := E.filter (fun i => W.R i≠q)
  have fc : F.card ≤ c := by
    apply g.last.cap _ z q
    · intro i hi
      obtain ⟨e,r⟩ := mem_filter.mp hi
      obtain ⟨l,k⟩ := mem_filter.mp e
      have v := (co i l).2.1.resolve_left (fun m => k (.inl ⟨m,r⟩))
      obtain ⟨p,a',b'⟩ := safe i e
      exact ⟨p,a'.trans v,b'.trans r⟩
    · exact fun _ hi _ hj lt => se _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 lt
  have tc : T.card ≤ D c d := by
    apply twin_bound g.last (show Fork y y z y from ⟨.inr rfl,.inl fy⟩)
    refine ⟨?_,fun _ hi _ hj lt _ _ => se _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 lt⟩
    intro i hi
    obtain ⟨e,no⟩ := mem_filter.mp hi
    obtain ⟨p,a',b'⟩ := safe i e
    obtain ⟨_,l,r,_⟩ := co i (mem_filter.mp e).1
    have v := b'.trans (r.resolve_right no)
    exact ⟨p,l.imp (fun h => ⟨a'.trans h,v⟩) (fun h => ⟨a'.trans h,v⟩)⟩
  have : F.card+T.card=E.card := card_filter_add_card_filter_not (fun i => W.R i=q)
  have : P.card+E.card=A.card := card_filter_add_card_filter_not p
  omega
end BPE.Four
