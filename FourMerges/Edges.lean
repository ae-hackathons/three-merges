import FourMerges.Touch
import FourMerges.Corners
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def peak (a b c d : ℕ) := min a (min (2*b) (2*D c d))

theorem Turn.cover (g : Turn n s G x y z Z b c d)
    (k : ∀ i ∈ A, i<n ∧ (s i=x ∨ s i=y) ∧ (s (i+1)=x ∨ s (i+1)=y))
    (cl : Isolated s x y A) (sub : B ⊆ A) (free : ∀ i ∈ B, i ∉ G)
    {l m : ℕ}
    (cost : ∀ {S : Cuts} {p q : ℕ}, S ⊆ B → Color (input n s) S p q → Spaced (input n s) S →
      S.card ≤ (if p=q then l else m)) :
    B.card ≤ l+l+m := by
  classical
  let L := B.filter (fun i => s i = x)
  let R := B.filter (fun i => s i ≠ x)
  let U := R.filter (fun i => s (i+1)=y)
  let V := R.filter (fun i => s (i+1)≠y)
  have bound {S : Cuts} {p q : ℕ} (a : S ⊆ B) (col : ∀ i ∈ S, s i=p ∧ s (i+1)=q) :
      S.card ≤ (if p=q then l else m) := by
    refine cost a (fun i hi => ⟨(k i (sub (a hi))).1,col i hi⟩) ?_
    intro i hi j hj lt
    apply interval (k _ (sub (a hj))).1
    by_contra no
    have : j=i+1 := by omega
    subst j
    exact cl _ (sub (a hi)) (sub (a hj)) (.inr (.inr (by have a := col _ hi; have b := col _ hj; exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩)))
  have e : L.card ≤ l := by
    have := bound (S:=L) (p:=x) (q:=x) (filter_subset ..) (by
      intro i hi
      obtain ⟨a,e⟩ := mem_filter.mp hi
      exact ⟨e,(k i (sub a)).2.2.resolve_right (fun h => free i a (g.forced g.ne (k _ (sub a)).1 e h))⟩)
    simpa using this
  have f : U.card ≤ l := by
    have := bound (S:=U) (p:=y) (q:=y) ((filter_subset ..).trans (filter_subset ..)) (by
      intro i hi
      obtain ⟨a,b'⟩ := mem_filter.mp hi
      obtain ⟨m,no⟩ := mem_filter.mp a
      exact ⟨(k i (sub m)).2.1.resolve_left no,b'⟩)
    simpa using this
  have h : V.card ≤ m := by
    have := bound (S:=V) (p:=y) (q:=x) ((filter_subset ..).trans (filter_subset ..)) (by
      intro i hi
      obtain ⟨a,b'⟩ := mem_filter.mp hi
      obtain ⟨m,no⟩ := mem_filter.mp a
      exact ⟨(k i (sub m)).2.1.resolve_left no,(k i (sub m)).2.2.resolve_right b'⟩)
    simpa [g.ne.symm] using this
  have : U.card+V.card=R.card := card_filter_add_card_filter_not (fun i => s (i+1)=y)
  have : L.card+R.card=B.card := card_filter_add_card_filter_not (fun i => s i=x)
  omega

theorem Turn.edges (g : Turn n s G x y z Z b c d)
    (st : Step g.w t J u v o) (cap : Cap t d)
    (k : ∀ i ∈ A, i<n ∧ (s i=x ∨ s i=y) ∧ (s (i+1)=x ∨ s (i+1)=y))
    (cl : Isolated s x y A) :
    2*A.card ≤ 3*G.card+3*b+2*peak G.card b c d := by
  classical
  let B := A \ G
  let L := B.filter (fun i => 0<i ∧ i-1 ∈ G)
  let M := B.filter (fun i => ¬(0<i ∧ i-1 ∈ G))
  let R := M.filter (fun i => i+1 ∈ G)
  let E := M.filter (fun i => i+1 ∉ G)
  have eq : A.card+(G \ A).card=G.card+B.card := by
    have := card_sdiff_add_card_inter A G
    have h := card_sdiff_add_card_inter G A
    rw [inter_comm G A] at h
    unfold B; omega
  have bc : B.card ≤ peak G.card b c d + peak G.card b c d + G.card := by
    apply g.cover k cl sdiff_subset (fun _ h => (mem_sdiff.mp h).2)
    intro S p q sub co sp
    have e := g.cap _ _ _ co sp
    split
    · rename_i h; subst q
      by_cases a : S.Nonempty
      · obtain ⟨i,hi⟩ := a
        have pp : s i=p := (co _ hi).2.1
        have k' := (k _ (mem_sdiff.mp (sub hi)).1).2.1
        rw [pp] at k'
        clear pp
        rcases k' with h|h <;> subst p
        · exact le_min e ((g.aa st cap co sp).trans (min_le_left ..))
        · exact le_min e ((g.bb st cap co sp).trans (min_le_left ..))
      · rw [not_nonempty_iff_eq_empty.mp a]; simp
    · exact e
  have lc : L.card ≤ (G \ A).card := by
    have inj : (L.image (fun i => i-1)).card=L.card := by
      apply card_image_iff.mpr
      intro i hi j hj h
      have := (mem_filter.mp hi).2.1
      have := (mem_filter.mp hj).2.1
      change i-1=j-1 at h; omega
    rw [←inj]
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨a,pos,h⟩ := mem_filter.mp hi
    have j := (mem_sdiff.mp a).1
    have kn := (k _ j).2.2
    have f := g.chosen _ h
    have e : s (i-1+1)=y := f.2.2
    refine mem_sdiff.mpr ⟨h,fun m => cl _ m ?_ (.inr (.inl ⟨f.2.1,e,?_⟩))⟩
    · rwa [Nat.sub_add_cancel pos]
    · rwa [show i-1+2=i+1 by omega]
  have rc : R.card ≤ (G \ A).card := by
    have inj : (R.image (fun i => i+1)).card=R.card := card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)
    rw [←inj]
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨a,h⟩ := mem_filter.mp hi
    have j := (mem_sdiff.mp (mem_filter.mp a).1).1
    have f := g.chosen _ h
    exact mem_sdiff.mpr ⟨h,fun m => cl _ j m (.inl ⟨f.2.1,f.2.2,(k _ j).2.1⟩)⟩
  have ec : E.card ≤ b+b+b := by
    have sub : E ⊆ B := (filter_subset ..).trans (filter_subset ..)
    apply g.cover k cl (sub.trans sdiff_subset) (fun _ h => (mem_sdiff.mp (sub h)).2)
    intro S p q a co sp
    rw [ite_self]
    apply g.tail.cap _ p q
    · intro i hi
      obtain ⟨l,r⟩ := mem_filter.mp (a hi)
      obtain ⟨m,t⟩ := mem_filter.mp l
      exact ⟨⟨(co i hi).1,(mem_sdiff.mp m).2⟩,(ite_eq_right t).trans (co i hi).2.1,
        (ite_eq_right r).trans (co i hi).2.2⟩
    · intro i hi j hj lt
      have d := gap sp hi hj lt
      have l : j<n := (co _ hj).1
      exact ⟨i+1,by omega,d,by omega,(mem_filter.mp (a hi)).2⟩
  have : L.card+M.card=B.card := card_filter_add_card_filter_not (fun i => 0<i ∧ i-1 ∈ G)
  have : R.card+E.card=M.card := card_filter_add_card_filter_not (fun i => i+1 ∈ G)
  omega
end BPE.Four
