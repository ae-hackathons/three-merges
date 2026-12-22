import FourMerges.LeftRun
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

structure RRun (n : ℕ) (s : ℕ → ℕ) (G : Cuts) (x z q Z b c d : ℕ)
    extends FourRun n s G x x z x q Z b c d where
  ext : Away x x z q
  xf : x ≠ Z
  qf : q ≠ Z
  re : Rewrite (after n s G z) w h x q Z
  countH : h.card=b
  adj : ∀ i j, Neighbors w i j → w.R i=w.L j

theorem RRun.finalPair (g : RRun n s G x z q Z b c d)
    (a : i+1<n) (nq : s i≠q) (l : s (i+1)=x) (r : s (i+2)=q) :
    (i ∈ G ∧ g.w.live (i+1) ∧ g.w.L (i+1)=z ∧ g.w.R (i+1)=q) ∨
    (i ∉ G ∧ i+1 ∈ g.h ∧ g.w.live i ∧ g.w.L i=(after n s G z).L i ∧ g.w.R i=Z) := by
  have ex := g.ext
  have fx := g.fx
  unfold Away at ex
  have no : i+1 ∉ G := fun e => ex.1 (r.symm.trans (g.chosen _ e).2.2)
  have no' : i+2 ∉ G := fun e => ex.1 (r.symm.trans (g.chosen _ e).2.1)
  have li : (after n s G z).live (i+1) := ⟨a,no⟩
  have ri : (after n s G z).R (i+1)=q := (ite_eq_right no').trans r
  by_cases e : i ∈ G
  · have le : (after n s G z).L (i+1)=z := ite_eq_left ⟨by omega,e⟩
    have m : g.w.live (i+1) := (g.re.live _).mpr ⟨li,fun k =>
      fx ((g.re.choice.pair _ k).2.1.symm.trans le)⟩
    exact .inl ⟨e,m,((g.step2.left _ m).resolve_right (by omega)).trans le,
      ((g.step2.right _ m).resolve_right (by omega)).trans ri⟩
  have neg : ¬(0<i+1 ∧ i+1-1 ∈ G) := by simpa using e
  have hit := fullChoice g.re ex.1.symm li ((ite_eq_right neg).trans l) ri
  have liv : (after n s G z).live i := ⟨by omega,e⟩
  have m : g.w.live i := (g.re.live _).mpr ⟨liv,fun j => by
    obtain ⟨_,_,_,_⟩ := g.re.choice.space _ j _ hit (by omega); omega⟩
  have near : Neighbors (after n s G z) i (i+1) :=
    ⟨liv,li,by omega,by rintro ⟨_,_,_,_⟩;omega⟩
  have endR := ((g.re.after_ i m).resolve_right (fun p => p.1 ⟨_,hit,near⟩)).2
  right
  refine ⟨e,hit,m,?_,endR⟩
  rcases g.step2.left _ m with p|p
  · exact p
  · have eq := p.1
    simp only [after] at eq
    split at eq
    · omega
    · omega

theorem RRun.triple (g : RRun n s G x z q Z b c d) {l m k : ℕ}
    (bad : l≠q ∧ m=x ∧ k=q)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=m ∧ s (i+2)=k)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) : A.card ≤ D c d := by
  have fx := g.fx
  have qz := g.ext.2.2
  have zf := g.diff
  have qf := g.qf
  obtain ⟨lq,me,ke⟩ := bad
  subst m k
  let f := fun i => if i∈G then i+1 else i
  let I := A.image f
  let t := if l=x then z else l
  have card : I.card=A.card := by
    apply card_image_iff.mpr
    intro i hi j hj eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with a|a
    · have := far _ hi _ hj a; unfold f at eq; split_ifs at eq <;> omega
    · have := far _ hj _ hi a; unfold f at eq; split_ifs at eq <;> omega
  have h (j) (hj : j ∈ I) : g.w.live j ∧ g.w.L j=t ∧
      (g.w.R j=q ∨ g.w.R j=Z) ∧ t≠q ∧ t≠Z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨a,b,c,e⟩ := copies _ hi
    have lf : l≠Z := b ▸ g.new2 _ (by omega)
    rcases g.finalPair a (fun h => lq (b.symm.trans h)) c e with ⟨m,li,r,p⟩|⟨no,_,li,r,p⟩
    · have le := b.symm.trans (show s i=x from (g.chosen _ m).2.1)
      simp only [f,ite_eq_left m,t,ite_eq_left le]
      exact ⟨li,r,.inl p,qz.symm,zf⟩
    · simp only [f,ite_eq_right no]
      have eq : (after n s G z).L i=t := by
        by_cases h : l=x
        · have j := (g.scan _ (by omega) (b.trans h) c).resolve_left no
          exact (ite_eq_left j).trans (ite_eq_left h).symm
        have s' : ¬(0<i ∧ i-1∈G) := by
          rintro ⟨j,m⟩
          have a : s (i-1+1)=x := (g.chosen _ m).2.2
          rw [Nat.sub_add_cancel j] at a
          exact h (b.symm.trans a)
        exact (ite_eq_right s').trans (b.trans (ite_eq_right h).symm)
      exact ⟨li,r.trans eq,.inr p,by unfold t;split <;> omega,by unfold t;split <;> omega⟩
  rw [←card]
  apply twin_bound g.last (show Fork t q t Z from ⟨.inl rfl,.inr qf⟩)
  constructor
  · intro i hi
    obtain ⟨a,b,c,_⟩ := h _ hi
    exact ⟨a,c.imp (fun e => ⟨b,e⟩) (fun e => ⟨b,e⟩)⟩
  · intro i hi j hj lt _ _
    obtain ⟨a,_,e,p,r⟩ := h _ hi
    obtain ⟨b,l,_⟩ := h _ hj
    by_contra no
    have := g.adj _ _ ⟨a,b,lt,no⟩
    omega

def Independent (s : ℕ → ℕ) (x q : ℕ) (A : Cuts) :=
  ∀ i ∈ A, i+1 ∈ A → ¬(s i≠q ∧ s (i+1)=x ∧ s (i+2)=q)

theorem RRun.extend (g : RRun n s G x z q Z b c d)
    (t : Tile n s P A) (old : Independent s x q B) (sub : B ⊆ P) (large : D c d < A.card) :
    Independent s x q (B ∪ A) := by
  intro i hi hj bad
  have thin := t.round.thin
  obtain ⟨live,l,r,L,V,sh,sp⟩ := t
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with j|j
  · exact old i a j bad
  · have pos : 0 < l := by
      by_contra no; have : l=0 := by omega
      subst l; exact (sh _ j).2.2.2.2.2.2.1 (by omega) (by simpa using sub a)
    let I := A.image (fun i => i-1)
    have card : I.card=A.card := by
      apply card_image_iff.mpr
      intro k hk m hm eq
      have := (sh k hk).1
      have := (sh m hm).1
      change k-1=m-1 at eq; omega
    apply Nat.not_le_of_gt large
    rw [←card]
    apply g.triple bad
    · intro k hk
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
      have := (sh m hm).1
      rw [show m-1+2=m+1 by omega,Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact ⟨(live m hm).1,((sh m hm).2.2.1 1 pos).trans ((sh _ j).2.2.1 1 pos).symm,
        ((sh m hm).2.2.1 0 (by omega)).trans ((sh _ j).2.2.1 0 (by omega)).symm,
        ((sh m hm).2.2.2.1 0 (by omega)).trans ((sh _ j).2.2.2.1 0 (by omega)).symm⟩
    · intro k hk m hm lt
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      have := (sh w hw).1
      have := sp w hw v hv (by omega)
      omega
  · have pos : 0 < r := by
      by_contra no; have : r = 0 := by omega
      subst r; exact (sh i a).2.2.2.2.2.2.2 (sub j)
    apply Nat.not_le_of_gt large
    apply g.triple bad
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,
        ((sh k hk).2.2.1 0 (by omega)).trans ((sh i a).2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 0 (by omega)).trans ((sh i a).2.2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 1 pos).trans ((sh i a).2.2.2.1 1 pos).symm⟩
    · intro k hk m hm lt; have := sp k hk m hm lt; omega
  · have := thin i a _ j (by omega); omega

end BPE.Four
