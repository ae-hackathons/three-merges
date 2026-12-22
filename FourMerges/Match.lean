import FourMerges.Priority
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def CrossFree (s : ℕ → ℕ) (x q : ℕ) (A : Cuts) :=
  ∀ i ∈ A, i+1 ∈ A → ¬(s i=q ∧ s (i+1)=x ∧ s (i+2)≠x ∧ s (i+2)≠q)

def Match (n : ℕ) (s : ℕ → ℕ) (x z q Z r : ℕ) (A : Cuts) :=
  Color (input n s) A q x ∨
  (r≠x ∧ r≠z ∧ r≠q ∧ r≠Z ∧ Color (input n s) A x r)

def Form (n : ℕ) (s : ℕ → ℕ) (x z q Z r : ℕ) (i : ℕ) :=
  i<n ∧ ((s i=q ∧ s (i+1)=x) ∨ (r≠x ∧ r≠z ∧ r≠q ∧ r≠Z ∧ s i=x ∧ s (i+1)=r))

theorem Priority.extend (g : Priority n s G x z q Z b c d)
    (t : Tile n s P A) (old : CrossFree s x q B) (sub : B ⊆ P) (large : c < A.card) :
    CrossFree s x q (B ∪ A) := by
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
    apply g.trip bad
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
    apply g.trip bad
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,
        ((sh k hk).2.2.1 0 (by omega)).trans ((sh i a).2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 0 (by omega)).trans ((sh i a).2.2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 1 pos).trans ((sh i a).2.2.2.1 1 pos).symm⟩
    · intro k hk m hm lt; have := sp k hk m hm lt; omega
  · have := thin i a _ j (by omega); omega

theorem Priority.matchCost (g : Priority n s G x z q Z b c d)
    (co : ∀ i ∈ A, Form n s x z q Z r i) (sp : Sparse A) : A.card ≤ b+(c+D c d) := by
  classical
  rw [←g.countH]
  apply BPE.pay
  intro E h
  let W := after n s G z
  have ex := g.ext
  unfold Away at ex
  have ne := g.fx
  have mid (i) (hi : i ∈ E) : W.live i ∧
      ((W.L i=q ∧ W.R i=z) ∨ (r≠z ∧ r≠q ∧ (W.L i=x ∨ W.L i=z) ∧ W.R i=r)) := by
    obtain ⟨a,no,_⟩ := h i hi
    obtain ⟨l,k|k⟩ := co _ a
    · have li : W.live i := ⟨l,fun m => ex.1 (k.1.symm.trans (g.chosen _ m).2.1)⟩
      have p : ¬(0<i ∧ i-1 ∈ G) := by
        rintro ⟨j,m⟩
        have e : s (i-1+1)=x := (g.chosen _ m).2.2
        rw [Nat.sub_add_cancel j] at e
        exact ex.1 (k.1.symm.trans e)
      have lq : W.L i=q := (ite_eq_right p).trans k.1
      refine ⟨li,.inl ⟨lq,?_⟩⟩
      by_cases m : i+1 ∈ G
      · exact ite_eq_left m
      exact (no (fullChoice g.re ex.1 li lq ((ite_eq_right m).trans k.2))).elim
    · obtain ⟨rx,rz,rq,_,a,b⟩ := k
      have no : i+1 ∉ G := fun e => rx (b.symm.trans (g.chosen _ e).2.1)
      exact ⟨⟨l,fun e => rx (b.symm.trans (g.chosen _ e).2.2)⟩,.inr ⟨rz,rq,by
        simp only [W,after,a]; split <;> simp,(ite_eq_right no).trans b⟩⟩
  have li (i) (hi : i ∈ E) : g.w.live i := (g.re.live _).mpr ⟨(mid i hi).1,(h i hi).2.1⟩
  have same (i) (hi : i ∈ E) : g.w.L i=W.L i ∧ g.w.R i=W.R i := by
    have nm : W.R i≠q := by have := (mid i hi).2; omega
    refine ⟨?_,(g.step2.right i (li _ hi)).resolve_right (fun t => nm t.1)⟩
    rcases g.re.before i (li i hi) with ⟨⟨j,hj,_,_,lt,no⟩,_⟩|⟨_,e⟩
    · have me : j+1 ∉ G := by
        have a : W.R j=x := (g.re.choice.pair _ hj).2.2
        exact fun m => ne (a.symm.trans (ite_eq_left m))
      have hn : i<n := (mid i hi).1.1
      have e : j+1=i := by
        by_contra b
        exact no ⟨j+1,by omega,by omega,by omega,me⟩
      have b : Prev g.h i := ⟨by omega,by rwa [show i-1=j by omega]⟩
      have := sp _ ((h i hi).2.2 b) i (h i hi).1 (by omega)
      omega
    exact e
  have between (i) (hi : i ∈ E) (j) (hj : j ∈ E) (l : i<j) (eq : W.L i=W.L j) :
      Between g.w i j := by
    have lt := sp i (h i hi).1 j (h j hj).1 l
    have hn : j<n := (mid _ hj).1.1
    have m : Between W i j := by
      by_cases v : i+1 ∈ G
      · by_cases dist : i+2<j
        · exact apart g.toRun hn dist
        have e : j=i+2 := by omega
        have a : W.L j=z := ite_eq_left ⟨by omega,by rwa [show j-1=i+1 by omega]⟩
        have k : W.R i=z := ite_eq_left v
        have b := (mid _ hi).2
        omega
      exact ⟨i+1,by omega,lt,by omega,v⟩
    by_contra no
    have e : W.R i=q := (g.step2.mid i j (li _ hi) (li _ hj) l m no).1
    have := (mid i hi).2
    omega
  let U := E.filter (fun i => W.L i=q)
  let V := E.filter (fun i => W.L i≠q)
  have a : U.card≤c := by
    apply g.last.cap _ q z
    · intro i a
      obtain ⟨hi,hq⟩ := mem_filter.mp a
      have k := (mid _ hi).2
      have := same _ hi
      exact ⟨li _ hi,by omega,by omega⟩
    · intro i hi j hj lt
      exact between _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 lt
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have b : V.card≤D c d := by
    apply twin_bound g.last (show Fork x r z r from ⟨.inr rfl,.inl ne⟩)
    constructor
    · intro i h
      obtain ⟨hi,hq⟩ := mem_filter.mp h
      have k := (mid _ hi).2
      have := same _ hi
      exact ⟨li _ hi,by unfold At;omega⟩
    · intro i hi j hj lt e _
      have m := (mem_filter.mp hi).1
      have n := (mem_filter.mp hj).1
      exact between _ m _ n lt ((same i m).1.symm.trans (e.trans (same j n).1))
  have : U.card + V.card = E.card := card_filter_add_card_filter_not (fun i => W.L i=q)
  omega
end BPE.Four
