import FourMerges.RightRun
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}


def Mix (s : ℕ → ℕ) (x q r i : ℕ) :=
  (s i=x ∧ s (i+1)=q) ∨ (s i=r ∧ s (i+1)=x)

set_option maxHeartbeats 850000 in
theorem RRun.unpaid (g : RRun n s G x z q Z b c d) (rq : r≠q) (rz : r≠z)
    (ind : Independent s x q A)
    (a : ∀ i ∈ A, i<n ∧ Mix s x q r i)
    (short : ∀ B : Cuts, B ⊆ A → Color (input n s) B x x → Short B)
    (sub : B ⊆ A) (free : ∀ i ∈ B, i ∉ G ∧ (r=x → Prev G i → i-1 ∈ A)) :
    B.card ≤ b + (D c d + if r=x then 0 else c) := by
  classical
  let W := after n s G z
  let L := if r=x then z else r
  have eq := g.ext
  have fx := g.fx
  have zf := g.diff
  unfold Away at eq
  have lq : L≠q := by unfold L;split <;> omega
  have pr (i) (hi : i ∈ B) (e : s i=r) (k : s (i+1)=x) :
      W.L i=L ∧ (r=x → Prev G i ∧ i-1∈A) := by
    by_cases t : r=x
    · have prev := (g.scan _ (a i (sub hi)).1 (e.trans t) k).resolve_left (free _ hi).1
      exact ⟨(ite_eq_left prev).trans (ite_eq_left t).symm,fun _ => ⟨prev,(free _ hi).2 t prev⟩⟩
    have no : ¬Prev G i := by
      rintro ⟨p,m⟩
      have h : s (i-1+1)=x := (g.chosen _ m).2.2
      rw [Nat.sub_add_cancel p] at h
      exact t (e.symm.trans h)
    exact ⟨(ite_eq_right no).trans (e.trans (ite_eq_right t).symm),fun j => (t j).elim⟩
  let f := fun i => if s (i+1)=q then i else i+1
  let P := B.filter (fun i => f i ∈ g.h)
  let E := B.filter (fun i => f i ∉ g.h)
  have pc : P.card ≤ b := by
    rw [←g.countH]
    apply card_le_card_of_injOn f (fun i hi => (mem_filter.mp hi).2)
    have ord (i) (hi : i ∈ P) (j) (hj : j ∈ P) (lt : i<j) (e : f i=f j) : False := by
      have m := sub (mem_filter.mp hi).1
      have k := sub (mem_filter.mp hj).1
      have ne : s i≠q := by have := (a _ m).2;unfold Mix at this;omega
      have : i+1=j := by unfold f at e; split_ifs at e <;> omega
      subst j
      have aa := (a _ m).2
      unfold Mix at aa
      apply ind i m k
      change s i≠q ∧ s (i+1)=x ∧ s (i+1+1)=q
      unfold f at e; split_ifs at e <;> omega
    intro i hi j hj e
    by_contra n
    exact (lt_or_gt_of_ne n).elim (fun l => ord _ hi _ hj l e) (fun l => ord _ hj _ hi l e.symm)
  have li (i) (hi : i ∈ E) : g.w.live i := by
    obtain ⟨m,h⟩ := mem_filter.mp hi
    obtain ⟨j,k⟩ := a _ (sub m)
    refine (g.re.live _).mpr ⟨⟨j,(free _ m).1⟩,fun b => ?_⟩
    have y : W.R i=q := (g.re.choice.pair _ b).2.2
    simp only [W,after] at y
    split at y
    · omega
    · exact h (by simpa only [f,ite_eq_left y] using b)
  have fixed (i) (hi : i ∈ E) :
      g.w.L i=W.L i ∧ g.w.R i=W.R i := by
    obtain ⟨m,h⟩ := mem_filter.mp hi
    have ne : W.L i≠q := by
      have e := (a i (sub m)).2
      unfold Mix at e
      unfold W; simp only [after];split <;> omega
    refine ⟨(g.step2.left i (li i hi)).resolve_right (fun e => ne e.1),?_⟩
    rcases g.re.after_ i (li i hi) with ⟨⟨j,hj,_,lj,lt,no⟩,_⟩|⟨_,e⟩
    · have p : W.R i=x := (g.re.coherent _ _ ⟨⟨(a _ (sub m)).1,(free _ m).1⟩,lj,lt,no⟩).trans
        (g.re.choice.pair _ hj).2.1
      simp only [W,after] at p
      split at p
      · omega
      rename_i k
      have hn : j<n := lj.1
      have v : j=i+1 := by
        by_contra bad
        exact no ⟨i+1,by omega,by omega,by omega,k⟩
      apply (h ?_).elim
      rwa [show f i=j by unfold f; split <;> omega]
    exact e
  let U := E.filter (fun i => s (i+1)=q)
  let V := E.filter (fun i => s (i+1)≠q)
  have uc : U.card ≤ if r=x then 0 else c := by
    have vals (i) (hi : i ∈ U) : g.w.L i=z ∧ g.w.R i=q ∧ r≠x := by
      obtain ⟨m,k⟩ := mem_filter.mp hi
      obtain ⟨v,h⟩ := mem_filter.mp m
      have j := sub v
      have sx : s i=x := by have := (a i j).2; unfold Mix at this; omega
      have n : i+1 ∉ G := fun w => eq.1 (k.symm.trans (g.chosen _ w).2.1)
      have right : W.R i=q := (ite_eq_right n).trans k
      have p : Prev G i := by
        by_contra no
        have left : W.L i=x := (ite_eq_right no).trans sx
        have := fullChoice g.re eq.1.symm ⟨(a _ j).1,(free _ v).1⟩ left right
        exact h (by simpa only [f,ite_eq_left k] using this)
      obtain ⟨l,k'⟩ := fixed i m
      refine ⟨l.trans (ite_eq_left p),k'.trans right,fun e => ?_⟩
      have d := (free _ v).2 e p
      have pos := p.1
      apply ind _ d (by rwa [Nat.sub_add_cancel pos])
      rw [Nat.sub_add_cancel pos,show i-1+2=i+1 by omega]
      exact ⟨fun a => eq.1 (a.symm.trans (g.chosen _ p.2).2.1),sx,k⟩
    split
    · have : U=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => (vals _ hi).2.2 (by assumption))
      simp [this]
    · apply g.last.cap _ z q
      · exact fun i hi => ⟨li i (mem_filter.mp hi).1,(vals _ hi).1,(vals _ hi).2.1⟩
      · intro i hi j hj lt
        by_contra no
        have e := g.adj _ _ ⟨li i (mem_filter.mp hi).1,li j (mem_filter.mp hj).1,lt,no⟩
        exact eq.2.2 ((vals _ hi).2.1.symm.trans (e.trans (vals _ hj).1))
  have vc : V.card ≤ D c d := by
    have vals (i) (hi : i ∈ V) : i ∈ B ∧ s i=r ∧ s (i+1)=x := by
      obtain ⟨m,k⟩ := mem_filter.mp hi
      have v := (mem_filter.mp m).1
      exact ⟨v,((a i (sub v)).2.resolve_left (fun a => k a.2))⟩
    apply twin_bound g.last (show Fork L x L z from ⟨.inl rfl,.inr fx⟩)
    constructor
    · intro i hi
      obtain ⟨m,e,k⟩ := vals _ hi
      have s' := (mem_filter.mp hi).1
      obtain ⟨l,t⟩ := fixed i s'
      have left := l.trans (pr i m e k).1
      have right : g.w.R i=x ∨ g.w.R i=z := by
        simp only [W,after] at t;split at t <;> omega
      exact ⟨li i s',right.imp (fun h => ⟨left,h⟩) (fun h => ⟨left,h⟩)⟩
    intro i hi j hj lt _ _
    obtain ⟨mi,ei,ki⟩ := vals _ hi
    obtain ⟨mj,ej,kj⟩ := vals _ hj
    have hn := (a j (sub mj)).1
    have mid : Between W i j := by
      by_cases t : r=x
      · obtain ⟨⟨ip,gp⟩,a1⟩ := (pr i mi ei ki).2 t
        obtain ⟨⟨jp,hp⟩,a2⟩ := (pr j mj ej kj).2 t
        have := gap g.sep gp hp (by omega)
        apply apart g.toRun hn
        by_contra bad
        let T : Cuts := {i-1,i,j-1,j}
        have inside : T ⊆ A := by
          intro k hk; simp only [T,mem_insert,mem_singleton] at hk
          rcases hk with rfl|rfl|rfl|rfl
          · exact a1
          · exact sub mi
          · exact a2
          · exact sub mj
        have h := short T inside (by
          intro k hk
          simp only [T,mem_insert,mem_singleton] at hk
          rcases hk with rfl|rfl|rfl|rfl
          · exact g.chosen _ gp
          · exact ⟨(a _ (sub mi)).1,ei.trans t,ki⟩
          · exact g.chosen _ hp
          · exact ⟨hn,ej.trans t,kj⟩)
        exact h (i-1) (by simp [T]) (by rw [Nat.sub_add_cancel ip];simp [T])
          (by rw [show i-1+2=j-1 by omega];simp [T])
          (by rw [show i-1+3=j by omega];simp [T])
      have dist : i+1 < j := by
        by_contra no; have : j=i+1 := by omega
        subst j; omega
      by_cases p : i+1 ∈ G
      · apply apart g.toRun hn
        by_contra bad
        have e : s (i+2)=x := (g.chosen _ p).2.2
        rw [show i+2=j by omega] at e; omega
      exact ⟨i+1,by omega,dist,by omega,p⟩
    by_contra no
    have w := (g.step2.mid i j (li _ (mem_filter.mp hi).1) (li _ (mem_filter.mp hj).1) lt mid no).2
    exact lq ((pr _ mj ej kj).1.symm.trans w)
  have : U.card+V.card=E.card := card_filter_add_card_filter_not (fun i => s (i+1)=q)
  have : P.card+E.card=B.card := card_filter_add_card_filter_not (fun i => f i∈g.h)
  omega
end BPE.Four
