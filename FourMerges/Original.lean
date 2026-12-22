import FourMerges.BothRuns
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem RRun.full (g : RRun n s G x z q Z b c d)
    (ind : Independent s x q A) (inner : Inner n s x A)
    (a : ∀ i ∈ A, i<n ∧ (Mix s x q x i ∨ (s i=q ∧ s (i+1)=x))) :
    A.card ≤ G.card + (b+D c d) + min G.card (2*b) := by
  classical
  let U := A.filter (fun i => s i≠q)
  let V := A.filter (fun i => ¬s i≠q)
  have ex := g.ext.1
  have sub : U ⊆ A := filter_subset ..
  have co (i) (hi : i ∈ U) : i<n ∧ Mix s x q x i := by
    obtain ⟨m,e⟩ := mem_filter.mp hi
    exact ⟨(a i m).1,(a i m).2.resolve_right (fun h => e h.1)⟩
  have vc : V.card ≤ min G.card (2*b) := by
    apply g.qcap
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    have k := (a i m).2
    unfold Mix at k
    exact ⟨(a i m).1,show s i=q by omega,show s (i+1)=x by omega⟩
  have uc : U.card ≤ G.card+(b+D c d) := by
    apply BPE.pay
    intro E e
    have t := g.unpaid (r:=x) ex.symm g.fx (A:=U) (B:=E)
      (fun i m k => ind i (sub m) (sub k)) co
      (fun _ h v => inner _ (h.trans sub) v) (fun _ hi => (e _ hi).1)
      (fun _ hi => ⟨(e _ hi).2.1,fun _ => (e _ hi).2.2⟩)
    simpa using t
  have : U.card+V.card=A.card := card_filter_add_card_filter_not (fun i => s i≠q)
  omega

theorem self_then_left (tr : Trace n s G H J K x x z x q Z u v o i j w t)
    (ext : Away x x z q) (xf : x ≠ Z) (qf : q≠Z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  let g : RRun n s G x z q Z H.card J.card K.card :=
    ⟨bundle tr,ext,xf,qf,tr.second,rfl,tr.third.coherent⟩
  let R := S3 H.card J.card K.card
  have mono := g.mono
  have le : D J.card K.card ≤ R := by unfold R S3 D; omega
  have st := tr.third.step
  have cap := tr.fourth.best
  have big := g.bigTotal t1 t2 t3 t4
  by_cases act : Active x z q Z v
  · have first : Limit n s R (Special s n x x) (G.card-R) :=
      fun w => Stack.first (g.smallPay st cap act) le_rfl w
    apply runCost mono big
    exact total (splitLimit first (splitLimit (colorLimit g.qcap)
      (g.pairLimit act le))) (fun w h => g.sort st cap w h) t1 t2 t3 t4
  by_cases h : R < A.card ∧ R < B.card ∧ R < C.card ∧ R < F.card
  case neg => exact g.few st cap t1 t2 t3 t4 h
  have card : A.card+B.card+C.card+F.card=(A ∪ B ∪ C ∪ F).card := by
    rw [sumcard t4 (Subset.refl _),sumcard t3 (Subset.refl _),sumcard t2 (Subset.refl _)]
  by_cases sm : Inner n s x (A ∪ B ∪ C ∪ F)
  case neg => exact g.crowded t1 t2 t3 t4 card sm
  obtain ⟨a,b,c,f⟩ := h
  have m := g.extend t1 (B:=∅) (by simp [Independent]) (Subset.refl _) (le.trans_lt a)
  rw [empty_union] at m
  have ind := g.extend t4 (g.extend t3 (g.extend t2 m (Subset.refl _) (le.trans_lt b))
    (Subset.refl _) (le.trans_lt c)) (Subset.refl _) (le.trans_lt f)
  have cl {P T : Cuts} (t : Tile n s P T) (l : R<T.card) (i) (hi : i∈T) :
      i<n ∧ (Mix s x q x i ∨ (s i=q ∧ s (i+1)=x)) := by
    refine ⟨(t.live _ hi).1,?_⟩
    rcases g.sort st cap t l with p|p|p|p
    · exact .inl (.inr ((p _ hi).2.elim id id))
    · exact .inr (p _ hi).2
    · exact .inl (.inl (p _ hi).2)
    · exact (act p.1).elim
  have e := g.full ind sm (by
    intro i hi
    rcases mem_union.mp hi with e|e
    · rcases mem_union.mp e with e|e
      · rcases mem_union.mp e with e|e
        · exact cl t1 a _ e
        · exact cl t2 b _ e
      · exact cl t3 c _ e
    · exact cl t4 f _ e)
  unfold D at e
  omega

/-- The sharp bound whenever greedy chooses two original letters in round two. -/
theorem original_four {p : ℕ} (tr : Trace n s G H J K x y z p q Z u v o i j w t)
    (lp : p≠z) (rq : q≠z)
    (t1 : Tile n s ∅ A) (t2 : Tile n s A B) (t3 : Tile n s (A ∪ B) C)
    (t4 : Tile n s (A ∪ B ∪ C) F) :
    9*(A.card+B.card+C.card+F.card) ≤ 16*(G.card+H.card+J.card+K.card) := by
  by_cases e : H.card=0
  · exact exhausted tr e t1 t2 t3 t4
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<H.card by omega)
  have nk : k<n := (tr.second.choice.pair _ hk).1.1
  have pf : p≠Z := by
    have l := (tr.second.choice.pair _ hk).2.1
    have := tr.fresh2 k (by omega)
    have := tr.diff
    simp only [after] at l; split at l <;> omega
  have qf : q≠Z := by
    have r := (tr.second.choice.pair _ hk).2.2
    have := tr.fresh2 (k+1) (by omega)
    have := tr.diff
    simp only [after] at r; split at r <;> omega
  by_contra! fail
  obtain ⟨eq,choice,diff⟩ := ((counterexample_shape tr t1 t2 t3 t4 fail).resolve_left lp).resolve_left rq
  subst y
  apply Nat.not_le_of_gt fail
  rcases choice with h|h
  · subst p
    exact self_then_left tr (by unfold Away;omega) pf qf t1 t2 t3 t4
  · subst q
    exact self_then_right tr (by unfold Away;omega) qf t1 t2 t3 t4

end BPE.Four
