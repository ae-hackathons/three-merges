import FourMerges.SelfColumn
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem singleSpend (g : FourRun n s G x x z z q Z b c d) (h : Rule n s B)
    (co : Color (input n s) B l x) (ly : l≠x) :
    B.card ≤ (Spend G B).card + D c d := by
  obtain ⟨_,t⟩ := h
  let V := B.filter (fun i => i+1 ∉ G)
  have low : V.card ≤ D c d := by
    by_cases e : V=∅
    · simp [e]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
    have k := mem_filter.mp hi
    have hn : i<n := (co i k.1).1
    have eq : s i=l := (co i k.1).2.1
    have ne : l≠z := eq ▸ g.fresh i (by omega)
    have nf : l≠Z := eq ▸ g.new2 i (by omega)
    have xf : x≠Z := (show s (i+1)=x from (co i k.1).2.2) ▸ g.new2 (i+1) (by omega)
    have fx := g.fx
    apply good g.step2 g.last (u:=l) (v:=x) _ _ (by unfold Flip;omega) ⟨nf,xf⟩
    · intro j hj
      obtain ⟨m,no⟩ := mem_filter.mp hj
      have h : ¬(0<j ∧ j-1∈G) := by
        rintro ⟨p,a⟩
        have k : s (j-1+1)=x := (g.chosen _ a).2.2
        rw [Nat.sub_add_cancel p] at k
        exact ly ((co j m).2.1.symm.trans k)
      exact ⟨⟨(co j m).1,fun a => ly ((co j m).2.1.symm.trans (g.chosen _ a).2.1)⟩,
        (ite_eq_right h).trans (co j m).2.1,(ite_eq_right no).trans (co j m).2.2⟩
    · intro j hj k hk lt
      obtain ⟨m,no⟩ := mem_filter.mp hj
      have e := (mem_filter.mp hk).1
      have hn : k<n := (co k e).1
      have := t.round.thin j m k e lt
      exact ⟨j+1,by omega,by omega,by omega,no⟩
  have e := card_filter_add_card_filter_not (s:=B) (fun i => i+1∈G)
  unfold Spend
  rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) from fun _ _ => Nat.succ.inj)]
  unfold V at low;omega


variable (tr : Trace n s G H J K x x z z q Z u v o i j w t)
include tr

theorem poolSub (co : Color (input n s) A x x) : A ⊆ Pool G := by
  intro k hk
  rcases tr.scan k (co _ hk).1 (co _ hk).2.1 (co _ hk).2.2 with a|⟨p,m⟩
  · exact mem_union_left _ a
  exact mem_union_right _ (mem_image.mpr ⟨_,m,Nat.sub_add_cancel p⟩)

theorem priorCost (lx : l≠x) (lz : l≠z) (lf : l≠Z)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=x ∧ s (i+2)=x)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) :
    A.card ≤ H.card ∧ (l≠q → A.card ≤ D J.card K.card) := by
  let g := bundle tr
  have co : Color (after n s G z) A l z := by
    intro i hi
    obtain ⟨hn,e,p,q⟩ := copies i hi
    have no : ¬(0<i ∧ i-1∈G) := by
      rintro ⟨lt,a⟩
      have h : s (i-1+1)=x := (g.chosen _ a).2.2
      rw [Nat.sub_add_cancel lt] at h
      omega
    have a : i∉G := fun h => lx (e.symm.trans (g.chosen i h).2.1)
    have b := (tr.scan _ hn p q).resolve_right (by simpa using a)
    exact ⟨⟨by omega,a⟩,(ite_eq_right no).trans e,ite_eq_left b⟩
  have sp : Spaced (after n s G z) A := fun i hi j hj lt =>
    apart g.toRun (co j hj).1.1 (far i hi j hj lt)
  refine ⟨g.tail.cap _ _ _ co sp,fun lq => ?_⟩
  exact good g.step2 g.last co sp (by unfold Flip;omega) ⟨lf,g.diff⟩


theorem noSpendOverlap (link : Linked n s A B) (a : Color (input n s) A x x)
    (b : Color (input n s) B l x) (lx : l≠x)
    (hb : (H.card<A.card ∧ H.card<B.card) ∨
      (l≠q ∧ D J.card K.card<A.card ∧ D J.card K.card<B.card)) :
    Disjoint A (Spend G B) := by
  apply disjoint_left.mpr
  intro k m v
  obtain ⟨i,hi,rfl⟩ := mem_image.mp v
  have h := (mem_filter.mp hi).1
  have e : s i=l := (b i h).2.1
  have f : s (i+1)=x := (a _ m).2.1
  have p : s (i+2)=x := (a _ m).2.2
  have hn : i<n := (b i h).1
  have lz : l≠z := e ▸ tr.fresh _ (by omega)
  have lf : l≠Z := e ▸ tr.fresh2 _ (by omega)
  rcases hb with big|⟨lq,big⟩
  · have := neighborSize (Or.symm link) h m (b:=H.card) (by
      rw [e,f,p];exact fun copies far => (priorCost tr lx lz lf copies far).1)
    omega
  have := neighborSize (Or.symm link) h m (b:=D J.card K.card) (by
    rw [e,f,p];exact fun copies far => (priorCost tr lx lz lf copies far).2 lq)
  omega

theorem selfNonX (a : Rule n s A) (no : ¬Color (input n s) A x x) :
    A.card≤M H.card J.card K.card ∧ (¬Color (input n s) A q x → A.card≤H.card+J.card) := by
  obtain ⟨_,t⟩ := a
  obtain ⟨r,l,co⟩ := t.round.color
  have fl : ¬Flip x x r l := by
    intro e; have eq : r=x ∧ l=x := e.elim id id
    rw [eq.1,eq.2] at co; exact no co
  refine ⟨regularM (bundle tr) co t.round.space fl,fun h => ?_⟩
  by_contra! big
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<A.card by omega)
  have fx := tr.fx
  have e : s k=r := (co k hk).2.1
  have f : s (k+1)=l := (co k hk).2.2
  rcases classifyBig (bundle tr) t big with a|⟨m,j,c,br⟩
  · have := (a k hk).2;unfold Flip at *;omega
  have : s k=m := (c k hk).2.1
  have : s (k+1)=j := (c k hk).2.2
  unfold Branch Hit Flip at br
  unfold Flip at fl
  have eq : r=q ∧ l=x := by omega
  rw [eq.1,eq.2] at co;exact h co

theorem selfOther (qx : q≠x) (qz : q≠z) (a : Rule n s A)
    (big : D J.card K.card<A.card) (no : ¬Ends n s x A) : Color (input n s) A x q := by
  obtain ⟨_,tile⟩ := a
  obtain ⟨l,r,co⟩ := tile.round.color
  have rx : r≠x := by rintro rfl;exact no ⟨_,co⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<A.card by omega)
  have hn : k<n := (co k hk).1
  have e : s k=l := (co k hk).2.1
  have h : s (k+1)=r := (co k hk).2.2
  have lz : l≠z := e ▸ tr.fresh _ (by omega)
  have lf : l≠Z := e ▸ tr.fresh2 _ (by omega)
  have rz : r≠z := h ▸ tr.fresh _ (by omega)
  have rf : r≠Z := h ▸ tr.fresh2 _ (by omega)
  clear e h
  let g := bundle tr
  have fx := tr.fx
  by_cases lx : l=x
  case neg =>
    obtain ⟨c,s'⟩ := still g.toRun.step co tile.round.space lx rx (.inl lx)
    have := good g.step2 g.last c s' (by unfold Flip;omega) ⟨lf,rf⟩;omega
  subst l
  by_cases rq : r=q
  · subst r;exact co
  rcases split_pair g.toRun.step co tile.round.space (by unfold Flip;omega) with ⟨m,_⟩|⟨_,tw⟩
  · exact (m rfl).elim
  have := skipTwin g.step2 g.last ⟨.inr rfl,.inl fx⟩ tw (by omega) (by omega)
  omega
end BPE.Four

