import FourMerges.TriplesBound
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

def Pool (G : Cuts) := G ∪ G.image (fun i => i+1)

theorem pool_card (G : Cuts) : (Pool G).card ≤ 2*G.card := by
  unfold Pool
  have := card_union_le G (G.image (fun i => i+1))
  have := card_image_le (s:=G) (f:=fun i => i+1)
  omega

variable (tr : Trace n s G H J K x x z z x Z u v o i j w t)
include tr

theorem selfSub (co : Color (input n s) A x x) : A ⊆ Pool G := by
  intro k hk
  rcases tr.scan k (co _ hk).1 (co _ hk).2.1 (co _ hk).2.2 with a|⟨p,m⟩
  · exact mem_union_left _ a
  exact mem_union_right _ (mem_image.mpr ⟨_,m,Nat.sub_add_cancel p⟩)

theorem preCost (lx : l≠x) (lz : l≠z) (lf : l≠Z)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=x ∧ s (i+2)=x)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) :
    A.card ≤ D J.card K.card := by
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
  exact good g.step2 g.last co sp (by unfold Flip;omega) ⟨lf,g.diff⟩

theorem put (xf : x≠Z) (a : Contest n s A B C F)
    (ha : HeavySelf n s x J.card K.card A) (hb : HeavySelf n s x J.card K.card B)
    (no : ¬HeavySelf n s x J.card K.card C) :
    ∃ U : Cuts, U ⊆ Pool G ∧ C.card ≤ U.card+D J.card K.card ∧ Disjoint (A ∪ B) U ∧
      ∀ k∈U, (k∈G ∧ k-1∈C) ∨ (k∉G ∧ k∈C) := by
  by_cases low : C.card ≤ D J.card K.card
  · exact ⟨∅,empty_subset _,by simpa using low,by simp,by simp⟩
  obtain ⟨_,tc⟩ := a.c
  obtain ⟨l,r,co⟩ := tc.round.color
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<C.card by omega)
  have hn : k<n := (co k hk).1
  have el : s k=l := (co k hk).2.1
  have er : s (k+1)=r := (co k hk).2.2
  have lz : l≠z := el ▸ tr.fresh _ (by omega)
  have lf : l≠Z := el ▸ tr.fresh2 _ (by omega)
  have rz : r≠z := er ▸ tr.fresh _ (by omega)
  have rf : r≠Z := er ▸ tr.fresh2 _ (by omega)
  clear el er
  let g := bundle tr
  have fx := tr.fx
  by_cases lx : l=x
  · subst l
    have rx : r≠x := fun e => no ⟨by omega,by rw [e] at co; exact co⟩
    let U := C.filter (fun i => 0<i ∧ i-1∈G)
    let V := C.filter (fun i => ¬(0<i ∧ i-1∈G))
    have ng (k) (m : k∈C) : k∉G := fun y => rx ((co k m).2.2.symm.trans (tr.first.pair k y).2.2)
    have next (k) (m : k∈C) : k+1∉G := fun y => rx ((co k m).2.2.symm.trans (tr.first.pair _ y).2.1)
    have cv : Color (after n s G z) V x r := by
      intro k hk
      obtain ⟨m,h⟩ := mem_filter.mp hk
      exact ⟨⟨(co _ m).1,ng _ m⟩,(ite_eq_right h).trans (co _ m).2.1,
        (ite_eq_right (next _ m)).trans (co _ m).2.2⟩
    have sp : Spaced (after n s G z) V := by
      intro k hk j hj lt
      have h := (mem_filter.mp hk).1
      have m := (mem_filter.mp hj).1
      have := tc.round.thin _ h _ m lt
      have := (cv j hj).1.1
      exact ⟨k+1,by omega,by omega,by omega,next k h⟩
    have cap := good g.step2 g.last cv sp (by unfold Flip;omega) ⟨xf,rf⟩
    have sum : U.card+V.card=C.card := card_filter_add_card_filter_not _
    refine ⟨U,?_,by omega,Disjoint.mono_right (filter_subset ..)
      (disjoint_union_left.mpr ⟨a.ac.sep,a.bc.sep⟩),fun k hk => ?_⟩
    · intro k hk
      obtain ⟨h,p,m⟩ := mem_filter.mp hk
      exact mem_union_right _ (mem_image.mpr ⟨_,m,Nat.sub_add_cancel p⟩)
    have m := (mem_filter.mp hk).1
    exact .inr ⟨ng k m,m⟩
  by_cases rx : r=x
  case neg =>
    obtain ⟨c,s'⟩ := still g.toRun.step co tc.round.space lx rx (.inl lx)
    exact (low (good g.step2 g.last c s' (by unfold Flip;omega) ⟨lf,rf⟩)).elim
  subst r
  have apart' {S} (hs : HeavySelf n s x J.card K.card S) (link : Linked n s S C) :
      Disjoint S (Spend G C) := by
    apply disjoint_left.mpr
    intro k m v
    obtain ⟨i,hi,rfl⟩ := mem_image.mp v
    have h := (mem_filter.mp hi).1
    have e : s i=l := (co i h).2.1
    have f : s (i+1)=x := (hs.2 _ m).2.1
    have p : s (i+2)=x := (hs.2 _ m).2.2
    have := neighborSize (Or.symm link) h m (b:=D J.card K.card) (by
      rw [e,f,p];exact fun copies far => preCost tr lx lz lf copies far)
    have := hs.1;omega
  refine ⟨Spend G C,spendSub.trans subset_union_left,?_,
    disjoint_union_left.mpr ⟨apart' ha a.ac,apart' hb a.bc⟩,?_⟩
  · let V := C.filter (fun i => i+1∉G)
    have cv : Color (after n s G z) V l x := by
      intro k hk
      obtain ⟨m,h⟩ := mem_filter.mp hk
      have prev : ¬(0<k ∧ k-1∈G) := by
        rintro ⟨p,y⟩
        have e : s (k-1+1)=x := (tr.first.pair _ y).2.2
        rw [Nat.sub_add_cancel p] at e
        exact lx ((co k m).2.1.symm.trans e)
      exact ⟨⟨(co _ m).1,fun y => lx ((co k m).2.1.symm.trans (tr.first.pair k y).2.1)⟩,
        (ite_eq_right prev).trans (co _ m).2.1,(ite_eq_right h).trans (co _ m).2.2⟩
    have sp : Spaced (after n s G z) V := by
      intro k hk j hj lt
      have := tc.round.thin _ (mem_filter.mp hk).1 _ (mem_filter.mp hj).1 lt
      have := (cv j hj).1.1
      exact ⟨k+1,by omega,by omega,by omega,(mem_filter.mp hk).2⟩
    have cap := good g.step2 g.last cv sp (by unfold Flip;omega) ⟨lf,xf⟩
    have e := card_filter_add_card_filter_not (s:=C) (fun i => i+1∈G)
    unfold Spend
    rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) from fun _ _ => Nat.succ.inj)]
    unfold V at cap;omega
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact .inl ⟨(mem_filter.mp hi).2,by simpa using (mem_filter.mp hi).1⟩
end BPE.Four

