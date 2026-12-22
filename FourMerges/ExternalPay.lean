import FourMerges.ExternalSort
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


theorem extSpend (g : FourRun n s G x y z z q Z b c d) (_qz : q≠z) (ne' : x≠y) (h : Rule n s B)
    (co : Color (input n s) B l x) (ly : l≠y) :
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
        have k : s (j-1+1)=y := (g.chosen _ a).2.2
        rw [Nat.sub_add_cancel p] at k
        exact ly ((co j m).2.1.symm.trans k)
      exact ⟨⟨(co j m).1,fun a => ne' ((co j m).2.2.symm.trans (g.chosen _ a).2.2)⟩,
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


def RowHigh (n : ℕ) (s : ℕ → ℕ) (x y q : ℕ) (A : Cuts) :=
  (∃ l, l≠y ∧ Color (input n s) A l x) ∨ Color (input n s) A y q

def BranchHigh (n : ℕ) (s : ℕ → ℕ) (x y q b c d : ℕ) (A : Cuts) :=
  max b (D c d)<A.card ∧ RowHigh n s x y q A

def AfterSet (A : Cuts) := A.image (fun i => i+1)
theorem afterSize : (AfterSet A).card=A.card :=
  card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)

variable (tr : Trace n s G H J K x y z z q Z u v o i j w t)
include tr

theorem rowList (ne : x≠y) (ext : Away x y z q) (a : Contest n s A B C F)
    (bad : Loss G.card H.card J.card K.card A B C F)
    (lead : Lead n s x y H.card A)
    (large : max H.card (D J.card K.card)<B.card) :
    RowHigh n s x y q B ∨ Color (input n s) B y x := by
  have no : ¬Lead n s x y H.card B := fun h =>
    Loss.distinct (bundle tr) ext.2.2.symm a bad lead.1 h.1 (by have := lead.2;omega)
      (by omega) (.inl ne)
  by_cases col : GoodEnd n s x H.card J.card K.card B
  · obtain ⟨_,l,c⟩ := col
    by_cases e : l=y
    · subst l;exact .inr c
    exact .inl (.inl ⟨l,e,c⟩)
  rcases outsideColumn tr ne ext a.b no col with (l|l)|v
  · have := l.1;omega
  · have := l.1;omega
  exact .inl (.inr v.2.1)

theorem leadSub (ne : x≠y) (lead : Lead n s x y H.card A) : A⊆G :=
  fun i h => (bundle tr).toRun.forced ne (lead.1 i h).1 (lead.1 i h).2.1 (lead.1 i h).2.2

theorem externalTx (ne : x≠y) (ext : Away x y z q)
    (h : Rule n s B) (l : Linked n s A B) (lead : Lead n s x y H.card A)
    (hi : H.card<B.card) (co : Color (input n s) B r x) (ry : r≠y) :
    Disjoint A (Spend G B) ∧ B.card ≤ (Spend G B).card+D J.card K.card := by
  refine ⟨?_,extSpend (bundle tr) ext.2.2 ne h co ry⟩
  apply disjoint_left.mpr
  intro k hk hm
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
  have b' := (mem_filter.mp hi').1
  have e : s i≠y := fun f => ry ((co i b').2.1.symm.trans f)
  have f : s (i+1)=x := (lead.1 _ hk).2.1
  have p : s (i+2)=y := (lead.1 _ hk).2.2
  have := neighborSize (Or.symm l) b' hk (b:=H.card) (fun a b =>
    shield_triple (bundle tr).toRun ne (.inl ⟨e,f,p⟩) a b)
  have := lead.2;omega

theorem cleanY (ne : x≠y) (ext : Away x y z q)
    (l : Linked n s A B) (lead : Lead n s x y H.card A)
    (hi : H.card<B.card) (co : Color (input n s) B y q) :
    Disjoint (AfterSet A) B := by
  apply disjoint_left.mpr
  intro k hk hm
  obtain ⟨i,m,rfl⟩ := mem_image.mp hk
  have e : s i=x := (lead.1 i m).2.1
  have f : s (i+1)=y := (lead.1 i m).2.2
  have p : s (i+2)≠x := fun h => ext.1 ((co _ hm).2.2.symm.trans h)
  have := neighborSize l m hm (b:=H.card) (fun a b =>
    shield_triple (bundle tr).toRun ne (.inr ⟨e,f,p⟩) a b)
  have := lead.2;omega

theorem baseY (ne : x≠y) (ext : Away x y z q) (h : Rule n s B)
    (co : Color (input n s) B y q) :
    Color w (B \ AfterSet G) y q ∧ Spaced w (B \ AfterSet G) := by
  obtain ⟨_,t'⟩ := h
  have next (k) (hk : k∈B) : k+1∉G := fun m => ext.1 ((co k hk).2.2.symm.trans (tr.first.pair _ m).2.1)
  apply still tr.second.step _ _ ext.2.1.symm ext.2.2 (.inl tr.fy)
  · intro i hi
    obtain ⟨k,m⟩ := mem_sdiff.mp hi
    have no : ¬(0<i ∧ i-1∈G) := fun a => m (mem_image.mpr ⟨_,a.2,Nat.sub_add_cancel a.1⟩)
    exact ⟨⟨(co _ k).1,fun a => ne ((tr.first.pair _ a).2.1.symm.trans (co _ k).2.1)⟩,
      (ite_eq_right no).trans (co _ k).2.1,(ite_eq_right (next i k)).trans (co _ k).2.2⟩
  intro i hi j hj lt
  have a := (mem_sdiff.mp hi).1
  have b := (mem_sdiff.mp hj).1
  have := t'.round.thin _ a _ b lt
  have hn : j<n := (co j b).1
  exact ⟨i+1,by omega,by omega,by omega,next i a⟩

theorem rowBudget (ne : x≠y) (ext : Away x y z q)
    (h : Rule n s B) (l : Linked n s A B) (lead : Lead n s x y H.card A)
    (hi : BranchHigh n s x y q H.card J.card K.card B) :
    A.card+B.card≤G.card+D J.card K.card := by
  have sub := leadSub tr ne lead
  rcases hi with ⟨big,⟨r,ry,co⟩|co⟩
  · obtain ⟨d,e⟩ := externalTx tr ne ext h l lead (by omega) co ry
    have k := card_le_card (union_subset sub (spendSub (G:=G) (A:=B)))
    rw [card_union_of_disjoint d] at k;omega
  obtain ⟨c,s'⟩ := baseY tr ne ext h co
  have k := tr.third.choice.best _ _ _ c s'
  have ds := cleanY tr ne ext l lead (by omega) co
  have le := card_le_card (union_subset (show AfterSet A ⊆ AfterSet G from image_mono _ sub)
    (show B ∩ AfterSet G ⊆ AfterSet G from inter_subset_right))
  rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_left ds),afterSize,afterSize] at le
  have := card_sdiff_add_card_inter B (AfterSet G)
  unfold D;omega
end BPE.Four

