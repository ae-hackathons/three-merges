import FourMerges.Neighbor
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


def Spend (G A : Cuts) := (A.filter (fun i => i+1∈G)).image (fun i => i+1)

theorem spendSub : Spend G A ⊆ G := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hj).2

theorem spendApart (e : Disjoint A B) : Disjoint (Spend G A) (Spend G B) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨l,hl,eq⟩ := mem_image.mp hj
  have := Nat.succ.inj eq
  subst l
  exact disjoint_left.mp e (mem_filter.mp hk).1 (mem_filter.mp hl).1

theorem spendBound (g : FourRun n s G x y z z x Z b c d) (ne' : x≠y) (h : Rule n s B)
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

def Collect (n : ℕ) (s : ℕ → ℕ) (x y b c d : ℕ) (B : Cuts) :=
  ∃ l, Color (input n s) B l x ∧ l≠y ∧ D c d<B.card ∧ (l=x → b<B.card)

theorem leadSpend (g : FourRun n s G x y z z x Z b c d) (ne : x≠y)
    (h : Rule n s B) (l : Linked n s A B) (co : Color (input n s) A x y) (big : b<A.card)
    (v : Collect n s x y b c d B) :
    Disjoint A (Spend G B) ∧ B.card ≤ (Spend G B).card+D c d := by
  obtain ⟨r,cb,ry,hi,hx⟩ := v
  refine ⟨?_,spendBound g ne h cb ry⟩
  apply disjoint_left.mpr
  intro k hk hm
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
  have b' := (mem_filter.mp hi').1
  have a1 : s i=r := (cb i b').2.1
  have a2 : s (i+1)=x := (co _ hk).2.1
  have a3 : s (i+2)=y := (co _ hk).2.2
  have e := neighborSize (b:=if r=x then b else min b (D c d)) (Or.symm l) b' hk (by
    intro S copies far
    rw [a1,a2,a3] at copies
    have := tzCost g ne ry copies far
    split
    · exact this.1
    exact le_min this.1 (this.2 (by assumption)))
  split at e <;> omega
end BPE.Four
