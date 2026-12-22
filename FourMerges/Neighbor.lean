import FourMerges.Different
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}

theorem leftNeighbor (t : Tile n s P A) (sub : B⊆P)
    (a : i∈B) (j : i+1∈A)
    (bound : ∀ {S : Cuts}, (∀ k∈S, k+1<n ∧ s k=s i ∧ s (k+1)=s (i+1) ∧ s (k+2)=s (i+2)) →
      (∀ k∈S, ∀ j∈S, k<j → k+2<j) → S.card≤b) : A.card≤b := by
  obtain ⟨live,l,r,L,V,sh,sp⟩ := t
  have pos : 0 < l := by
    by_contra no; have : l=0 := by omega
    subst l; exact (sh _ j).2.2.2.2.2.2.1 (by omega) (by simpa using sub a)
  let I := A.image (fun i => i-1)
  have card : I.card=A.card := by
    apply card_image_iff.mpr
    intro k hk m hm eq
    have := (sh k hk).1
    have := (sh m hm).1
    change k-1=m-1 at eq; omega
  rw [←card]
  apply bound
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

theorem rightNeighbor (t : Tile n s P A) (sub : B⊆P)
    (a : i∈A) (j : i+1∈B)
    (bound : ∀ {S : Cuts}, (∀ k∈S, k+1<n ∧ s k=s i ∧ s (k+1)=s (i+1) ∧ s (k+2)=s (i+2)) →
      (∀ k∈S, ∀ j∈S, k<j → k+2<j) → S.card≤b) : A.card≤b := by
  obtain ⟨live,l,r,L,V,sh,sp⟩ := t
  have pos : 0 < r := by
    by_contra no; have : r = 0 := by omega
    subst r; exact (sh i a).2.2.2.2.2.2.2 (sub j)
  apply bound
  · intro k hk
    exact ⟨by have := (sh k hk).2.1; omega,
      ((sh k hk).2.2.1 0 (by omega)).trans ((sh i a).2.2.1 0 (by omega)).symm,
      ((sh k hk).2.2.2.1 0 (by omega)).trans ((sh i a).2.2.2.1 0 (by omega)).symm,
      ((sh k hk).2.2.2.1 1 pos).trans ((sh i a).2.2.2.1 1 pos).symm⟩
  · intro k hk m hm lt; have := sp k hk m hm lt; omega


theorem neighborSize (order : Linked n s A B) (a : i∈A) (j : i+1∈B)
    (bound : ∀ {S : Cuts}, (∀ k∈S, k+1<n ∧ s k=s i ∧ s (k+1)=s (i+1) ∧ s (k+2)=s (i+2)) →
      (∀ k∈S, ∀ j∈S, k<j → k+2<j) → S.card≤b) :
    A.card≤b ∨ B.card≤b := by
  rcases order with ⟨_,t,sub⟩|⟨_,t,sub⟩
  · exact .inr (leftNeighbor t sub a j bound)
  exact .inl (rightNeighbor t sub a j bound)

theorem tzCost (g : FourRun n s G x y z z x Z b c d) (ne : x≠y) (dif : l≠y)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=x ∧ s (i+2)=y)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) :
    A.card ≤ b ∧ (l≠x → A.card ≤ D c d) := by
  have co : Color (after n s G z) A l z := by
    intro i hi
    obtain ⟨hn,e,p,q⟩ := copies i hi
    have no : ¬(0<i ∧ i-1∈G) := by
      rintro ⟨lt,a⟩
      have h : s (i-1+1)=y := (g.chosen _ a).2.2
      rw [Nat.sub_add_cancel lt] at h
      omega
    exact ⟨⟨by omega,fun a => ne (p.symm.trans (g.chosen _ a).2.2)⟩,
      (ite_eq_right no).trans e,ite_eq_left (g.forced ne hn p q)⟩
  have sp : Spaced (after n s G z) A := fun i hi j hj lt =>
    apart g.toRun (co j hj).1.1 (far i hi j hj lt)
  refine ⟨g.tail.cap _ _ _ co sp,?_⟩
  intro lx
  by_cases e : A=∅
  · simp [e]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
  have lf : l≠Z := (copies i hi).2.1 ▸ g.new2 i (by have := (copies i hi).1;omega)
  have := g.fx
  exact good g.step2 g.last co sp (by unfold Flip;omega) ⟨lf,g.diff⟩
end BPE.Four
