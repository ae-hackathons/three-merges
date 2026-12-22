import FourMerges.Side
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def Clash (x y l m k : ℕ) := m=x ∧ (k=y ∨ (l=x ∧ k=x))
def Clean (s : ℕ → ℕ) (x y : ℕ) (A : Cuts) :=
  ∀ i ∈ A, i+1 ∈ A → ¬Clash x y (s i) (s (i+1)) (s (i+2))

theorem Side.clash (g : Side n s G x y z q Z b c d) {l m k : ℕ}
    (bad : Clash x y l m k)
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=m ∧ s (i+2)=k)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) : A.card ≤ max b (D c d) := by
  have ne := g.ne
  obtain ⟨rfl,h|⟨rfl,rfl⟩⟩ := bad
  · subst k
    have hit (i) (hi : i ∈ A) : i+1 ∈ G := by
      obtain ⟨a,_,e,f⟩ := copies i hi
      exact g.forced ne a e f
    have li (i) (hi : i ∈ A) : (after n s G z).live i :=
      ⟨by have := (copies i hi).1; omega, fun m => ne ((copies i hi).2.2.1.symm.trans (g.chosen i m).2.2)⟩
    by_cases e : l=y
    · subst l
      have a := g.ext
      have := g.fx
      refine le_trans (skipTwin g.step2 g.last ⟨.inr rfl,.inl g.fy⟩
        (show Twin (after n s G z) A y z z z from ?_) (by omega) (by omega)) (le_max_right ..)
      refine ⟨?_, fun i hi j hj lt _ _ => apart g.toRun (li j hj).1 (far i hi j hj lt)⟩
      intro i hi
      refine ⟨li i hi,?_⟩
      simp only [At,after,ite_eq_left (hit i hi),(copies i hi).2.1]
      split <;> simp
    refine le_trans (g.tail.cap A l z ?_ ?_) (le_max_left ..)
    · intro i hi
      have no : ¬(0 < i ∧ i-1 ∈ G) := by
        rintro ⟨p,a⟩
        have h : s (i-1+1) = y := (g.chosen _ a).2.2
        rw [Nat.sub_add_cancel p] at h
        exact e ((copies i hi).2.1.symm.trans h)
      exact ⟨li i hi,(ite_eq_right no).trans (copies i hi).2.1,ite_eq_left (hit i hi)⟩
    · exact fun i hi j hj lt => apart g.toRun (li j hj).1 (far i hi j hj lt)
  · exact le_trans (threeSame g.toFourRun (by unfold Flip; omega) copies far) (le_max_left ..)

theorem Side.extendClean (g : Side n s G x y z q Z b c d)
    (t : Tile n s P A) (old : Clean s x y P) (large : max b (D c d) < A.card) :
    Clean s x y (P ∪ A) := by
  intro i hi hj bad
  have thin := t.round.thin
  obtain ⟨live,l,r,L,V,sh,sp⟩ := t
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with j|j
  · exact old i a j bad
  · have pos : 0 < l := by
      by_contra no; have : l=0 := by omega
      subst l; exact (sh _ j).2.2.2.2.2.2.1 (by omega) (by simpa using a)
    let I := A.image (fun i => i-1)
    have card : I.card=A.card := by
      apply card_image_iff.mpr
      intro k hk m hm eq
      have := (sh k hk).1
      have := (sh m hm).1
      change k-1=m-1 at eq; omega
    apply Nat.not_le_of_gt large
    rw [←card]
    apply g.clash bad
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
      subst r; exact (sh i a).2.2.2.2.2.2.2 j
    apply Nat.not_le_of_gt large
    apply g.clash bad
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,
        ((sh k hk).2.2.1 0 (by omega)).trans ((sh i a).2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 0 (by omega)).trans ((sh i a).2.2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 1 pos).trans ((sh i a).2.2.2.1 1 pos).symm⟩
    · intro k hk m hm lt; have := sp k hk m hm lt; omega
  · have := thin i a _ j (by omega); omega

end BPE.Four
