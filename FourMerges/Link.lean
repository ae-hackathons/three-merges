import FourMerges.Chain
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def Gap (s : ℕ → ℕ) (y q : ℕ) (A : Cuts) :=
  ∀ i ∈ A, i+1 ∈ A → ¬(s i=y ∧ s (i+1)=y ∧ (s (i+2)=y ∨ s (i+2)=q))

theorem Chain.link (g : Chain n s G x y z q Z b c d) {l m k : ℕ}
    (bad : l=y ∧ m=y ∧ (k=y ∨ k=q))
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=m ∧ s (i+2)=k)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) : A.card ≤ b := by
  have ne := g.ne
  have eq := g.ext
  unfold Away at eq
  obtain ⟨h,h',hk⟩ := bad
  subst l m
  let I := A.image (fun i => i+1)
  have card : I.card=A.card := card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)
  rw [←card]
  apply g.tail.cap _ y k
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨a,l,m,r⟩ := copies p hp
    have no : p+1 ∉ G := fun e => ne ((g.chosen _ e).2.1.symm.trans m)
    have left : ¬(0<p+1 ∧ p+1-1 ∈ G) := fun e => ne ((g.chosen _ e.2).2.1.symm.trans l)
    have right : p+1+1 ∉ G := by
      intro e
      have : k=x := r.symm.trans (g.chosen _ e).2.1
      omega
    exact ⟨⟨a,no⟩,(ite_eq_right left).trans m,(ite_eq_right right).trans r⟩
  · intro i hi j hj lt
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    have := far p hp w hw (by omega)
    exact apart g.toRun (copies w hw).1 (by omega)

theorem Chain.extend (g : Chain n s G x y z q Z b c d)
    (t : Tile n s P A) (old : Gap s y q B) (sub : B ⊆ P) (large : b < A.card) :
    Gap s y q (B ∪ A) := by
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
    apply g.link bad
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
    apply g.link bad
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,
        ((sh k hk).2.2.1 0 (by omega)).trans ((sh i a).2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 0 (by omega)).trans ((sh i a).2.2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 1 pos).trans ((sh i a).2.2.2.1 1 pos).symm⟩
    · intro k hk m hm lt; have := sp k hk m hm lt; omega
  · have := thin i a _ j (by omega); omega

end BPE.Four
