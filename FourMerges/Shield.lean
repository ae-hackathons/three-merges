import FourMerges.Mixed
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def Shield (s : ℕ → ℕ) (x y : ℕ) (A : Cuts) :=
  ∀ i ∈ A, i+1 ∈ A → ¬((s i≠y ∧ s (i+1)=x ∧ s (i+2)=y) ∨
    (s i=x ∧ s (i+1)=y ∧ s (i+2)≠x))

theorem shield_triple (g : Run n s G x y z b c) (ne : x≠y) {l m k : ℕ}
    (bad : (l≠y ∧ m=x ∧ k=y) ∨ (l=x ∧ m=y ∧ k≠x))
    (copies : ∀ i ∈ A, i+1 < n ∧ s i=l ∧ s (i+1)=m ∧ s (i+2)=k)
    (far : ∀ i ∈ A, ∀ j ∈ A, i < j → i+2 < j) : A.card ≤ b := by
  rcases bad with ⟨dif,rfl,rfl⟩|⟨rfl,rfl,dif⟩
  · apply g.tail.cap A l z
    · intro i hi
      obtain ⟨hn,e,p,q⟩ := copies i hi
      have no : ¬(0<i ∧ i-1∈G) := by
        rintro ⟨lt,a⟩
        have h : s (i-1+1)=k := (g.chosen _ a).2.2
        rw [Nat.sub_add_cancel lt] at h
        omega
      exact ⟨⟨by omega,fun a => ne (p.symm.trans (g.chosen _ a).2.2)⟩,
        (ite_eq_right no).trans e,ite_eq_left (g.forced ne hn p q)⟩
    exact fun i hi j hj lt => apart g (by have := (copies j hj).1;omega) (far i hi j hj lt)
  let I := A.image (fun i => i+1)
  have eq : I.card=A.card := card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
  rw [←eq]
  apply g.tail.cap I z k
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨hn,e,p,q⟩ := copies r hr
    have no : r+2 ∉ G := fun a => dif (q.symm.trans (g.chosen _ a).2.1)
    exact ⟨⟨hn,fun a => ne ((g.chosen _ a).2.1.symm.trans p)⟩,
      ite_eq_left ⟨by omega,g.forced ne (by omega) e p⟩,(ite_eq_right no).trans q⟩
  intro i hi j hj lt
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
  exact apart g (copies w hw).1 (by have := far v hv w hw (by omega);omega)

theorem shield_add (g : Run n s G x y z b c) (ne : x≠y)
    (t : Tile n s P A) (old : Shield s x y B) (sub : B ⊆ P) (large : b < A.card) :
    Shield s x y (B ∪ A) := by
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
    apply shield_triple g ne bad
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
    apply shield_triple g ne bad
    · intro k hk
      exact ⟨by have := (sh k hk).2.1; omega,
        ((sh k hk).2.2.1 0 (by omega)).trans ((sh i a).2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 0 (by omega)).trans ((sh i a).2.2.2.1 0 (by omega)).symm,
        ((sh k hk).2.2.2.1 1 pos).trans ((sh i a).2.2.2.1 1 pos).symm⟩
    · intro k hk m hm lt; have := sp k hk m hm lt; omega
  · have := thin i a _ j (by omega); omega


end BPE.Four
