import FourMerges.Different
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

variable {p h l k m : ℕ}


theorem buckets {f : ℕ → ℕ} (cover : ∀ i∈A, f i∈B)
    (cost : ∀ (r : ℕ), r∈B → ∀ S : Cuts, S⊆A → (∀ i∈S, f i=r) → S.card≤d) :
    A.card≤B.card*d := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty =>
    have e : A=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => notMem_empty _ (cover i hi))
    simp [e]
  | @insert a B no ih =>
    have l := cost a (mem_insert_self ..) (A.filter (fun i => f i=a))
      (filter_subset ..) (fun _ hi => (mem_filter.mp hi).2)
    have p := ih (A:=A.filter (fun i => ¬ f i=a)) (fun i hi =>
      (mem_insert.mp (cover i (mem_filter.mp hi).1)).resolve_left (mem_filter.mp hi).2)
      (fun r hr S h => cost r (mem_insert_of_mem hr) S (h.trans (filter_subset ..)))
    have := card_filter_add_card_filter_not (s:=A) (fun i => f i=a)
    rw [card_insert_of_notMem no,Nat.add_mul,Nat.one_mul];omega

theorem cheaper {f : ℕ → ℕ} {j : ℕ}
    (cover : ∀ i∈A, f i∈B) (size : B.card≤k)
    (cost : ∀ (r : ℕ) (S : Cuts), S⊆A → (∀ i∈S, f i=r) → S.card≤c ∧ (r∉C → S.card≤d))
    (small : C.card≤j) (kj : j≤k) (dc : d≤c) :
    A.card ≤ j*c+(k-j)*d := by
  classical
  let U := B.filter (·∈C)
  let V := B.filter (fun i => i∉C)
  have add : U.card+V.card=B.card := card_filter_add_card_filter_not (·∈C)
  have low : U.card≤j := (card_le_card (show U⊆C from fun _ h => (mem_filter.mp h).2)).trans small
  have a := buckets (f:=f) (A:=A.filter (fun i => f i∈C)) (B:=U) (d:=c)
    (fun i h => mem_filter.mpr ⟨cover i (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    (fun r _ S h g => (cost r S (h.trans (filter_subset ..)) g).1)
  have b := buckets (f:=f) (A:=A.filter (fun i => f i∉C)) (B:=V) (d:=d)
    (fun i h => mem_filter.mpr ⟨cover i (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    (fun r hr S h g => (cost r S (h.trans (filter_subset ..)) g).2 (mem_filter.mp hr).2)
  have aux : V.card*d ≤ ((j-U.card)+(k-j))*d := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at aux
  have diff := Nat.mul_le_mul_left (j-U.card) dc
  have eq : U.card*c+(j-U.card)*c=j*c := by rw [←Nat.add_mul];congr 1;omega
  have := card_filter_add_card_filter_not (s:=A) (fun i => f i∈C)
  omega

theorem columnBound (st : Step w t J u v o) (cw : Cap w c) (ct : Cap t d)
    (col : ∀ i∈A, w.live i ∧ w.R i=x ∧ w.L i∈B) (size : B.card≤k) (k2 : 2≤k)
    (sp : ∀ i∈A, ∀ j∈A, i<j → w.L i=w.L j → Between w i j) :
    A.card≤c+(k-1)*min c (2*d) ∧ (u≠x → A.card≤2*c+(k-2)*min c d) := by
  have aux {S : Cuts} (sub : S⊆A) {r : ℕ} (a : ∀ i∈S, w.L i=r) :
      Color w S r x ∧ Spaced w S := by
    exact ⟨fun i hi => ⟨(col i (sub hi)).1,a i hi,(col i (sub hi)).2.1⟩,
      fun i hi j hj lt => sp i (sub hi) j (sub hj) lt ((a i hi).trans (a j hj).symm)⟩
  have cover : ∀ i∈A, w.L i∈B := fun _ hi => (col _ hi).2.2
  constructor
  · have b := cheaper (c:=c) (d:=min c (2*d)) cover size (C:={if u=x then v else u})
      (j:=1) (by
        intro r S sub a
        obtain ⟨co,ss⟩ := aux sub a
        have e := cw _ _ _ co ss
        refine ⟨e,fun h => le_min e (ordinary st ct co ss ?_)⟩
        simp only [mem_singleton] at h
        unfold Flip; split at h <;> omega) (by simp) (by omega) (by omega)
    simpa only [Nat.one_mul] using b
  intro ne
  apply cheaper cover size (C:={u,v}) _ _ (by omega) (by omega)
  · intro r S sub a
    obtain ⟨co,ss⟩ := aux sub a
    have e := cw _ _ _ co ss
    refine ⟨e,fun h => le_min e (stillBound st ct co ss ?_ ne.symm ?_)⟩ <;>
      simp only [mem_insert,mem_singleton] at h <;> omega
  · exact (card_insert_le ..).trans (by simp)
end BPE.Four
