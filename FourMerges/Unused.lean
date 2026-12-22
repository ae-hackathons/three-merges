import FourMerges.Original
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

theorem inventory (g : Run n s G x y z b c)
    (m : Rewrite (after n s G z) w H z z Z) (diff : z≠Z)
    (side : (∀ i ∈ A, w.live i ∧ w.L i=z) ∨ (∀ i ∈ A, w.live i ∧ w.R i=z)) :
    A.card + 2*H.card ≤ G.card := by
  have left (i) (h : (after n s G z).live i) (k : (after n s G z).L i=z) :
      0<i ∧ i-1 ∈ G := by
    by_contra e
    exact g.fresh i (Nat.le_of_lt h.1) ((ite_eq_right e).symm.trans k)
  have right (i) (h : (after n s G z).live i) (k : (after n s G z).R i=z) : i+1 ∈ G := by
    by_contra e
    exact g.fresh (i+1) h.1 ((ite_eq_right e).symm.trans k)
  have l (i) (hi : i∈H) := left _ (m.choice.pair _ hi).1 (m.choice.pair _ hi).2.1
  have r (i) (hi : i∈H) := right _ (m.choice.pair _ hi).1 (m.choice.pair _ hi).2.2
  have near (i j) (hi : (after n s G z).live i) (hj : (after n s G z).live j)
      (e : i+2=j) (p : i+1∈G) : Neighbors (after n s G z) i j := by
    refine ⟨hi,hj,by omega,?_⟩
    rintro ⟨k,a,f,d⟩
    exact d.2 (by rwa [show k=i+1 by omega])
  let U := H.image (fun i => i-1)
  let V := H.image (fun i => i+1)
  have us : U ⊆ G := by
    intro k hk; obtain ⟨i,h,rfl⟩ := mem_image.mp hk; exact (l i h).2
  have vs : V ⊆ G := by
    intro k hk; obtain ⟨i,h,rfl⟩ := mem_image.mp hk; exact r i h
  have dc : Disjoint U V := by
    apply disjoint_left.mpr
    intro k hk hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨j,hj,e⟩ := mem_image.mp hm
    have := (l i hi).1
    exact (near j i (m.choice.pair _ hj).1 (m.choice.pair _ hi).1 (by omega) (r _ hj)).2.2.2
      (m.choice.space j hj i hi (by omega))
  have uc : U.card=H.card := by
    apply card_image_iff.mpr
    intro i hi j hj e
    change i-1=j-1 at e
    have := (l i hi).1
    have := (l j hj).1
    omega
  have vc : V.card=H.card := card_image_of_injective _ (fun _ _ e => Nat.succ.inj e)
  have aux (f : ℕ → ℕ) (inj : ∀ i∈A, ∀ j∈A, f i=f j → i=j)
      (a : ∀ i∈A, f i∈G)
      (free : ∀ i∈A, ∀ j∈H, f i≠j-1 ∧ f i≠j+1) :
      A.card + 2*H.card ≤ G.card := by
    have d : Disjoint (A.image f) (U ∪ V) := by
      apply disjoint_left.mpr
      intro k hk hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      rcases mem_union.mp hm with h|h <;> obtain ⟨j,hj,e⟩ := mem_image.mp h
      · exact (free i hi j hj).1 e.symm
      · exact (free i hi j hj).2 e.symm
    have sub : (A.image f ∪ (U ∪ V)) ⊆ G :=
      union_subset (image_subset_iff.mpr a) (union_subset us vs)
    have e := card_le_card sub
    rw [card_union_of_disjoint d,card_union_of_disjoint dc,uc,vc,
      card_image_iff.mpr (fun i hi j hj => inj i hi j hj)] at e
    omega
  rcases side with h|h
  · have all (i) (hi : i∈A) := (m.live i).mp (h i hi).1
    have k (i) (hi : i∈A) := ((m.before i (h i hi).1).resolve_left
      (fun a => diff ((h i hi).2.symm.trans a.2)))
    have pos (i) (hi : i∈A) := left i (all i hi).1 ((k i hi).2.symm.trans (h i hi).2)
    apply aux (fun i => i-1) (by
      intro i hi j hj e; have := (pos i hi).1; have := (pos j hj).1; omega) (fun i hi => (pos i hi).2)
    intro i hi j hj
    have := (pos i hi).1
    have := (l j hj).1
    exact ⟨fun e => (all i hi).2 (by rwa [show i=j by omega]),
      fun e => (k i hi).1 ⟨j,hj,near j i (m.choice.pair _ hj).1 (all i hi).1 (by omega) (r _ hj)⟩⟩
  · have all (i) (hi : i∈A) := (m.live i).mp (h i hi).1
    have k (i) (hi : i∈A) := ((m.after_ i (h i hi).1).resolve_left
      (fun a => diff ((h i hi).2.symm.trans a.2)))
    have pos (i) (hi : i∈A) := right i (all i hi).1 ((k i hi).2.symm.trans (h i hi).2)
    apply aux (fun i => i+1) (fun _ _ _ _ => Nat.succ.inj) pos
    intro i hi j hj
    exact ⟨fun e => (k i hi).1 ⟨j,hj,near i j (all i hi).1 (m.choice.pair _ hj).1 (by omega) (pos i hi)⟩,
      fun e => (all i hi).2 (by rwa [show i=j by omega])⟩
end BPE.Four
