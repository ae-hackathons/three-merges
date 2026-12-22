import FourMerges.Certificate

namespace BPE.Four

/-- The ratio num / den is valid against every four-rule partial plan.
Use positive denominators. Zero utility needs no special convention here. -/
def Guarantee (num den : ℕ) : Prop :=
  ∀ {n : ℕ} {s : ℕ → ℕ} {G H J K A B C F : Cuts} {x y z p q Z u v o i j : ℕ} {w t : Row},
    Trace n s G H J K x y z p q Z u v o i j w t →
    Tile n s ∅ A → Tile n s A B → Tile n s (A ∪ B) C → Tile n s (A ∪ B ∪ C) F →
    num*(A.card+B.card+C.card+F.card) ≤ den*(G.card+H.card+J.card+K.card)

theorem nine_sixteenths : Guarantee 9 16 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr a b c f
  exact optimal_four tr a b c f

open Certificate in
theorem sharp_limit {num den : ℕ} (valid : Guarantee num den) : 16*num≤9*den := by
  obtain ⟨a,b,c,f⟩ := competitor
  have h := valid greedy a b c f
  rw [scores.1,scores.2,Nat.mul_comm num,Nat.mul_comm den] at h
  exact h

/-- Exact unrestricted four-merge guarantee in original-gap coordinates.
The same data type is used for the universal estimate and the sharp instance. -/
theorem exact_four (num den : ℕ) : Guarantee num den ↔ 16*num≤9*den := by
  refine ⟨sharp_limit,fun h => ?_⟩
  intro n s G H J K A B C F x y z p q Z u v o i j w t tr a b c f
  let U := A.card+B.card+C.card+F.card
  let S := G.card+H.card+J.card+K.card
  have lower : 9*U≤16*S := optimal_four tr a b c f
  have cap : 16*(num*U)≤16*(den*S) := calc
    16*(num*U) = (16*num)*U := (Nat.mul_assoc ..).symm
    _ ≤ (9*den)*U := Nat.mul_le_mul_right _ h
    _ = den*(9*U) := by rw [Nat.mul_comm 9 den,Nat.mul_assoc]
    _ ≤ den*(16*S) := Nat.mul_le_mul_left _ lower
    _ = 16*(den*S) := by rw [←Nat.mul_assoc,Nat.mul_comm den 16,Nat.mul_assoc]
  change num*U≤den*S
  omega

end BPE.Four

