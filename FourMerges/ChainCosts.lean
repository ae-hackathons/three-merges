import FourMerges.Chain
namespace BPE.Four
open Finset
variable {A B C F G H J K P : Cuts} {n x y z q Z b c d u v o i j r : ℕ}
  {s : ℕ → ℕ} {w t : Row}

def joint (a b c d l R : ℕ) :=
  max (max (l-R) (min a (b+c)-R)) (if b≤R then b+c+D c d-2*R else 0)

set_option maxHeartbeats 800000 in
theorem linkSmall {U a S h l k : ℕ}
    (ab : b ≤ a) (bc : c ≤ b) (ta : D c d ≤ a)
    (big : U ≤ 4*a)
    (hb : h = peak a b c d)
    (lh : l ≤ h) (kh : k ≤ h)
    (sb : b ≤ S) (st : S ≤ max b (D c d))
    (co : (min l k ≤ b+2*d ∧ S ≤ max b (D c d)) ∨
      (min l k ≤ 2*c+2*d ∧ S ≤ max b (c+d)))
    (est : let R := min S h
           U ≤ 4*R+((a-R)+((b-R)+((k-R)+joint a b c d l R)))) :
    9*U ≤ 16*(a+b+c+d) := by
  have fc : h ≤ 2*D c d := by rw [hb]; exact (min_le_right ..).trans (min_le_right ..)
  have hm : h ≤ 2*b := by rw [hb]; exact (min_le_right ..).trans (min_le_left ..)
  have ha : h ≤ a := by rw [hb]; exact min_le_left ..
  have ht : D c d ≤ h := by rw [hb]; unfold peak D at *; omega
  have strong (e : U≤a+h+b+c+D c d) : 9*U ≤ 16*(a+b+c+d) := by
    unfold D at e; omega
  have medium (e : U≤a+h+min a (b+c)+b) : 9*U ≤ 16*(a+b+c+d) := by
    unfold D at fc; omega
  have tl : D c d ≤ b+c := by unfold D; omega
  clear hb
  dsimp only [joint] at est
  by_cases r : h≤S
  · rw [min_eq_right r] at est
    by_cases z : b≤h
    · rw [ite_eq_left z] at est
      by_cases e : U ≤ a+h+min a (b+c)+b
      · exact medium e
      apply strong; omega
    rw [ite_eq_right z] at est
    apply medium; omega
  rw [min_eq_left (le_of_not_ge r)] at est
  rw [ite_eq_left sb] at est
  by_cases p : U ≤ a+h+b+c+D c d
  · exact strong p
  by_cases q : U ≤ a+h+min a (b+c)+b
  · exact medium q
  have e : U ≤ a+l+k+S := by
    by_cases z : S≤b
    · omega
    · omega
  clear est p q strong medium
  unfold D at fc co st
  rcases co with ⟨he,se⟩|⟨he,se⟩
  · by_cases w : S≤b <;> by_cases j : l≤k <;> omega
  · by_cases w : S≤b <;> by_cases j : l≤k <;> omega
end BPE.Four
