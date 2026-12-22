import FourMerges.Upgrade
namespace BPE.Four
open Finset

def Cost (a b m h r : ℕ) := 4*r+((a-r)+(2*(b-r)+((m-r)+(h-r))))

theorem tally {a b c d U m h : ℕ} (ab : b ≤ a) (bc : c ≤ b)
    (big : U ≤ 4*a) (ha : h ≤ a) (hb : h ≤ 2*b) (hc : h ≤ 4*c)
    (mh : m ≤ h)
    (est : ∀ r, D c d ≤ r → U ≤ Cost a b m h r)
    (extra : m ≤ b+2*d ∨ (m ≤ 2*c+2*d ∧ U ≤ Cost a b m h (max b (2*d)))) :
    9*U ≤ 16*(a+b+c+d) := by
  let t := D c d
  have t1 : t ≤ 2*c := min_le_left _ _
  have t2 : t ≤ c+2*d := min_le_right _ _
  by_cases ta : a ≤ t
  · omega
  by_cases tb : b ≤ t
  · have e := est t le_rfl
    unfold Cost at e
    by_cases mt : m ≤ t
    · by_cases ht : h ≤ t <;> omega
    rcases extra with l|⟨l,e'⟩
    · omega
    · unfold Cost at e'
      by_cases bd : b ≤ 2*d
      · omega
      · omega
  by_cases mb : b ≤ m
  · have e := est b (by change t ≤ b; omega)
    unfold Cost at e
    rcases extra with l|⟨l,_⟩ <;> omega
  have e := est (max m t) (le_max_right ..)
  unfold Cost at e
  by_cases md : m ≤ t <;> by_cases hd : h ≤ max m t <;> omega
end BPE.Four
