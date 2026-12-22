import ThreeMerges
import FourMerges.Strong
namespace BPE.Four
open Finset
open Example
def sample4 := "abca0acba1abbaab2accaac3baabba4caacca".toList
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
theorem sharp_example :
    sample4.length = 37 ∧
    run sample4 [('a','a','X'),('b','b','Y'),('c','c','Z'),('a','b','Q')] =
      [(4,4,true),(2,2,true),(2,2,true),(1,1,true)] ∧
    run sample4 [('a','b','X'),('a','c','Y'),('b','a','Z'),('c','a','Q')] =
      [(4,4,true),(4,4,true),(4,4,true),(4,4,true)] := by
  decide +kernel
theorem sample_separated :
    Away 'a'.toNat 'a'.toNat 'X'.toNat 'b'.toNat ∧
    Away 'a'.toNat 'a'.toNat 'X'.toNat 'b'.toNat ∧
    'a'.toNat ≠ 'Y'.toNat ∧ 'b'.toNat ≠ 'Y'.toNat := by
  unfold Away
  decide +kernel


/-- A second example. Both orders of the two middle choices attain 9/16.
The first order reuses the original letter a in rounds one and two. -/
def mixed := "bdba0caea1bacabdcabdea3bdeaba4eabaca".toList

theorem mixed_example :
    mixed.length = 36 ∧
    run mixed [('a','b','X'),('a','c','Y'),('d','e','Z'),('b','d','Q')] =
      [(4,4,true),(2,2,true),(2,2,true),(1,1,true)] ∧
    run mixed [('a','b','X'),('d','e','Y'),('a','c','Z'),('b','d','Q')] =
      [(4,4,true),(2,2,true),(2,2,true),(1,1,true)] ∧
    run mixed [('b','a','X'),('b','d','Y'),('c','a','Z'),('e','a','Q')] =
      [(4,4,true),(4,4,true),(4,4,true),(4,4,true)] := by
  decide +kernel

end BPE.Four
