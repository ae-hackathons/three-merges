import ThreeMerges.Model
namespace BPE.Example
abbrev Word := List Char
def scan (x y z : Char) : Word → Word
  | [] => []
  | [a] => [a]
  | a::b::rest => if a = x ∧ b = y then z :: scan x y z rest
                    else a :: scan x y z (b::rest)
def gain (s : Word) (x y : Char) : Nat :=
  s.length - (scan x y '*' s).length
def best (s : Word) : Nat :=
  (s.zip s.tail).foldl (fun m p => max m (gain s p.1 p.2)) 0

def sample := "bxxabxxaxaba1bababxbx3xa4ba".toList
def run (s : Word) : List (Char × Char × Char) → List (Nat × Nat × Bool)
  | [] => []
  | (x,y,z)::rest =>
    (gain s x y,best s,decide (z ∉ s)) :: run (scan x y z s) rest

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
/-- Each triple reports the actual saving, maximum legal saving and freshness. -/
theorem sharp :
    sample.length = 27 ∧
    run sample [('a','b','C'),('x','x','D'),('b','a','E')] =
      [(4,4,true),(2,2,true),(1,1,true)] ∧
    run sample [('b','a','C'),('b','x','D'),('x','a','E')] =
      [(4,4,true),(4,4,true),(4,4,true)] := by
  decide +kernel

end BPE.Example
