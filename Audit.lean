import FourMerges
#print BPE.Four.Trace
#print BPE.Tile
#check BPE.Four.greedy_four
#check BPE.Four.disjoint_four
#check BPE.Four.sharp_example
#print axioms BPE.Four.greedy_four
#print axioms BPE.Four.disjoint_four
#print axioms BPE.Four.sharp_example
#print axioms BPE.Four.sample_separated
#check BPE.Four.mixed_example
#print axioms BPE.Four.mixed_example
#check BPE.Four.shared_left_four
#print axioms BPE.Four.shared_left_four
#check BPE.Four.shared_right_four
#print axioms BPE.Four.shared_right_four
#check BPE.Four.double_left_four
#print axioms BPE.Four.double_left_four
#check BPE.Four.double_right_four
#print axioms BPE.Four.double_right_four
#check BPE.Four.reverse_pair_four
#print axioms BPE.Four.reverse_pair_four
#check BPE.Four.chain_left_four
#print axioms BPE.Four.chain_left_four
#check BPE.Four.chain_right_four
#print axioms BPE.Four.chain_right_four
#check BPE.Four.counterexample_shape
#print axioms BPE.Four.counterexample_shape
#check BPE.Four.distinct_first_four
#print axioms BPE.Four.distinct_first_four
#check BPE.Four.self_then_left
#print axioms BPE.Four.self_then_left
#check BPE.Four.self_then_right
#print axioms BPE.Four.self_then_right
#check BPE.Four.original_four
#print axioms BPE.Four.original_four
#check BPE.Four.doubled_four
#print axioms BPE.Four.doubled_four
#check BPE.Four.one_new_required
#print axioms BPE.Four.one_new_required
#check BPE.Four.mixed_obstruction
#print axioms BPE.Four.mixed_obstruction
#check BPE.Four.pair_obstruction
#print axioms BPE.Four.pair_obstruction
#check BPE.Four.mixed_prefix
#print axioms BPE.Four.mixed_prefix
#check BPE.Four.fourth_share
#print axioms BPE.Four.fourth_share
#check BPE.Four.residual_bound
#print axioms BPE.Four.residual_bound
#check BPE.Four.unrestricted_four
#print axioms BPE.Four.unrestricted_four

-- Additional arithmetic checks, using the two bounds of the mixed case.
example (P d U : Nat) (first : U ≤ 2*P) (last : U ≤ P+34*d)
    (bad : 16*(P+d) < 9*U) :
    8*d < P ∧ 7*P < 290*d ∧ 0 < d ∧ 10 ≤ P+d ∧ 18 ≤ U := by
  omega

example (a b c d U : Nat) (a4 : a = 4) (b2 : b = 2) (c1 : c = 1) (d1 : d = 1)
    (first : U ≤ 2*(a+b+c)) : 9*U ≤ 16*(a+b+c+d) := by
  omega

#print BPE.Four.RepeatedAdjacent
#check BPE.Four.zigzag
#print axioms BPE.Four.zigzag
#check BPE.Four.zigzagMirror
#print axioms BPE.Four.zigzagMirror
#check BPE.Four.triple_self
#print axioms BPE.Four.triple_self
#check BPE.Four.threeDistinct
#print axioms BPE.Four.threeDistinct
#check BPE.Four.distinctMirror
#print axioms BPE.Four.distinctMirror
#check BPE.Four.repeat_required
#print axioms BPE.Four.repeat_required
#check BPE.Four.outside_repeats
#print axioms BPE.Four.outside_repeats

#print BPE.Four.Lead
#check BPE.Four.selfExtension
#print axioms BPE.Four.selfExtension
#check BPE.Four.frontResult
#print axioms BPE.Four.frontResult
#check BPE.Four.repeatedFirst
#print axioms BPE.Four.repeatedFirst
#check BPE.Four.last_pattern
#print axioms BPE.Four.last_pattern
#check BPE.Four.normalized_failure
#print axioms BPE.Four.normalized_failure

#print BPE.Four.Guarantee
#check BPE.Four.threeNormals
#print axioms BPE.Four.threeNormals
#check BPE.Four.hasBoth
#print axioms BPE.Four.hasBoth
#check BPE.Four.finalPattern
#print axioms BPE.Four.finalPattern
#check BPE.Four.optimal_four
#print axioms BPE.Four.optimal_four
#check BPE.Four.Certificate.greedy
#print axioms BPE.Four.Certificate.greedy
#check BPE.Four.Certificate.competitor
#print axioms BPE.Four.Certificate.competitor
#check BPE.Four.Certificate.scores
#print axioms BPE.Four.Certificate.scores
#check BPE.Four.nine_sixteenths
#print axioms BPE.Four.nine_sixteenths
#check BPE.Four.sharp_limit
#print axioms BPE.Four.sharp_limit
#check BPE.Four.exact_four
#print axioms BPE.Four.exact_four

-- Acceptance at the endpoint, rejection just above it, and optimality
-- of the 16-saving competitor on the 37-symbol input.
example : BPE.Four.Guarantee 9 16 := (BPE.Four.exact_four 9 16).mpr (by decide)
example : ¬BPE.Four.Guarantee 563 1000 := by
  rw [BPE.Four.exact_four]
  decide

open BPE BPE.Four BPE.Four.Certificate in
example {A B C F : Cuts}
    (a : Tile 36 letters ∅ A) (b : Tile 36 letters A B)
    (c : Tile 36 letters (A ∪ B) C) (f : Tile 36 letters (A ∪ B ∪ C) F) :
    A.card+B.card+C.card+F.card ≤ 16 := by
  have h := optimal_four greedy a b c f
  rw [scores.1] at h
  omega
#print BPE.Tile
#print BPE.Choice
#print BPE.Rewrite
#check BPE.seven_twelfths
#check BPE.greedy_three
#check BPE.Example.sharp
#print axioms BPE.seven_twelfths
#print axioms BPE.greedy_three
#print axioms BPE.Example.sharp
