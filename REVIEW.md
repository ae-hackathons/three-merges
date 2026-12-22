# Research assessment

## The four-round result

Section 11 of [Baliga, Xie and Byju](https://arxiv.org/pdf/2611.08671v3#page=21) asks for the exact finite-budget ratios. Theorem 13 gives 15/32 at four. Our proof establishes 9/16, an improvement of 9.375 percentage points in the lower guarantee. A full-merge witness rules out a larger value. The unrestricted claim refers to pair choices and reuse within four rounds under replacement-count scoring.

We checked targeted searches for four merges, 15/32, 35/68, 9/16, finite budgets and the [AFTD BPE results](https://rainwangphy.github.io/aftd-platform/d/bpe_full_merge/). We did not find an earlier matching proof in the sources checked. This does not establish priority. The project addresses an exact finite case of a question about a widely used algorithm. It does not improve the known asymptotic constant or establish an effect on model quality.

The four-round lower bound and certificate use the same gap model in Lean. The three-round example is computed on lists. Section 16 of the paper describes the correspondence with ordinary runs. External review of that reduction remains valuable.

## The original three-round question

BPE is a widely used tokenization algorithm in NLP. [Sennrich, Haddow and Birch](https://aclanthology.org/P16-1162/) brought BPE to subword machine translation. [Kozma and Voderholzer](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.80) study the approximation problem for compression utility. This project uses the number of tokens saved on the input. Ratios for the length remaining after compression have a different meaning.

[Baliga, Xie and Byju, v3, Section 11, p. 21](https://arxiv.org/pdf/2611.08671v3#page=21) give 13/27 ≤ ρ₃ ≤ 7/12 and explicitly list the exact finite-budget question as open. Here ρ₃ takes the worst legal greedy run over all strings with positive optimal saving. The denominator is the best saving using three partial merges. A partial merge can skip occurrences. In contrast, each greedy rule takes every disjoint occurrence in left-to-right order. Equal scores can be resolved arbitrarily.

## What belongs to the earlier authors?

Their [v2, Proposition 23 and Appendix G](https://arxiv.org/pdf/2611.08671v2#page=37) already proves an upper bound approaching 7/12 regardless of ties. We removed the two extra tie breakers and retained three separators between their six blocks, keeping the original order to get an exact finite example under legal ties. The example makes a good demonstration. The new mathematical contribution is the matching universal lower bound.

The earlier authors also solved the limiting worst case over growing budgets in the replacement-count model. [Section 9 of v3](https://arxiv.org/pdf/2611.08671v3#page=18) discusses the separate overlap-count scoring used by some popular trainers. An occurrence score of two for xx in xxx would change the model.

## Which part appears new?

The main new estimate is U ≤ a + 2 min(2b, b + 2c), where a, b and c are the greedy savings and U is the competing saving. The simpler cap U ≤ 3a follows from [Lemma 3 in the prior paper](https://arxiv.org/pdf/2611.08671v3#page=7). Together the inequalities give 7U ≤ 12(a + b + c). This is a lower guarantee on every legal greedy run.

[AFTD verified the upper bound in Lean on 16 December 2026](https://rainwangphy.github.io/aftd-platform/d/bpe_worst_case_ratio_three_upper_bound/). It establishes that the infimum is at most 7/12. We also checked AFTD’s [two-step inequality](https://rainwangphy.github.io/aftd-platform/d/bpe_three_two_step_bound_of_numeric_bounds/) and [corresponding example](https://rainwangphy.github.io/aftd-platform/d/op1287_bpe_two_greedy_three_comparator_sharp_witness/). Those results compare two greedy steps with three competing steps. Neither proves the three-step lower guarantee. The [AFTD theorem directory](https://github.com/rainwangphy/aftd-platform/tree/main/lean/AFTD/Kb/Tcs) was checked at tree 0e88c77810723e3b3a90bff06e68910acb10dfb9. We found no matching theorem in the BPE entries.

## How important is this?

This closes a precisely stated finite case in the theory of a popular algorithm. The previous lower guarantee was about 48.15% and the new one is 58.33%, a gain of about 10.19 percentage points. The proof applies to arbitrarily long strings and arbitrary alphabets. The short example shows the guarantee cannot improve even against full merges. This is a substantive algorithms result with narrow scope. It gives no new large-budget guarantee, training speedup, or evidence of improved language-model quality. It does not settle the exact general overlap-count problem.

## Literature and verification limits

On 22 December 2026 we checked the version history and Section 11 of [arXiv:2611.08671](https://arxiv.org/abs/2611.08671), the earlier three-merge construction, the ESA article and targeted searches combining “BPE”, “three merges”, “7/12”, “13/27”, “exact”, and “lower bound”. We also searched arXiv full text and targeted Zenodo, OpenReview, GitHub and the AFTD theorem index. We found no earlier matching lower bound. Search cannot establish priority. This draft has not had independent peer review.

Lean checks the theorem for rows of live original boundaries. The paper explains why ordinary tokenizer runs meet these definitions. The executable example checks the two lists of merge choices separately. Neither the browser nor a production tokenizer implementation is part of the formal verification. Independent reviewers should examine the model correspondence, especially repeated letters and boundaries beside compound tokens.
