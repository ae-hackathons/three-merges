# Three Merges

**How ties can cost seven tokens in four rounds of byte-pair encoding**

On the same 37 characters, two legal greedy runs save 9 and 16 tokens. Both choose a pair that maximizes the immediate saving at every step. We prove that **9/16 is the exact worst-case guarantee for four rounds**, extending our three-round result of **7/12**.

[Try both runs](https://ae-hackathons.github.io/three-merges/) · [23-page paper](paper.pdf) · [Slides](talk.pdf) · [Exact theorem](FourMerges/Exact.lean) · [Proof guide](PROOF.md) · [Assessment](REVIEW.md)

[![Three Merges, how ties can cost seven tokens in four rounds of byte-pair encoding](media/banner.png)](https://ae-hackathons.github.io/three-merges/)

## Try the two budgets

Open the [demo](https://ae-hackathons.github.io/three-merges/) or index.html. Switch between **Save 9** and **Save 16**. Change Rounds to 3 for the original example. Choose another tied pair in any round or enter 2–60 ASCII letters or digits. For custom inputs the demo gives an upper bound on the optimum.

| Rounds | Original input | First path | Second path |
|---|---|---|---|
| 4 | abca0acba1abbaab2accaac3baabba4caacca | aa, bb, cc, ab save 4+2+2+1 | ab, ac, ba, ca save 4+4+4+4 |
| 3 | bxxabxxaxaba1bababxbx3xa4ba | ab, xx, ba save 4+2+1 | ba, bx, xa save 4+4+4 |

Each digit is one symbol. The best initial score is four for both examples. Every use of a rule removes one original gap. Its copies have identical letters on either side of that gap and are disjoint. Therefore a single rule saves at most four here, even when joining longer tokens. The second path in each row attains the optimum.

## What the proof establishes

The score counts actual disjoint replacements in the training string. A rule merges a pair into a fresh token. Greedy scans left to right and can break ties arbitrarily. A competitor can plan ahead and skip occurrences. For any finite alphabet, any input length and arbitrary reuse of merged tokens, with positive optimal saving, the minimum greedy share is 7/12 for three rounds and 9/16 for four. The same values hold against full merges.

[Baliga, Xie and Byju, Section 11](https://arxiv.org/pdf/2611.08671v3#page=21) ask for exact finite-budget values. Their general lower bounds give 13/27 and 15/32. The [earlier three-step construction](https://arxiv.org/pdf/2611.08671v2#page=37) gives the three-round upper bound. We supply the matching lower bound for three and both directions for four.

The main difficulty is counting gaps on both sides of a newly formed token. If the competitor removes two adjacent gaps, the later rule has to repeat the same triple of letters in every copy. The proof uses this constraint to prevent counting one greedy replacement twice. See the [paper](paper.pdf), [LaTeX source](paper/three-merges.tex) and [case-by-case guide](PROOF.md).

## Lean and reproducibility

- [Three-step bound](ThreeMerges/Model.lean) and [example](ThreeMerges/Witness.lean).
- [Four-step trace](FourMerges/Model.lean), [reduction](FourMerges/LastPattern.lean), [universal bound](FourMerges/Optimal.lean), [attaining certificate](FourMerges/Certificate.lean) and [exact theorem](FourMerges/Exact.lean).
- [Build instructions](CHECKING.md) · [Lean archive](lean-proof.zip) · [Build log](verification.txt) · [Kernel replay](verification/replay.txt) · [Exploratory tests](experiments/README.md).

The separate local replay accepted 529 theorem declarations across 110 modules. Lean verifies the bounds in original-gap coordinates. Section 16 explains the mathematical reduction from ordinary string runs. An external tokenizer implementation has not been formally verified. The results concern replacement counts and training-text compression. Overlapping pair counts, larger budgets and downstream model quality require separate analysis.

[Editable presentation](talk.pptx) · [Speaker notes](TALK.md) · [Entry and media](SUBMISSION.md)

Tiago de Gaspari · AI-assisted research draft · December 2026
