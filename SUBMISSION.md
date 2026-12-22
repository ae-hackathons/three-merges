# Three Merges — How Ties Can Cost Seven Tokens in Four Rounds of BPE

## Description

We proved the exact worst-case guarantees for greedy byte-pair encoding (BPE) after three and four merges. When pairs are scored by actual replacements, greedy always saves at least 7/12 of the best possible token savings after three rounds and 9/16 after four. Both limits are attainable.

The four-round result raises the previous general guarantee from 15/32 to 9/16. It covers inputs of any length, arbitrary tie choices and unrestricted reuse of new tokens. The competing strategy can plan ahead and even skip individual replacements.

We tracked the original gaps each merge removes. When two gaps touch, the later competing rule must repeat the same three letters in every copy. This prevents double counting when greedy reuses a new token.

Lean verifies the universal bounds and the sharp four-round example in the same gap model. A separate kernel replay accepted 529 theorem declarations across 110 modules. AI assisted the research, proof and formalization.

Try the demo to see two legal greedy runs save 9 or 16 tokens on the same 37 characters. The result measures compression of training text.

## Project links

- [Interactive demo](https://ae-hackathons.github.io/three-merges/)
- [GitHub](https://github.com/ae-hackathons/three-merges)
- [Full paper](https://ae-hackathons.github.io/three-merges/paper.pdf)
- [Slides](https://ae-hackathons.github.io/three-merges/talk.pdf) and [editable presentation](https://ae-hackathons.github.io/three-merges/talk.pptx)
- [Exact theorem](https://github.com/ae-hackathons/three-merges/blob/main/FourMerges/Exact.lean) and [Lean archive](https://ae-hackathons.github.io/three-merges/lean-proof.zip)
- [Kernel replay](https://ae-hackathons.github.io/three-merges/verification/replay.txt) and [research assessment](REVIEW.md)
- [Cover](media/banner.png), [square art](media/cover.png), [comparison](media/compare.png), [nine saved](media/demo.png), [sixteen saved](media/optimal.png), [proof](media/proof.png), [Lean](media/lean.png)

Tiago de Gaspari · Other · Natural language processing, approximation algorithms, formal verification
