# Three Merges — How a Tie Can Cost Five Tokens

## One sentence

We proved that after three rounds, greedy byte-pair encoding always saves at least 7/12 of the best possible token savings, and found a 27-character string that attains this limit.

## Description

Can two tokenizers make the best available choice at every step and still end up five tokens apart? We found a 27-character string where one greedy run saves 7 tokens and another saves 12. Both follow the same rules. They only break ties differently.

We proved that 7/12 is the exact worst-case guarantee for three rounds of byte-pair encoding when pairs are scored by actual replacements. Baliga, Xie and Byju had placed the answer between 13/27 and 7/12. Our proof closes that gap, even against a competing strategy that plans ahead and can skip individual replacements.

The key is to track the original gaps between letters. Most gaps can change on only one side after a merge. Counting the remaining exceptions together gives a bound that applies to strings of any length.

AI helped develop the proof and formalize it in Lean. A separate kernel replay checked 63 theorem declarations across eight modules. In the demo, switch between “Save 7” and “Save 12” or try your own text.

The result concerns training-text compression over three merges. Some tokenizer trainers count overlapping occurrences, which is a different scoring rule.

## Entry details

- Author — Tiago de Gaspari
- Category — Other
- Topics — Natural language processing, tokenization, approximation algorithms, Lean
- Cover — [Widescreen PNG](media/banner.png)
- Presentation materials — [Interactive demo](index.html), [slides](talk.pdf), [editable deck](talk.pptx), [speaker notes](TALK.md)
- Evidence — [Paper](paper.pdf), [Lean source](lean-proof.zip), [kernel replay](verification/replay.txt), [assessment](REVIEW.md)
- Extra images — [Square art](media/cover.png), [seven saved](media/demo.png), [twelve saved](media/optimal.png), [comparison](media/compare.png), [proof](media/proof.png), [Lean](media/lean.png)

## Public links

- [Repository](https://github.com/ae-hackathons/three-merges)
- [Presentation and live demo](https://ae-hackathons.github.io/three-merges/)
- [Slides](https://ae-hackathons.github.io/three-merges/talk.pdf) and [editable deck](https://ae-hackathons.github.io/three-merges/talk.pptx)
- [Research paper](https://ae-hackathons.github.io/three-merges/paper.pdf)
- [Lean source](https://ae-hackathons.github.io/three-merges/lean-proof.zip) and [verification](https://ae-hackathons.github.io/three-merges/verification/replay.txt)
- [Cover](https://ae-hackathons.github.io/three-merges/media/banner.png)
