# Three Merges

## 1. Three Merges

The project began with three merges. We now know the exact answer for four too. Both results ask how much a greedy tokenizer can lose by breaking ties.

- https://ae-hackathons.github.io/three-merges/paper.pdf
- Original letter block artwork generated with OpenAI ImageGen.

## 2. What does a tokenizer do?

Read banana aloud. One rule can join the same pair in many places. Each replacement saves exactly one token.

- Sennrich, Haddow and Birch, ACL 2016. https://aclanthology.org/P16-1162/
- Kozma and Voderholzer. https://doi.org/10.4230/LIPIcs.ESA.2026.80

## 3. What makes a choice greedy?

This scoring rule counts actual replacements. Some trainers count overlapping occurrences and score xx twice in xxx.

- Baliga, Xie and Byju, Theorem 13 and Section 11. https://arxiv.org/pdf/2611.08671v3#page=21
- Definitions and model correspondence in Section 16. https://ae-hackathons.github.io/three-merges/paper.pdf

## 4. How much of the best saving can we guarantee?

The original project proved 7/12 for three rounds, matching a known upper bound. The fourth round requires new counting arguments because it creates more ways to reuse early choices.

- Baliga, Xie and Byju, Theorem 13 and Section 11. https://arxiv.org/pdf/2611.08671v3#page=21
- Three-round upper bound, Proposition 23. https://arxiv.org/pdf/2611.08671v2#page=37
- https://ae-hackathons.github.io/three-merges/paper.pdf

## 5. Five pairs tie on the first move

Click Save 9 and Save 16. Both paths pick a best pair every time. After aa the best available score falls to two. Each digit is an ordinary character.

- https://ae-hackathons.github.io/three-merges/
- Paper, Section 1. FourMerges/Four.lean and Certificate.lean.

## 6. Why no plan can save more than 16

For instance, joining ab to ca always erases a b-to-c gap. Copies of a single rule have disjoint spans, so these gaps already formed disjoint pairs in the original text.

- Paper, Sections 1 and 2. https://ae-hackathons.github.io/three-merges/paper.pdf
- ThreeMerges/Rounds.lean and FourMerges/Certificate.lean.

## 7. How can we rule out a worse input?

Each surviving group of disjoint pairs fits under the next greedy maximum. The chosen pair and its reverse need separate treatment.

- Paper, Section 2 and Appendix A. ThreeMerges/Core.lean.

## 8. Why a fourth round is harder

These are symbols for a local part of a longer input. Xb denotes the new token made in the second round. The hard case is a new token next to one original letter.

- Paper, Sections 10 and 13. FourMerges/LastPattern.lean.

## 9. The order of two cuts matters

If the first move saves A and the second saves B, the later competing rule has at most A minus B such copies. The other cases count the remaining gaps separately.

- Paper, Section 14. FourMerges/LastBack.lean and LastBoth.lean.

## 10. Why 9/16 is exact

For positive U, divide by 16 times U. Any competing strategy is covered, including one allowed to skip replacements.

- Paper, Sections 13–15. FourMerges/Optimal.lean and Exact.lean.

## 11. What Lean checked

Read the double arrow as “if and only if”. The exact theorem includes the 37-character certificate. The three-round theorem is BPE.greedy_three. The project also checks the example runs on lists.

- FourMerges/Exact.lean, ThreeMerges/Model.lean and Audit.lean.

## 12. Why an experiment would miss the answer

These tests cover binary strings of lengths 2 to 11 and ternary strings of lengths 2 to 8. The kernel count includes auxiliary results. AI assisted the research, formalization and writing.

- experiments/smoke.py, verification/smoke.log and verification/replay.txt.

## 13. What this tells us about tokenization

The fraction compares savings on training text. It does not predict a seven-token gap on typical inputs. The demo lets you change a tied choice and see the effects in later rounds.

- https://ae-hackathons.github.io/three-merges/
- Baliga, Xie and Byju, Theorem 13 and Section 11. https://arxiv.org/pdf/2611.08671v3#page=21
