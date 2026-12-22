# Three Merges

## 1. Three Merges

Ask which of two equally frequent pairs people would merge first, ab or ba. We will try both on the same text.

- Three Merges, paper Section 4. ThreeMerges/Witness.lean, Example.sharp.
- Original letter block artwork generated with OpenAI ImageGen.

## 2. What does a tokenizer do?

Read banana aloud. One rule can join the same pair in many places. Each replacement saves exactly one token.

- Sennrich, Haddow and Birch, ACL 2016. https://aclanthology.org/P16-1162/
- Kozma and Voderholzer, ESA 2026. https://doi.org/10.4230/LIPIcs.ESA.2026.80

## 3. What makes a choice greedy?

In xxx the two copies of xx share a letter. We can replace only one, so we give that pair a score of one. Some trainers give it two.

- Baliga, Xie and Byju, Section 11, p. 21. https://arxiv.org/pdf/2611.08671v3#page=21
- Baliga, Xie and Byju, Section 9. https://arxiv.org/pdf/2611.08671v3#page=18

## 4. How costly can an early choice be?

If the best possible plan saves 12 tokens, every legal greedy path saves at least seven. The percentage measures savings on training text.

- Baliga, Xie and Byju, Section 11, p. 21. https://arxiv.org/pdf/2611.08671v3#page=21
- Baliga, Xie and Byju, Proposition 23 and Appendix G. https://arxiv.org/pdf/2611.08671v2#page=37
- Three Merges, Theorem 1.

## 5. Four pairs tie at the start

Click Save 7 and Save 12. Both paths take a highest-scoring pair every time. The earlier construction inspired the string. We removed tie breakers and some separators.

- Three Merges, paper Section 4. ThreeMerges/Witness.lean, Example.sharp.
- Baliga, Xie and Byju, Proposition 23 and Appendix G. https://arxiv.org/pdf/2611.08671v2#page=37

## 6. Why 12 is the most anyone can save

Each copy of a rule has the same last letter on the left and the same first letter on the right. Its original gaps therefore mark disjoint pairs of one kind.

- Three Merges, paper Section 4. ThreeMerges/Witness.lean, Example.sharp.
- ThreeMerges/Rounds.lean, Round.third.

## 7. The proof follows the gaps

Point out that ab can disappear while ba can change on both sides. If two tracked occurrences became neighbors, the merge between them would have to be the reverse.

- Three Merges, Lemma 2. ThreeMerges/Core.lean, split_pair.

## 8. Two possible pairs give two limits

Use xa and xC as the two types. They have the same left token, so they cannot be distinct reverses. Each count refers to a disjoint set within its own type.

- Three Merges, Lemma 3. ThreeMerges/Core.lean, twin_bound.

## 9. What about the exceptions?

For each first-round replacement, count its gap or the next one if the first went unused. The remaining gaps form the two kinds from the previous slide. With three large repeated-letter rules, split the remaining positions into two groups modulo four.

- Three Merges, Section 3. ThreeMerges/Charge.lean and ThreeMerges/Bound.lean.

## 10. How the two limits give 7/12

The first line holds because each competing rule can save at most a. The last two come from using each expression for D. Both runs on our example show that this bound is sharp.

- Three Merges, Theorem 1. ThreeMerges/Bound.lean, cases_bound and seven_twelfths.

## 11. What Lean checked

This is the conclusion of the theorem. The full statement specifies legal choices, disjointness and the common spelling of the merged tokens. We explain the connection to tokenizers in the paper.

- ThreeMerges/Model.lean, greedy_three. ThreeMerges/Witness.lean, Example.sharp. verification.txt.

## 12. Why a proof matters here

The search is a check on the argument. The result for arbitrary lengths follows from the proof. AI assisted the search, formalization and writing.

- tests/smoke.py, verification/smoke.txt, verification/replay.txt. Three Merges, Section 6.

## 13. What the result tells us about BPE

End by asking what would change if xxx scored two. The theorem gives no prediction about model quality, inference cost or typical text.

- Baliga, Xie and Byju, Section 11, p. 21. https://arxiv.org/pdf/2611.08671v3#page=21
- Baliga, Xie and Byju, Section 9. https://arxiv.org/pdf/2611.08671v3#page=18
