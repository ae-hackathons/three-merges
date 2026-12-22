# Three Merges

**A tie can cost five tokens.** On one 27-character input, two legal greedy BPE runs save 7 and 12 tokens. We prove the exact worst-case fraction for three rules is **7/12** when the score counts disjoint replacements.

[Interactive demo](https://ae-hackathons.github.io/three-merges/) · [Paper](https://ae-hackathons.github.io/three-merges/paper.pdf) · [Presentation](https://ae-hackathons.github.io/three-merges/talk.pdf) · [Lean theorem](ThreeMerges/Model.lean) · [Assessment](REVIEW.md)

[![Three Merges, how a tie can cost five tokens in byte-pair encoding](media/banner.png)](https://ae-hackathons.github.io/three-merges/)

## Try the example

Open index.html locally in your browser. Select **Save 7**, then **Save 12**. Both paths merge a highest-scoring pair each round. Each digit is an ordinary, distinct symbol. Try changing a pair in the menus. Custom text uses 2 to 60 ASCII letters or digits. The demo reports an upper bound for custom inputs.

    bxxabxxaxaba1bababxbx3xa4ba

| Chosen pairs | Savings | Tokens left |
|---|---:|---:|
| ab, xx, ba | 4 + 2 + 1 | 20 |
| ba, bx, xa | 4 + 4 + 4 | 15 |

Every rule removes copies of the same original two-letter boundary. Those copies are disjoint. The largest original pack has size four, so no three rules can save more than twelve.

## Why this is a proof

[Section 11 of Baliga, Xie and Byju](https://arxiv.org/pdf/2611.08671v3#page=21) asks for the exact ratio. Their [previous upper bound](https://arxiv.org/pdf/2611.08671v2#page=37) supplies the ideas behind the example. [AFTD](https://rainwangphy.github.io/aftd-platform/d/bpe_worst_case_ratio_three_upper_bound/) also verified the upper bound in Lean. Our contribution is the matching lower bound for arbitrary inputs. If the greedy gains are a, b, c, the best competing saving U satisfies

    U ≤ 3a
    U ≤ a + 2 min(2b, b + 2c)
    7U ≤ 12(a + b + c)

The proof follows gaps through merges. Outside a pair and its reverse, only one endpoint can change. This gives two possible types sharing one side. At most one is exceptional at the next step. The proof counts the exceptional cases together. See the [six-page paper](paper.pdf) and its [LaTeX source](paper/three-merges.tex).

## Formalization

- [Core](ThreeMerges/Core.lean) proves the two-type bound. [First](ThreeMerges/First.lean) tracks the first greedy scan and alternating triples.
- [Charge](ThreeMerges/Charge.lean) controls the exceptional cuts. [Rounds](ThreeMerges/Rounds.lean) handles longer operands and partial plans.
- [Bound](ThreeMerges/Bound.lean) proves the combined inequalities. [Model](ThreeMerges/Model.lean) derives the local assumptions from spelled-out operands and greedy steps. The main theorem is BPE.greedy_three.
- [Witness](ThreeMerges/Witness.lean) checks both concrete greedy traces by kernel reduction in BPE.Example.sharp.
- [Build instructions](CHECKING.md), [Lean archive](lean-proof.zip), [verification](verification.txt), [kernel report](verification/replay.txt).

The result concerns the first three replacement-count merges. The [research assessment](REVIEW.md) explains the distinction between this model and overlapping counts. Publication priority and model correspondence merit independent review.

## Presentation and release materials

[Editable presentation](talk.pptx) · [Speaker notes](TALK.md) · [Title, description and images](SUBMISSION.md)

The project is a static site with relative links. Serve the root directory directly. No server is needed for local use.

Tiago de Gaspari · AI-assisted research draft · December 2026
