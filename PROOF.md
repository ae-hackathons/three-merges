# Four greedy BPE merges have exact worst-case ratio 9/16

Research note, 22 December 2026

Let a, b, c and d be the numbers of replacements made by the four steps of greedy byte-pair encoding on a finite string. For any competing sequence of four partial merges saving U tokens, we prove

    9U ≤ 16(a+b+c+d).

The constant is sharp, even against a competitor restricted to full merges. The statement allows arbitrary alphabet and string sizes, any greedy tie choices, and unrestricted reuse of previously created tokens. Each rule introduces a fresh name. Scores count non-overlapping replacements. Section 1 gives two witnesses, Section 2 explains the formal model, Sections 3–9 cover the first cases, and Sections 13–15 finish the proof and verify sharpness. Sections 10–12 record intermediate bounds.

The main Lean result is [exact_four](FourMerges/Exact.lean). The lower bound and the attaining example use the same quantified predicates. This note is a guide to the proof. The source files give the full case splits and arithmetic.

## 1. A sharp example

Start with the 37 symbols below. The digits are single, distinct letters.

    abca0acba1abbaab2accaac3baabba4caacca

| Run | First | Second | Third | Fourth | Saving |
|---|---|---|---|---|---|
| Greedy | aa × 4 | bb × 2 | cc × 2 | ab × 1 | 9 |
| Competing | ab × 4 | ac × 4 | ba × 4 | ca × 4 | 16 |

A different fresh name is used each round. Both runs attain the current maximum at every step. No four-step strategy can save more than 16 by the initial cap below. The first run satisfies the disjointness condition, establishing sharpness there. The example also gives an unrestricted upper bound of 9/16.

A second input has 36 symbols.

    bdba0caea1bacabdcabdea3bdeaba4eabaca

The choices ab, ac, de, bd save 4, 2, 2, 1. The first two choices share a. Interchanging ac and de gives the same scores and makes the first two choices disjoint. The choices ba, bd, ca, ea save 4 each. Both examples are checked in FourMerges/Four.lean.

## 2. Track original boundaries

Every replacement erases one boundary between original letters. A pack consists of boundaries with the same ordered pair of current token names, no two sharing a token. Among identical consecutive tokens the maximum pack in a run of length m has size floor(m/2). Unequal pairs cannot overlap themselves. Thus the greedy score is the largest pack size.

All uses of a competing rule have identical operand spellings and the same junction offset. Their spans are disjoint. Consequently each rule's original junctions form a pack, even when the rule merges compound tokens. Each contributes at most a and U ≤ 4a. Pulling a pack back through a greedy step gives a pack in the preceding row, since a fresh token has fixed first and last operands. In particular b ≤ a and c ≤ b.

Lean's Tile records the two fixed spellings, their disjoint spans, the deleted interior boundaries and the surviving exterior boundaries at the moment of the rule. The first greedy choice has a left-priority scan requirement. Later choices may use any maximum pack. A rewrite removes the chosen boundaries and changes the neighboring token names. These local conditions hold for ordinary BPE steps. The proof even permits the competing rule to group equal spellings having different histories.

### Two types sharing one side

For a step xy → z call xy and yx exceptional. A pack of any other type survives with at most one side changed. Two of its boundaries cannot become adjacent, since the only intervening replacement would have to join them across a reverse pair. The pack therefore splits into two packs sharing a fixed left or right side. Empty parts are allowed.

Let T = min(2c,c+2d). After round two, two such packs of distinct types sharing a side have total size at most T. Each is capped by c. At most one can be exceptional for round three, so the other splits into at most two packs of size d. Repeating this reasoning one stage earlier yields

    M = min(2b,b+T).

Every competing rule whose original type is neither xy nor yx has size at most M. Lean uses ThreeMerges/Core.lean and FourMerges/General.lean.

### Combining exceptional rules

Here is the accounting step used repeatedly. Suppose the relevant surviving pairs with left side in {y,z} and right side in {x,z} obey a bound R on two types sharing a side. For the exceptional competing rules of size greater than R, their total excess over R per rule is at most max(0,a−R).

For x different from y, no two of these large rules can have adjacent junctions. If they did, the later rule would contain the earlier junction inside one of its operands. Fixed spellings give a copy of xyx or yxy in every occurrence of the later rule. Every xy is taken. The surviving reverse junctions in those copies have types zx or zz, or types yz or zz. Their initial spacing of at least three positions keeps them separated after the scan. This bounds the later rule by R, a contradiction.

Pay once per greedy replacement for its own junction if used, otherwise for the following junction if used. The unpaid junctions have types yx or yz and form packs, since their immediate predecessors survive. This gives at most a+R for two or more large exceptional rules.

For x=y each unpaid junction must have a paid predecessor by left priority. It has type zx or zz. With two large rules, two unpaid positions at distance two would force four consecutive junctions from those two rules. That would force alternating labels and two adjacent uses of the later rule after the earlier rule had merged. With at least three large rules, split unpaid positions by residues {0,1} and {2,3} modulo four. Each part avoids distances one and two and gives at most R. Thus two rules contribute at most a+R, and three or more at most a+2R. A single rule is capped by a. This proves the excess claim in all cases.

See Framework.lean for the payment argument and Stack.lean for the aggregation over subsets. In particular, writing Uᵢ for each rule's saving, we obtain

    U ≤ Σ min(M,Uᵢ) + max(0,a−M).

## 3. The unrestricted half guarantee

Put L=b+c. We have L ≤ M ≤ min(2b,L+2d). Suppose a nonexceptional rule exceeds L. Both of its types after round one must be affected by round two. Otherwise one pack is capped by b and the unchanged one by c.

For pq → Z a type ij is potentially affected exactly in the following sense used by the proof. Either i=q, j=p, or ij=pq. These are necessary conditions. For a rule of original type yv both yv and zv must pass this test. For ux both ux and uz must pass it. This gives two cases by elementary equalities of names.

1. If p differs from x and z, and q differs from y and z, the only possible nonexceptional types above L are yp and qx. Among the pairs with left side in {y,z} and right side in {x,z}, at most one can be affected by the second choice. The exceptional-rule payment argument therefore works at R=L.
2. Otherwise at most one nonexceptional original type can exceed L.

Large rules of the same nonexceptional type can be pooled into a single original pack. Unequal letters make this immediate. For a self-pair uu, adjacency across two rules would force a disjoint copy of uuu for every occurrence of the later rule. At least one fixed side of each triple remains an unchanged uu after the first merge, contradicting its size greater than b. Thus the total for that type is at most min(a,M). See `branchUnique` in General.lean and `hugeLimit` in Repeat.lean.

If a ≤ L, use U ≤ 4a. Otherwise let m=min(a,M). In case 1, give each rule a baseline L. The exceptional excess is at most a−L, and each of the two other possible types adds at most m−L. We get U ≤ a+L+2m. In either case, if some rule saves at most L, the estimate with Σ min(M,Uᵢ), together with the individual cap a, gives the same bound. Since 2m ≤ a+M ≤ a+L+2d this proves the desired inequality.

In case 2 with all four rules larger than L, the exceptional junctions together number at most 2a. For distinct x,y use one pack per orientation. For equal letters split by parity. There is only one further type, so U ≤ 3a. We also have U ≤ a+3M. If M ≥ a the latter follows from 4a. Combine these estimates with M ≤ 2b and M ≤ b+c+2d. Specifically, take weights 3, 1, 2 on U ≤ 3a, U ≤ a+6b and U ≤ a+3b+3c+6d respectively. This gives 6U ≤ 12a+12b+6c+12d. This finishes the proof. See `BPE.Four.half` in Half.lean.

## 4. Why separate first and second choices give 9/16

Now assume p,q are outside {x,y,z}. Put h=min(a,2b,4c). Consider rules larger than T.

- The first exceptional types have total excess at most max(0,a−R) at any allowance R ≥ T. Their relevant surviving types are untouched by round two.
- The second exceptional types pq and qp are untouched by round one. Each such rule has size at most b. Their aggregate is at most 2b by orientation or parity. Their excess over R is at most 2 max(0,b−R).
- The two remaining possibilities are yp and qx. Every other original type is either untouched by round one and ordinary at round two, or splits at round one and remains unchanged in round two. In either case its size is at most T.

The two remaining types each consist of unequal letters. Pool all their occurrences by original type. After two rounds yp has at most the four types in {y,z} × {p,Z}. Similarly qx has at most the four types in {q,Z} × {x,z}. Each pooled type therefore contributes at most h.

Write uv for the third greedy choice. If u is outside {p,Z}, at least one of the two rows of the first rectangle remains unchanged. A left name equal to v may change, or the selected pair itself may disappear. These two events cannot affect different rows, since that would require v in both disjoint groups. The unchanged row contributes at most 2d and the other at most b, its size before round two. If v is outside {q,Z}, the analogous argument applies to a column of the second rectangle. Thus one pooled bound improves to m=min(h,b+2d).

Otherwise u is in {p,Z} and v in {q,Z}. In each row of the first rectangle at least one entry survives unchanged. That row contributes at most c+d. Use m=min(h,2c+2d). Here the special first-round pairs are untouched by both later steps, so their payment estimate works with 2d. Beyond the two rectangles, every rule touched in round one and ordinary in round two is bounded by 2d, and rules untouched by round one have size at most b.

Writing w⁺ for max(0,w), the combined estimate at any R ≥ T is

    U ≤ 4R + (a−R)⁺ + 2(b−R)⁺ + (m−R)⁺ + (h−R)⁺.

In the last case it also holds at R=max(b,2d). The arithmetic uses U ≤ 4a, b ≤ a, c ≤ b and the bounds on h and m. For a ≤ T, 4a suffices. Otherwise use R=max(T,min(b,m)) and, in the last case, the additional estimate at max(b,2d). Expanding the maxima gives 9U ≤ 16(a+b+c+d). Costs.lean checks the linear cases and Strong.lean assembles the result. The first example proves equality is possible.

## 5. Sharing original letters

Write the score of each of the four comparator rules as its size. The new theorem is

    BPE.Four.distinct_first_four

If the first pair is xy with x ≠ y and the first new token is z, the second pair may be any pair of original letters. In particular it may contain x, y or both. There is no condition on the third and fourth pairs. The guarantee is 9/16, sharp by the 36-symbol example. The proof checks the following cases.

| First two greedy pairs | Theorem |
|---|---|
| xy, xq | shared_left_four |
| xy, qy | shared_right_four |
| xy, xx | double_left_four |
| xy, yy | double_right_four |
| xy, yx | reverse_pair_four |
| xy, yq | chain_left_four |
| xy, qx | chain_right_four |

Here q is a third original letter. Disjoint pairs were covered in Section 4. Choosing xy again with positive score is impossible. Even a first self-pair leaves no intact copy of itself. If the second score vanishes, the bound follows immediately from M=0. The reduction in Reduction.lean obtains the required freshness inequalities from nonempty choices.

### The shared first operand

Consider xy → z and xq → Z. Put

    L = min(b+c, c+T),     S = max(b, c+2d).

After round one a pack of type tx with t different from y and q has the two possible types tx and tz. After round two they have become tx, tZ and tz. The first two together cost at most min(b,T) and the last costs at most c. This proves the cap L. The same argument works for the two special forks yx/yz and zx/zz used in Section 2. The third fork yz/zz survives unchanged in round two. The payment proof only ever needs these three forks. In particular it never asks for the estimate on yx/zx. Recording that distinction in Framework.lean is important.

Other than the special group xy and yx, only xq and qx need separate treatment above L. They have pooled caps b and min(a,2b) respectively. A rule unaffected in round one and ordinary in round two costs at most T. A rule of type yt that changes only in round one also costs at most T.

Write Uᵢ for the four sizes and use positive part as in Section 4. We have

    U ≤ Σ min(Uᵢ,L) + (a−L)⁺ + (b−L)⁺ + (min(a,2b)−L)⁺.

If any size is at most S, the sum of minima is at most 3L+min(L,S). We also have U ≤ 3a+S and U ≤ 4a. These inequalities give the target by linear arithmetic, checked by clip and lowArith in Shared.lean.

Now assume every size exceeds S. Among the three possible types tx, tz, tZ at least two must be affected in the third round, or the total is at most c+2d. For a third choice uv, this forces t=v unless v is z or Z, in which case it forces t=x. Indeed the fixed left side may change only if t=v. Otherwise only column u can change, with a possible additional deletion at the selected pair when t=u. As t is an original letter and the three columns are x,z,Z, the latter possibility forces t=x. Thus at most one further original left letter t is needed.

Every large cut is now xy or ends at x. Charge a cut xy to its own first replacement. Charge a cut ending at x to the replacement beginning at that x in round one or two, if there is one. These payments are injective. A collision would require selected comparator junctions on both sides of x in a triple rxy. The later comparator rule then contains that whole triple in every copy. If r differs from y this supplies a fixed rz pack of size at most b after round one. When r=y the surviving types yz and zz cost at most T. The same fixed-triple reasoning rules out both junctions of xxx.

The unpaid cuts still have x on the right. For left letter y they have left token y or z. For left letter q they have left token q or Z. Each group costs at most T. Any remaining left letter t stays fixed and costs at most c. Spacing follows because the gap after the unmerged x survives, with adjacent xxx junctions already excluded. Thus

    U ≤ a+b+2T+c.

Combine U ≤ 4a, U ≤ a+6b, U ≤ a+b+5c and U ≤ a+b+3c+4d with respective weights 35, 28, 12 and 60. The result is 135U ≤ 240(a+b+c+d), which is exactly the claim. See Collision.lean, Supply.lean and Shared.lean.

### A repeated second operand

For xy followed by xx, the low-size estimate survives unchanged. Pooling several xx rules needs care. Alternate the selected xx junctions from the right of each consecutive run. One part is a pack of size at most min(a,2b). Every cut in the other part has another xx immediately to its right, so survives round one unchanged and costs at most b in total. If all pooled rules exceed b, adjacency would force xxx throughout the later rule, so all their junctions form a single pack. These facts give the same excess estimate, as proved in Runs.lean.

When all sizes are large, charge only round-one replacements. Among unpaid cuts the xx pack costs at most b. The remaining left names after round one lie among y, z and the single extra letter from the preceding analysis. On the right x may change to Z. The row whose left name is v costs at most T. Each of the other two rows costs at most c+d because at least one of its two cells is untouched by the third choice uv. If v is absent there are at most two remaining rows. Consequently

    U ≤ a+b+T+2(c+d).

Together with U ≤ 4a and U ≤ a+6b this gives 9U ≤ 16(a+b+c+d). See Unpaid.lean and Double.lean.

### Reversing a trace

Reflect.lean and Reverse.lean send original gap i to n−1−i on the valid interval and reverse both operands. They transport the greedy choices, neighboring tokens, rewrites, comparator spellings and disjoint spans. The first pair consists of distinct letters, so its occurrences are forced in both directions. All later greedy packs may be any maximum pack in this model. This proves the corresponding right-side cases without assuming that reversing a left-priority scan on a self-pair preserves its choices.

## 6. The reverse pair

Suppose xy is followed by yx. Put h=min(a,2b,2T). The two special types have the payment bound from Section 2 with allowance b+c. Every ordinary pack costs at most h. In particular yy becomes a rectangle with rows y,z and columns y,Z. For xx the transpose has rows x,z and columns x,Z. Each row has a pre-second-round cap b and a two-type cap T. Every cell costs at most c, or d if it is untouched by round three.

For a third choice uv, set S=max(b,T). If u lies in {y,Z} and v lies in {x,Z}, use S=max(b,min(T,c+d)) instead. In the first regime at least one rectangle has a whole row untouched, so its cap m is at most b+2d. In the second regime one rectangle has cap m at most 2c+2d. These are direct tests of which cells can change, verified in Boxes.lean and Corners.lean. Every rule larger than S belongs to xy, yx, xx or yy. For each self-pair, the union of rules larger than b is spaced.

If some size is at most S, accounting gives either

    U ≤ 2a+h     or     U ≤ a+h+max(b+c,m)+S.

To see the second bound, give each rule allowance R=max(b+c,m) when R≤h. At most 3R+S is charged at baseline. The first group has excess at most a−R, the smaller rectangle has none and the larger one has at most h−R. Here m is also capped at h. When h<b+c use allowance h instead. Only the first group can exceed it. For up to two such rules their combined excess is at most (a−h)+(b+c−h). Three or more cost at most 2a in aggregate, giving the first alternative. Budget.lean and TurnCosts.lean check the cases and arithmetic.

Suppose all four sizes exceed S. No comparator junction xy can be adjacent to another selected junction. Otherwise the later rule carries xxy, yxy, xyx or xyy throughout. The same cell tests bound it by S. Two adjacent copies of a self-pair would carry xxx or yyy and cost at most b. Touch.lean proves these exclusions.

Let X be the number of comparator cuts also taken by the first greedy merge. The remaining cuts consist of yx, xx and yy, so U−X ≤ a+2h. Only the a−X unused first replacements can change their names. Each such replacement can affect at most two neighbors. Unchanged cuts give three packs costing at most b each. Hence

    U−X ≤ 2(a−X)+3b,     2U ≤ 3a+3b+2h.

Substituting h≤a, h≤2b, h≤4c and h≤2c+4d yields the claim. See Edges.lean and Turn.lean.

## 7. The chain of two pairs

Take xy followed by yq, with x,y,q distinct. Special cuts from round one survive the second step whenever their junction remains. The other groups requiring attention are qy, qx and the pair of types yy and yq. The first costs at most b. For qx and yy use the rectangle bounds from Section 6 with the appropriate letters. The yq pack costs at most b+c, from yq and zq after the first round.

The crucial improvement is a joint estimate for all large yy and yq rules. For a baseline at least b, their selected cuts cannot be adjacent. An adjacency forces yyy or yyq throughout the later rule, giving an unchanged yy or yq after round one, of size at most b.

Charge yq occurrences still named yq after round one to that pair. Also charge a yy boundary when the y to its right is used by the second merge. These charges give distinct yq occurrences by the adjacency exclusion. They form a pack of size at most b. The unpaid cuts have types zq, yy and zy. The first costs at most c and the latter two together cost at most T. This proves a joint cap b+c+T in Join.lean.

For precision, let l and k be the capped rectangle estimates for yy and qx. Both are at most h. Use the threshold S from Section 6 with q replacing x in the test on v, and put R=min(S,h). If R≥b, the excess of the yy and yq group is at most

    max((l−R)⁺, (min(a,b+c)−R)⁺, (b+c+T−2R)⁺).

The first two entries cover a single large rule. The last covers at least two. If R<b, no yy pack exceeds R and only the second entry is needed. The other groups contribute excess at most (a−R)⁺, (b−R)⁺ and (k−R)⁺. If a<T the initial 4a bound suffices. Otherwise the joint estimate and rectangle alternatives yield 9/16. See ChainCosts.lean and ChainBound.lean. Reversal handles xy followed by qx.

## 8. Repeating the first letter

Suppose the first choice is xx → z. When the second pair consists of original letters, the two remaining cases are qx and xq for q distinct from x. Reading backwards would change which x is left over in an odd run. The proof handles both directions separately.

Put S=min(b+c,c+2d), L=min(b+c,c+T). Write w⁺ for max(0,w). The common arithmetic estimate in LeftRun.lean is

    U ≤ 4S + (a−S)⁺ + (min(a,2b)−S)⁺
            + max((min(a,b+c)−S)⁺, (b+c+T−2S)⁺).

Together with U ≤ 4a and c ≤ b this gives the target. The last maximum distinguishes one large rule from two or more.

### Second choice qx → Z

After the first scan, no remaining x can have x or z immediately on its right. In either event the scan would have encountered an unused xx. The special types zx and zz survive the second choice. Their joint allowance is T. Pool all xq cuts at cost min(a,2b).

Beyond these groups, a rule larger than S must have type qx or xt for an original t outside {x,q}. The latter has three possible forms xt, zt and Zt after two steps. If the third pair is uv and t differs from u, at most one of these forms can change. The three sizes then sum to at most c+2d. Their sum is also at most b+c. Therefore only t=u needs consideration.

In the pool of large qx and xt rules, simultaneous adjacent junctions of qxt would force the entire triple in each copy of the later rule. Each of those qx pairs must merge, giving a Zt pack of size at most c. This contradicts largeness. Thus one second-round replacement pays for its own qx cut or the following xt cut, with no double counting. Unpaid qz costs c, and unpaid xt and zt together cost T. This gives b+c+T for the pool. A single rule costs at most min(a,b+c). See Priority.lean, Match.lean, LastLetter.lean and LeftRun.lean.

### Second choice xq → Z

Now qx has the pooled cap min(a,2b). A large rule outside xx, qx and xq must have type tx with t=v outside {x,z,q,Z}. If v is outside that set, the xx allowance sharpens from L to S because at most one of zx, zZ, zz can be affected. For the xq and tx pool the same accounting applies, excluding both cuts in txq and allocating each second-round replacement once.

Otherwise there is no additional large type. If a size is at most S, use the sum of individual allowances at b+c with the reduced contribution of that rule. If all sizes exceed S, no two comparator cuts can select both junctions of xxq. In disjoint copies of this triple the first two letters either become z, leaving zq, or the first x belongs to a preceding z and the other two letters become Z, leaving zZ. The surviving boundaries give a two-type bound T, too small for the later rule.

For xx and xq, charge first-round replacements to their own cut or a following cut where available. Then charge second-round replacements to their own cut or a preceding xx. The triple exclusion prevents collisions. The unpaid xx cuts give a zx/zz bound T provided there are no four consecutive selected xx junctions. This yields U ≤ a+b+T+min(a,2b). Four consecutive xx junctions require at least three comparator rules of type xx by Section 2. Their total costs at most min(2a,a+2L), and at most one other rule remains, costing at most 2b. These estimates and U ≤ 4a suffice.

See RightRun.lean, Switch.lean, Narrow.lean, Short.lean and BothRuns.lean. Original.lean joins these arguments to the preceding cases in original_four.

## 9. Joining two copies of the first new token

Let the second pair be zz. This case allows x=y. There are a copies of z after round one and b disjoint replacements of zz, leaving a−2b copies. In original coordinates each second-round cut j consumes the first-round cuts j−1 and j+1. These are distinct across all replacements by spacing. A surviving z beside a boundary maps to an unused first-round cut. This proves the count on either side in Unused.lean.

For every nonexceptional original pair, set

    L = min(b+c, a−2b+T).

Such a pack splits into two types sharing one side, for example tr and tz. The original tr survives the second replacement and costs at most c. The tz part costs at most b before the second step, then splits into tz and tZ. The residual tz costs at most a−2b, and the tr and tZ parts together cost T. This proves L. The other orientation is symmetric.

There is also a bound b+2d unless the original pair is vu, the reverse of the third choice uv. If tr is neither uv nor vu, it splits into at most two packs of size d. If tr is uv with distinct operands, both tz and tZ remain unchanged in round three and each costs at most d. The tr pack then costs at most c ≤ b. Stock.lean verifies both orientations.

Use each threshold R=L and R=min(L,b+2d). Only the first exceptional group and possibly vu can exceed R. In the latter case R≥b, so rules of type vu above R form one pack by the triple argument in Section 3. Their excess is at most L−R. Since L ≤ M ≤ 2b ≤ a, the exceptional budget from Section 6 gives

    U ≤ 4R + max((a−R)+(M−R), 2a−3R) + (L−R).

The two estimates together with U ≤ a+3M give 9U ≤ 16(a+b+c+d). StockCost.lean checks the arithmetic and proves doubled_four. This establishes the guarantee in this case. The equality examples use two original letters in round two.

## 10. What a counterexample would require

The theorem one_new_required leaves exactly one new token in the second pair. The other operand must be an original letter. A second choice xz after xx cannot have positive score by left priority.

Let k be the saving of any one competing rule. The theorem mixed_obstruction requires all of

    9k > 10c+4d,     3k > 3c+2d,     k > 2d.

Indeed U ≤ 3a+k and U ≤ 3M+k+(a−M)⁺ by individual accounting, and U ≤ 4a. Substituting the defining bounds on M gives the inequalities under a strict violation. In particular k>c. Every rule must therefore involve a position that can change in the first two rounds. For xy → z followed by zq, its original junction must be xy, start with y or q, or end with x. For pz the alternatives are xy, starting with y, or ending with x or p.

In addition, any two distinct rules must save more than 2T together. Otherwise U ≤ 2a+2T. Combining U ≤ 4a, U ≤ a+6b, U ≤ 2a+4c and U ≤ 2a+2c+4d with weights 1, 8, 6 and 12 gives 27U ≤ 48(a+b+c+d). See pair_obstruction in Mixed.lean.

These necessary conditions alone leave a gap. A single copy of z can affect cuts on both its left and right. Assigning each changed cut to a different copy without proving disjointness can undercount the competitor. Sections 11 and 12 derive intermediate guarantees, and Sections 13 and 14 resolve the interactions.

## 11. A bound from the first three rounds

Write P=a+b+c. For a mixed choice zq or pz the theorem mixed_prefix gives

    U ≤ 2P.

Give each rule an allowance R=b+c. Every rule above R is either special (xy or yx) or belongs to a single further type, by Section 3. Write A for all special cuts above R and B for all remaining cuts above R. The latter form one pack. We prove

    |A| + |B| ≤ 2a+b.

Suppose first that x differs from y. A selected special cut cannot be adjacent to a cut of B in a triple rxy with r≠y or xyr with r≠x at the xy boundary. Otherwise every copy of the later rule contains the triple. The forced xy replacement leaves a fixed rz or zr pack costing at most b. The later rule exceeds b.

The cuts of B unaffected by the first replacement form one pack costing at most b. A changed cut of B has a neighboring first replacement. Since the original type of B is fixed and nonexceptional, changes are all on the same side. The neighboring replacements are therefore distinct. By the triple exclusion none of these replacements is a cut of A. Add these xy replacements to A. The resulting special set has size at most 2a, as required.

For x=y each xx cut lies at a first replacement or immediately after it. A pack of positions named zr with r different from x and z occupies distinct places in the latter set, disjoint from A. For zq, a nonempty B forces q≠x. The b selected zq positions therefore give |A|+b ≤ 2a, and |B| ≤ 2b. For pz the type of B must be xr with r≠x. Its xr part after round one costs at most b. Its zr part fits alongside A as just shown.

For at most two rules above R their excess totals at most 2(a−R)⁺. For three or more, use 2a+b−3R ≤ 2(a−R). This proves U ≤ 2P, using U ≤ 4a if a ≤ R. See Shield.lean, Room.lean, Joint.lean and Prefix.lean. Consequently 9/16 holds without any pair restrictions when P ≤ 8d. The equality examples satisfy P=8d.

## 12. A bound from the last round

For mixed choices we also have

    U ≤ P+34d.

At most P comparator cuts disappear in the first three greedy rounds. Label the three outputs z, Z and o. For each surviving cut, read its current left and right names. For unequal names, all occurrences of a given pair are disjoint, so the count is at most d. Equal pairs cost at most 2d by taking alternating positions in sorted order. The proof checks that consecutive live boundaries agree on their shared name after a rewrite.

* Both names among z, Z, o cost at most 12d in total. There are six ordered unequal pairs and three equal pairs.
* When neither name is among these outputs, the cut has kept both original names. Within a single rule, such cuts are still spaced. Losing the last intervening boundary would have changed an adjacent name to a new output. This costs at most d per rule.
* For zq, reserve the two unequal pairs zx and Zx globally, at cost 2d. Consider one rule with original junction lr. If r differs from x, its right name cannot become z or Z in the first two rounds. Among pairs with exactly one new name, at most four remain possible, namely or, zr, Zr and lo. If r=x, reserving zx and Zx leaves only ox with a new left name. A new right name gives at most lz, lZ and lo. Again the cost is at most 4d per rule. For pz reserve yz and yZ and exchange the roles of the two sides.

Thus the surviving cuts cost at most (12+4+2+16)d. The checks in RowCost.lean, Slots.lean and EdgesLeft.lean allow the third output name to coincide with another name in the abstract trace. Universal.lean combines these bounds. Adding 33 copies of U ≤ 2P and two copies of U ≤ P+34d proves

    35U ≤ 68(P+d).

For choices outside the mixed case the 9/16 theorem already suffices. This gives an unconditional lower guarantee of 35/68. Any strict counterexample to 9/16 would require 8d < P and 7P < 290d. The second inequality follows from 16(P+d) < 9(P+34d). In particular the fourth score would be positive. Since scores are integers, a violating run must save at least 10 tokens and its competitor at least 18. The arithmetic checks are in Audit.lean. This also excludes the tentative score pattern (4,2,1,1) against (4,4,4,3), which passes the tests in Section 10 but fails the bound of Section 11.

## 13. Closing the mixed case

Here is a guide to the rest of the Lean proof. The preceding weaker estimates remain useful sanity checks. The final proof can bypass Sections 11 and 12.

Suppose 9U > 16(a+b+c+d). Take the four competing rules in any order for purposes of counting. Each pair of rules still carries a record of which one was earlier. This is important because adjacent cuts belonging to different rules imply a fixed triple in every occurrence of the later rule. The earlier junction lies inside a fixed operand of the later rule. This argument works even when that operand contains more than two letters.

In Contest.lean, a strict violation forces

    U > 2a + T + max(b,T).

Indeed use U ≤ 4a, U ≤ a+6b and U ≤ a+3M from the previous sections, substitute the definitions of M and T and eliminate the four scores. Lean checks the linear inequalities, including the cases b<T and b≥T. Any two competing rules must therefore sum to more than T+max(b,T). Two rules of size greater than min(b,T) cannot have identical original junction type, with the possible exception of xx when the first greedy choice is xx. The precise assumptions are in Different.lean. For unequal letters the two sets form one pack. For equal letters the triple argument excludes cross-rule adjacency in the relevant cases.

Write z for the first output and Z for the second. For x≠y we can orient the second choice as zq by reflection. When x=y we have to retain the direction of the first scan.

### 13.1. Distinct first operands, then zx

After xy → z, zx → Z with x≠y, every large rule other than xy must end at a junction with x on the right. A rule of type ys with s≠x splits into ys and zs. Both survive the second choice and cost T together.

Suppose there is a competing xy rule of size above b. Its cuts are first greedy cuts. A rule with junction rx, r≠y, can use the following greedy cut whenever that x starts xy. An adjacent pair of selected cuts in rxy would force a pack of rz after round one, of size at most b, or at most T when r≠x. This prevents double counting for the large rules. Set aside a possible yx rule, and at most one rule of size at most T or of type xx with size at most b. The other rules can use distinct first-round cuts and each has at most T unpaid positions. Together these bounds contradict the strict inequality above. See Neighbor.lean, Spend.lean and Lead.lean.

If there is no such xy rule, at least three rules end in x. Pay for their cuts using a greedy xy on the right or a second-round replacement at the cut itself. For m distinct original left names there are at most m+1 possible left names at the remaining positions. A z followed by x would already have merged. Of the m+1 packs, at most one can be the third pair or its reverse. The cost is at most c+m min(c,2d). If the third pair starts with a name other than x, at most two packs can change, giving 2c+(m−1) min(c,d). TailSmall.lean and TailCount.lean combine these bounds with the fourth rule. Triple.lean proves the reflected result.

### 13.2. Three distinct letters

For xy → z, zq → Z with x, y and q distinct, consider rules with x on the right again. The corresponding estimates now use only a first-round payment, with at most m+2 remaining left names because both z and Z can survive. Outside this group, the only potentially large new type besides xy is yq. It has size at most b+c, reduced to b+d when the third pair starts with x. Other types have size at most b or T. The two- and three-rule counts in Extension.lean, ExternalSide.lean and ExternalCount.lean force some xy rule to exceed b. ExternalSort.lean verifies that all assignments of the four rules are covered.

That xy rule and any sufficiently large rule of type rx with r≠y or yq cost at most a+T together. The adjacent triple argument prevents sharing the greedy cuts used in this accounting. ExternalLow.lean shows there must be such a large rule. The pair inequality then makes both other rules large too. Two different rx rules cannot both fit, as they would use disjoint first-round cuts even when counted together. Only xy, yx, yq and one rx remain.

If a selected xy is immediately followed by a selected yx, the later rule contains disjoint copies of xyx. Their first merges cannot be followed by the second merge zq. Their number is at most a−b. Their surviving junctions zx and zz also give b+c, sharpened to b+2d unless the third pair is zx or xz. In that exception the yq allowance sharpens to b+2d. LoopCost.lean checks the resulting contradiction. Without adjacency, the xy, yx and yq rules together cost at most a+min(b,T)+T. The remaining rx rule costs at most a. See BackPay.lean and ExternalHigh.lean.

### 13.3. First choice xx

By left priority every xx position is a greedy cut or immediately follows one. Thus there are at most 2a positions in this union. The case xz after xx cannot have a positive score.

* For zx, consider the competing xx rules above T. With at least two such rules we count them inside the union of 2a positions. For an external rx junction, move its charge to the following greedy cut, if present. For xr, use its own position when preceded by a greedy cut. The triple rxx forces the first two x letters to merge, leaving rz of size at most T. This prevents a collision with a large xx rule. With fewer than two large xx rules, three other rules cost at most b+c each. Exceeding c+2d requires one of two specific types determined by the third pair. At most one can exceed b+2d. See Triple.lean through SelfBound.lean.
* For zq with q≠x, the b second-round cuts occupy positions immediately after greedy cuts and cannot be xx. Thus all xx cuts together cost at most 2a−b. With two xx rules this restriction and the preceding charge to a following greedy cut suffice. Otherwise at least three rules have x on the right. Each can use its own greedy cut or the following one. If two charges collided at an xx, a triple rxx would result. SelfTall.lean excludes the collision, including when r=q. An unpaid xx now has left name z. The three rules have at most four possible left names after round two, giving a+c+3 min(c,2d) in total. The remaining rule can be chosen with cost at most b+c. See SelfColumn.lean through SelfExtension.lean.
* For qz with q≠x, use the 2a positions directly. If there are two xx rules, an xr rule can take its own position immediately after a greedy cut. For a qx rule we can take the next greedy cut when both rules involved exceed b, because qxx would otherwise force the second greedy pair qz in every copy of the later rule. FrontFees.lean and FrontPair.lean treat the smaller sizes separately. With at most one xx rule, each rule must exceed c+2d. Besides xx, qx and xq, only xu is possible, where uv is the third choice. All four types must occur. In the union of 2a positions, include xx directly, move qx to a following greedy cut and take the positions of xq and xu that immediately follow greedy cuts. The charges are disjoint. The unpaid counts cost at most 4c together. If v≠x they also cost at most 6d. If v=x they cost at most 3c+d and qx costs at most b+d in total. FrontThird.lean and FrontAll.lean verify the arithmetic.

This establishes repeatedFirst for every possible second choice after xx. LastPattern.lean now reduces any strict violation, up to reflection, to one orientation.

## 14. The last pattern, xy → z followed by zy → Z

Assume x≠y. Call xy and yx special, and the other original junctions ordinary. Any ordinary rule of size above c is of type rx or ys. Apart from yy, such a rule costs at most b+c and at most c+T. For example rx splits into rx, rz after the first round and rx, rz, rZ after the second. The latter two share a side. For ys, s≠x,y, the three possibilities are ys, Zs, zs. See LastKinds.lean.

### At least three ordinary rules

Among three ordinary rules at most one can exceed b+c, since any such rule would have to use yy and large duplicates are excluded. Suppose one of the three saves at most c+2d. Of the two others, one costs at most b+c and the other at most min(a,2b). Adding the fourth rule at cost a gives the two estimates

    U ≤ a+3b+2c+2d,      U ≤ 2a+b+2c+2d.

Together with U ≤ 4a and U ≤ a+6b these exclude a violation. Thus all three exceed c+2d.

For rx to exceed that threshold the third pair uv must have v=r, except for r=x, u=x and v in {z,Z}. For ys with s≠x,y it must have u=s. Indeed, if at most one of the three resulting packs can change, its size is at most c and the other two cost d each. Two large rules of the same kind would have the same original type. Hence the required three are yy, yu and vx with u≠x,y and v≠y. The exception for xx is incompatible with a large ys.

Count yy and yu together. For a cut immediately after a first-round replacement, charge that replacement. For a cut immediately after a second-round replacement, charge the first replacement inside it. A collision between these payments would require two successive selected junctions in yyu, or two adjacent charges in the yy rule itself. The latter is impossible by spacing. In yyu the second y cannot be part of a greedy xy, so its junction with u is still yu after round one. That pack costs at most T, contradicting the size of the later rule.

The unpaid yy and yu junctions still have their original labels after two rounds. The yy pack cannot change in round three. The yu pack is neither the third choice nor its reverse. These two packs together cost at most min(2c,3d). In particular we may use 3c and 3d. Their total with payments is at most a+min(3c,3d). The third ordinary rule costs b+c, and the remaining rule at most a. Also yy costs at most 2b and both other ordinary rules cost b+c each. We obtain

    U ≤ 2a+b+c+3d,      U ≤ 2a+b+4c,      U ≤ a+4b+2c.

These contradict 9U > 16(a+b+c+d). See LastFree.lean, LastShared.lean and LastNormal.lean.

### Both special rules

Two rules of the same special type would form a single pack of size at most a. If a third rule is ordinary it costs at most M, giving U ≤ 2a+M. If all are special they cost at most 2a. Therefore the two special rules must be exactly xy and yx.

Write X for the xy rule. If it costs at most b, both ordinary rules must exceed T by the pair inequality. At least one has type other than yy, so costs at most min(b+c,c+T). Together with the other rule's 2b cap this yields U ≤ 2a+2b+c and U ≤ a+3b+2c+2d. These suffice. Similarly, if both ordinary rules cost at most max(b,T), both exceed T and cost at most b. At least one costs at most c+T. This gives U ≤ 2a+2b and U ≤ 2a+b+2c+2d, which suffice with the earlier bound U ≤ a+3M.

Thus X exceeds b and some ordinary rule exceeds max(b,T). Each such large rule can share a budget a+T with X. Charge an rx cut to the first-round replacement on its right or a ys cut to the one on its left. Overlap with X would force a fixed triple rxy or xys whose surviving junction costs at most b. This implies the other ordinary rule must also exceed max(b,T). If both are on the same side they can charge distinct replacements and their two unpaid packs cost at most 2T. This leaves one rx and one ys.

The unpaid rx costs at most c. If s≠y, the ys rule costs at most b plus the unchanged zs pack. Either rx or zs is neither the third choice nor its reverse. Thus the two packs together cost at most T. With X, the two ordinary rules cost at most a+b+T, and the yx rule contributes at most a.

Finally let s=y. If a selected xy immediately precedes a selected yx, disjoint xyx triples force the later rule to cost at most min(a−b,b+c). Either its b+c bound or the rx rule's b+c bound improves to b+2d, since zx and rx cannot both be exceptional for the third pair. LastBack.lean eliminates this case. Otherwise charge X, yx and yy to first replacements at X or immediately to the left of the other cuts. The unpaid yx splits into yz at cost b and yx at cost T. Unpaid yy costs T. Using the rx cap c+T gives U ≤ a+b+4c+6d. Counting X and rx together and adding yx and yy gives U ≤ 2a+2b+c. Three copies of the latter estimate and one of the former give 4U ≤ 7a+7b+7c+6d, enough for the desired bound.

LastBoth.lean verifies the cases. Optimal.lean joins them through the order information of the four rules. This proves the lower bound without any restriction on the greedy pairs.

## 15. Sharpness in the same formal model

Certificate.lean constructs the first example of Section 1 directly in original coordinates. For each greedy row, the raw count of every live pair is at most the chosen pack size. This is a sufficient upper bound on every disjoint pack on this particular input. The certificate also checks spacing, the first scan, the intervening rewrites and all four competing tiles. The greedy score is 9 and the competing score is 16. The universal theorem forbids a higher competing score. Both plans are also legal full scans by the separate list computation.

Exact.lean defines Guarantee num den using the same Trace and Tile predicates for every input, including this witness. It proves

    BPE.Four.exact_four (num den : ℕ) :
      BPE.Four.Guarantee num den ↔ 16*num ≤ 9*den

For den positive this characterizes all valid rational guarantees. The witness attains equality, so no limiting argument is needed.

## 16. Literature and scope

[Kozma and Voderholzer](https://arxiv.org/abs/2411.08671) study approximation by greedy pair encoding. [Baliga, Xie and Byju, version 3](https://arxiv.org/pdf/2611.08671v3#page=21) explicitly leave the finite-budget question open for budgets at least three in Section 11. Their general guarantee gives (1−(1−2/4)⁴)/2 = 15/32 at four merges. The paper also lists this value in its results history. Their asymptotic constant concerns a different quantifier over budgets. This note addresses four merges only.

I checked targeted searches for four merges, 15/32, 35/68, 9/16, finite budgets, and [the AFTD formal BPE results](https://rainwangphy.github.io/aftd-platform/d/bpe_full_merge/). I found no prior proof of the exact unrestricted four-step value in the sources checked. This is a literature check, with no claim of research priority. No external peer review has taken place.

### Scope of the formalization

The original-gap formalization represents a string of n+1 symbols by an indexed function on the first n+1 natural numbers. Relabeling a finite input alphabet injectively preserves equality, scores and feasible merges. A token is always a contiguous interval. Inductively, replacing adjacent tokens deletes their common original boundary and changes the names beside the nearest surviving cuts exactly as Rewrite specifies. A chosen full merge is a maximum pack of its pair by the run calculation in Section 2. Greedy makes it maximal across all pairs. Empty rounds can pad an exhausted input. A partial comparator rule on any two names has fixed spellings, so all its occurrences have the same two lengths, interior cuts already removed, exterior cuts present when they exist, and disjoint spans. These are exactly the necessary Tile fields. Thus ordinary runs are covered by the proved inequality. The reverse implication is unnecessary because the witness is also a full list run.

Lean verifies the exact result in this representation and separately computes concrete list examples. The preceding interpretation of a general list-based tokenizer in original coordinates is a mathematical argument. The development does not formalize a translation from an external implementation of BPE, nor a real-valued infimum over that implementation. An empty string has zero utility and is irrelevant to the ratio with positive denominator.
