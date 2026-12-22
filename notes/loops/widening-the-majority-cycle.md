# Widening the Majority Cycle

*Working note for key question 8f of the alignment roadmap, continuing [Widening until It Fits](widening-until-it-fits.md). A majority may prefer a to b, b to c and c to a. How much less sharply do these comparisons have to be held until they fit together, and what is left of them then? The propositions are proved here and checked in Lean (`lean/Loops/MajorityWidening.lean`); Section 3 on up to five alternatives uses a cited theorem. The program `scripts/contextuality/majority_widening.py` compares them with linear programs and random electorates. Section 6 is interpretation. Propositions 2, 3, 5 and 6 restate or lie close to known results on majority relations, named where they are used; what is added is that they answer one question.*

## 1. What is different here

In *Widening until It Fits* each step round the loop was one-to-one. Some values came back changed, and forgetting the change was enough. "Above" is not one-to-one. If the alternatives have places in an order, going once round leads strictly downwards and never returns. So there is no part of the place that stays the same on the way round, and three things can be held less sharply instead: the *place* of an alternative, the *difference* between alternatives, and the *claim* that one is above the other.

## 2. The place of one alternative

Let the claims be "x₁ above x₂, …, xₙ above x₁", on finitely many heights. All places are known sharply except that of x₁, which both views that contain it read through the same channel. A *whole* is one lottery over the report and the other places that gives each view a lottery it could have.

**Proposition 1.** (a) If the reading has no noise, there is a whole exactly when it reads alike two heights that are at least n apart.
(b) If the reports can be scored so that the mean score rises with the height, there is no whole, however noisy the reading. *(Lean, `sharp_reading`, `rising_mean`.)*

*Proof.* (a) In a whole some report r comes with places x₂ and xₙ. The first view says that r is the reading of a height above x₂, the last that it is the reading of a height below xₙ, and x₂ is n − 2 steps or more above xₙ. Conversely take two such heights and put the others between them. (b) By the first view the mean score of the report is above that of a reading of x₂. By the last view it is below that of a reading of xₙ, which lies no higher than x₂. ∎

So a coarse scale helps only if **one of its steps is wide enough to hide the whole way round**. Noise by itself does not help. As long as a higher place still tends to look higher, the contradiction is there on average. This differs from claims that are missed with some chance, where a little doubt from each is enough (Section 4).

## 3. The difference between alternatives

Read the alternatives themselves more coarsely, so that some are no longer told apart, and ask that no claim is reversed.

**Proposition 2.** If a reading of the alternatives into an order reverses no claim, then alternatives on a common cycle are read alike. Reading alike these and no others reverses no claim, and it is the sharpest such reading. *(Lean, `merge_cycle`, `merge_blocs`. Known: the strong components of a relation are ordered.)*

*Proof.* Following the claims from a to b, the reading never rises, and back from b to a neither. So both are read alike. Conversely "can be reached by claims" is an order on the blocs that remain. ∎

This is the counterpart of the reading by orbits. What is left is an order of blocs. Inside a bloc nothing is left, and for the plain cycle of three this is everything.

## 4. The certainty of the claims

Now let each claim be held with a chance. Every electorate gives such chances: draw a voter, and "a above b" holds with the share of the voters who say so.

**Proposition 3.** Round a cycle of n alternatives the shares of any electorate add up to at most n − 1. So some claim on it has at most the share 1 − 1/n behind it. *(Lean, `cycle_shares`, `some_weak`. Known.)*

*Proof.* No ranking agrees with all n claims. ∎

So **the comparisons fit as long as each is held with the share of the votes behind it**. The voters themselves are the whole. The cycle appears when a share above one half is sharpened into certainty, and that is what majority rule does.

How much sharpening is possible before that? Let m be the margin of a claim as a share, so that the claim has the share (1 + m)/2 behind it, and multiply all margins by the same factor λ.

**Proposition 4.** For three alternatives some electorate has the sharpened margins exactly when none of them is above 1 and λ·|m₁ + m₂ + m₃| ≤ 1, with the margins taken one way round. Their sum is the share of the voters whose ranking goes this way round (abc, bca, cab) less the share of those who go the other way. *(Lean, `three_shares`, `room`, `lean_round`.)*

*Proof.* The margins add up to at most 1 either way round, by Proposition 3 with n = 3. Conversely let the shares p, q, r add up to between 1 and 2. Voters who agree with two of the claims are needed with the total weight p + q + r − 1. They can be divided among the three pairs of claims so that no claim gets more than its share, and those who agree with one claim only fill up the rest. The sum of the margins is counted ranking by ranking: 1 for one way round and −1 for the other. ∎

- If all voters go the same way round, there is no room at all. Any sharpening of all margins together leaves nothing that a group of rankings could hold.
- The more evenly the two ways round are mixed, the more room there is.
- For up to five alternatives the condition on every three is enough (Dridi 1980). From six on it is not (*How Cycles Compose*, Proposition 3).

## 5. The weakest claims only

A claim can also be let go entirely. This can be done evenly, by asking the same margin of every claim, or only where a cycle is. Keep a claim if on every cycle through it some other claim is weaker. This is the rule of Split Cycle (Holliday and Pacuit 2023).

**Proposition 5.** The claims that are kept have no cycle. They include every claim that an even threshold keeps, if the threshold is high enough to leave no cycle, and every claim between different blocs. *(Lean, `kept_acyclic`, `threshold_kept`, `between_blocs_kept`.)*

*Proof.* If a over b is kept, a has a stronger path to b than b has back, and this relation is an order (Schulze 2011; see Section 6). If the claims from some strength on have no cycle, there is no way back that is as strong as any of them. A claim between blocs has no way back at all. ∎

So **it does not have to be the same everywhere, and letting go only where the conflict is never loses more.** An even threshold sacrifices claims that contradict nothing. A margin above 1 − 2/n leaves no cycle of n (Proposition 3), but it is seldom needed.

What is left on random electorates of 25 voters with a cycle, as the mean share of all pairs *(computed)*:

| alternatives | blocs | even threshold | weakest claims let go |
|---|---|---|---|
| 3 | 0 | 0.42 | 0.42 |
| 4 | 0.34 | 0.53 | 0.63 |
| 6 | 0.49 | 0.59 | 0.73 |
| 8 | 0.47 | 0.58 | 0.74 |

With three alternatives and one weakest claim, 2/3 is left. The mean is lower because weakest claims of the same margin are all let go. If all three are equal, nothing is left, as it has to be if no alternative is preferred by the rule.

## 6. From wide to sharp

Begin with only the strongest majorities and let weaker ones in step by step. At each level some alternatives are linked one way, and some are linked both ways and form a bloc.

**Proposition 6.** What has come together in a bloc at one level stays together at every sharper level. The relation "at some level linked one way only" is an order. *(Lean, `together_stays`; `Schulze.beats_trans`. The second is the theorem of Schulze 2011 on strongest paths, read level by level.)*

*Example.* Nine voters, a over b by 5, b over c by 3, c over a by 1. At level 5, a is above b. At level 3, a is above b and b above c. At level 1 all three are one bloc.

Two things follow.

- *A wider level is not always a coarsening of the sharper one.* At level 3 a and b are told apart, and at level 1, where more is claimed, they are not. The sharper level by itself has forgotten what the wider one knew. This answers the second question of 8f in the negative for this case. In *Agreement and Width* sharper positions split a group; here more claims join alternatives together.
- *If what was seen first is held on to, there is an order at every level.* A claim that comes later and contradicts it gives way. The order contains all claims that are kept in Proposition 5. It also says something about pairs whose own claim was let go, and it may go against that claim: in the example a is above c.

## 7. Reading

*(Interpretation.)*

- *The conflict comes from the sharpening.* A group in which no one is confused can hold comparisons that do not fit together, once each is taken as settled. Held as strongly as they are supported, they fit. What this whole does not give is one outcome. It is a lottery, or the voters as they are.
- *Four ways of letting go, and four things left.* An order of blocs, an order with gaps, an order seen first, or all comparisons with their shares. None of them is the right one. They differ in what they give up, and which loss matters is a question for those concerned.
- *Constraints in an order.* Holding on to what was seen first treats the claims as constraints of which a weaker one may be broken for a stronger one. The levels are not put in; they are the margins that the votes have. This is a small case of the first question of 8f, for claims in place of positions.
- *A limit of this.* Here the order of the claims is the size of majorities, and a large majority may be mistaken. The note takes the votes as given. It leaves out that talking may change them, and the objection of someone who is outvoted (*Calling against a Vote*).

## 8. What is not shown

- *The best way to blur several places at once.* Proposition 1 blurs one.
- *Which readings with noise leave a whole.* Proposition 1 (b) excludes a class. Of the random channels outside it, some have a whole and some have none.
- *How much of a sharpened electorate is possible from six alternatives on.*
- *Loops that share questions,* for views other than comparisons.

## References

Only abstracts or extracts were read, unless marked. † = cited from memory.

- Dridi, T. (1980). Sur les distributions binaires associées à des distributions ordinales. *Mathématiques et Sciences humaines* 69, 15–31. (Through other papers.)
- Greenberg, J. (1979). Consistent majority rules over compact sets of alternatives. *Econometrica* 47, 627–636. † (Majorities large enough to exclude cycles.)
- Holliday, W. H. and Pacuit, E. (2023). Split Cycle: a new Condorcet-consistent voting method independent of clones and immune to spoilers. *Public Choice* 197, 1–62. arXiv:2004.02350.
- Schulze, M. (2011). A new monotonic, clone-independent, reversal symmetric, and Condorcet-consistent single-winner election method. *Social Choice and Welfare* 36, 267–303. †
- *Widening until It Fits* (`widening-until-it-fits.md`); *How Cycles Compose* (`how-cycles-compose.md`); *How Much Has to Be Let Go* (`../alignment/how-much-to-let-go.md`); *Agreement and Width* (`../consent/agreement-and-width.md`); *Calling against a Vote* (`../consent/calling-against-a-vote.md`).
