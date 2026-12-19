# The Leader Rule without Its Assumptions

*Working note. The overview's worked case says that exaggeration, followed through, reduces an election to majority comparisons, and step 4 of the alignment argument asks what level is left when voters are strategic. The Leader Rule with Memory as Fictitious Play shows that one play of strategic approval voting approaches the maximal lottery, and its proofs use four assumptions: voters remember all earlier polls, the challenger of a poll is the candidate who came second, voters answer by the leader rule, and the electorate is large. This note removes them one at a time and asks what the play then does and how far the outcome can fall. Propositions 1 to 3 are proved here and checked by the script; everything else is computed, on random electorates of 31 voters and by short searches, which show what exists and not what does not; Section 6 is interpretation. Propositions 1 to 3 and the example after Proposition 1 are checked in Lean (`lean/Alignment/LeaderVariants.lean`; Proposition 3 for every weight w ≥ 0).*

## 1. The variants

The base is the play of *Strategy and the Maximal Lottery*, Section 2: approval voters answer a poll (leader L, challenger R) by the leader rule, every voter recalls one earlier poll drawn uniformly, and the two highest scores give the next poll. One thing is changed at a time.

Memory:
- **latest**: every voter answers the latest poll;
- **last 10**: voters recall one of the last ten polls;
- **fading**: a poll k rounds back is recalled with weight 0.99ᵏ;
- **half**: half of the voters answer the latest poll, the other half recall as in the base.

The electorate:
- **sampled**: each of the 31 voters draws her own poll, so that the scores are random and not their expectations.

The challenger:
- **independent**: a voter recalls a past leader, and as challenger another past leader, drawn by how often each has led, in place of the candidate who came second to that leader.

The way of answering, in place of the leader rule:
- **weight w**: a candidate other than the leader is approved if it is better than a mixture of leader and challenger with weight w on the challenger (w = 0.05 and 0.25), as in *Strategy and the Maximal Lottery*, Section 4;
- **the less liked front-runner**: a voter approves the front-runner she prefers and every candidate she prefers to the other one. This uses rankings only. It is the direction in which best replies leave the leader rule in the model of ballot mistakes when ties of three are neglected: a voter who approves the leader weighs a lower candidate against the runner-up (*The Common Rationale*, Section 3).

## 2. What is proved

**Proposition 1 (latest poll only).** Let no margin between two candidates be zero, as with an odd number of voters. If every voter answers the latest poll by the leader rule, the leader of a round is followed by itself or by a candidate that beats it by the largest margin among all candidates. So a Condorcet winner that leads keeps the lead, the candidates of the top cycle (the Smith set), once one of them leads, are not left, and which polls recur depends on the margins only through their order. A Condorcet winner need not ever lead. *(Proved here; the first statement checked on every round of the computations below, the last by the example.)*

*Proof.* At the poll (L, R) the leader has as many approvals as there are voters who prefer it to R, and every other candidate x as many as prefer x to L. So the highest score is the leader's or that of the candidate preferred to L by most voters. If L is beaten by someone, that candidate is preferred to L by more than half and beats L; if L is beaten by no one, every other score is below half and L's is above. A candidate that beats a member of the top cycle is in it. ∎

*Example.* Fifteen voters: 4 rank ASBC, 1 ABSC, 1 ABCS, 5 BSCA, 3 CSAB and 1 CASB. S is the Condorcet winner, by 1, 1 and 5 voters, and is ranked second by twelve of the fifteen. A beats B by 5, B beats C by 7 and C beats A by 3. From every poll led by A, B or C the leaders go round A, C, B for ever and S is never elected, because the candidate that beats the leader by most is always the next of the three and never S. No ties are involved. With memory the same electorate elects S: it is the maximal lottery.

**Proposition 2 (an independent challenger).** Let voters recall a past leader and an independent challenger as above, and suppose the candidate L has come to lead nearly always. Then L keeps the lead as long as its average margin against the other past leaders, weighted by how often they led, is larger than the largest margin of any candidate against L. *(Proved here, for the limit in which L's frequency is one; that the play ends this way is computed.)*

*Proof.* Nearly all recalled polls are led by L. A candidate x other than L then has the score n/2 + m_xL/2, and L has n/2 plus half its average margin against the challengers, who are the other past leaders in the proportions in which they led. ∎

The condition does not ask that L be beaten by no one. A candidate that has led against weak rivals keeps the credit for it, and nothing takes the credit away when a stronger candidate comes second. In the base the challenger is that stronger candidate, and the leader's credit is used up exactly when it is caught (*The Leader Rule with Memory as Fictitious Play*, Proposition 1).

**Proposition 3 (what holds throughout).** Under the leader rule and under each of the other ways of answering of Section 1, a candidate that every voter ranks below some other candidate has at every poll at most the score of that candidate. So with any memory and any choice of challenger it leads only by a tie. *(Proved here, case by case; checked on 4730 such pairs at all polls.)*

*Proof.* Let every voter prefer y to x. If neither is the leader, both are judged against the same threshold, and whoever approves x approves y. If x is the leader, a voter who approves it prefers it to the challenger, and y is then above the leader, the challenger and any mixture of them, so she approves y. If y is the leader, a voter approves x only if x is above the challenger or above the mixture, and then she prefers the leader to the challenger and approves the leader. ∎

## 3. What the play does

One hundred electorates of 31 voters with utilities drawn uniformly, for each number of candidates, 4000 rounds, frequencies of the leader over the second half. A play is *near* if its frequencies are within 0.03 of the maximal lottery, *locked* if one candidate leads in more than 99 per cent of the rounds and the play is not near.

**Without a Condorcet winner** (in each cell: three, four and five candidates):

| | near the maximal lottery | locked on one candidate | neither |
|---|---|---|---|
| base | 80, 85, 83 | 0, 0, 0 | 20, 15, 17 |
| latest | 0, 0, 0 | 0, 0, 0 | 100, 100, 100 |
| last 10 | 5, 8, 3 | 0, 0, 0 | 95, 92, 97 |
| fading | 63, 68, 58 | 0, 0, 0 | 37, 32, 42 |
| half | 6, 13, 4 | 0, 0, 0 | 94, 87, 96 |
| sampled | 12, 23, 17 | 0, 0, 0 | 88, 77, 83 |
| independent challenger | 0, 0, 0 | 92, 93, 95 | 8, 7, 5 |
| weight 0.05 | 18, 14, 17 | 17, 17, 12 | 65, 69, 71 |
| weight 0.25 | 1, 0, 1 | 56, 49, 50 | 43, 51, 49 |
| less liked front-runner | 1, 0, 0 | 1, 2, 0 | 98, 98, 100 |

The base is not near in every case because it is slow (the rate is the inverse square root of the rounds). Whether the others are only slow was checked on 30 electorates with four candidates, by the median and the largest distance from the maximal lottery after 4000 and after 64,000 rounds:

| | after 4000 rounds | after 64,000 rounds |
|---|---|---|
| base | 0.014, 0.048 | 0.005, 0.011 |
| fading | 0.024, 0.055 | 0.024, 0.055 |
| sampled | 0.056, 0.105 | 0.052, 0.089 |
| half | 0.136, 0.306 | 0.136, 0.306 |
| last 10 | 0.207, 0.440 | 0.207, 0.440 |
| latest | 0.306, 0.645 | 0.306, 0.645 |

Only the base moves. In these computations every departure from full memory, and the finite electorate, leaves a distance that did not shrink between 4000 and 64,000 rounds: small for a slowly fading memory, about 0.05 for 31 voters who each draw their own poll, and large when half of the voters or all of them look at the latest poll only.

**With a Condorcet winner.** The base and every variant of memory elect it in all 300 electorates but one (latest, five candidates). The others:

| | Condorcet winner leads (share of rounds) | leaders outside the top cycle | a Condorcet loser leads |
|---|---|---|---|
| independent challenger | 0.92, 0.87, 0.89 | 0.08, 0.13, 0.11 | 0 |
| weight 0.25 | 1, 1, 0.99 | 0, 0, 0.01 | 0 |
| less liked front-runner | 0.87, 0.76, 0.66 | 0.13, 0.24, 0.34 | 0.04, 0.03, 0.01 |

With an independent challenger the play locks on another candidate in about one electorate in ten although a Condorcet winner exists. Under the rule of the less liked front-runner the Condorcet winner leads in two thirds to seven eighths of the rounds, and a candidate that loses every comparison leads in a few per cent of them.

## 4. How far it falls

**On average, not at all.** Utility lost per voter against the candidate with the largest total, utilities being between 0 and 1: on the electorates of Section 3 every variant loses 0.02 to 0.03 on average without a Condorcet winner and 0.01 with one, the same as the maximal lottery, and several lose slightly less. The largest excess over the maximal lottery in a single electorate is between 0.00 and 0.07. Uniform utilities make the candidates nearly equal in total, so this says little about what can happen.

**By search.** Starting from a random electorate, one voter at a time was redrawn and the change kept when the loss in excess of the maximal lottery did not fall (300 steps, 1500 rounds per play, one start):

| | candidates | loss of the play | loss of the maximal lottery | what was found |
|---|---|---|---|---|
| base | 3 | 0.041 | 0.032 | no Condorcet winner; the play has not converged |
| base | 4 | 0.087 | 0.081 | the same |
| latest | 3 | 0.073 | 0.023 | a cycle with frequencies 1/4, 1/4, 1/2 |
| latest | 4 | 0.133 | 0 | a Condorcet winner that never leads, as in the example of Section 2 |
| independent challenger | 3 | 0.134 | 0 | locked on a candidate other than the Condorcet winner |
| independent challenger | 4 | 0.155 | 0 | the same |
| weight 0.25 | 3 | 0.098 | 0.049 | no Condorcet winner; locked on one candidate |
| weight 0.25 | 4 | 0.093 | 0.053 | no Condorcet winner |
| less liked front-runner | 3 | 0.237 | 0 | a Condorcet winner exists; the Condorcet loser leads in 34 per cent of the rounds |
| less liked front-runner | 4 | 0.177 | 0 | a Condorcet winner exists and leads in 1 per cent of the rounds |

For comparison, the largest loss that longer searches found for the maximal lottery itself, where a majority outvotes an intense minority, is 0.23 with three candidates (*Strategy and the Maximal Lottery*, Section 6, in another model of play). So with an assumption removed the play can lose, in electorates where the maximal lottery loses nothing, about as much as these searches found for majority rule. The searches are short and give lower bounds on the worst case; the bounds that do not come from a search are larger, one half for the maximal lottery and 1 − 2/k for the play without memory (*Bounds on the Loss from Rankings*, Propositions 2 and 4).

## 5. Each assumption in turn

- **Memory of all polls.** Needed, and in full. With the latest poll only the play follows the largest defeat of each leader, the sizes of the margins beyond their order play no part, and a Condorcet winner whom nearly everyone ranks second can stay unelected for ever (Proposition 1). A memory of ten polls, or half of the voters without memory, is not much better; with a memory of any fixed number of polls a Condorcet winner whom nearly everyone ranks just below a few favourites can stay unelected for ever, and nearly the whole scale is lost (*Bounds on the Loss from Rankings*, Proposition 5). A memory that fades slowly stayed close to the maximal lottery, without reaching it, in the electorates computed here; on the family of *Bounds on the Loss from Rankings*, Section 4, a memory that fades by 0.99 per round loses 0.86.
- **A large electorate.** Thirty-one voters who each recall their own poll stay at a distance of about 0.05. Whether this distance shrinks as the electorate grows was not computed.
- **The challenger is the candidate who came second.** Without it the play locks on a single candidate in more than nine electorates in ten, and on a candidate other than an existing Condorcet winner in about one in ten (Proposition 2).
- **The leader rule.** A weight of one twentieth on the challenger loses the maximal lottery in five electorates of six, and the play locks in one of six; with a weight of one quarter it locks in half. The rule of the less liked front-runner, which is as ordinal as the leader rule, neither approaches the maximal lottery nor locks, fails to elect a Condorcet winner in a quarter of the rounds on average, and lets a Condorcet loser lead.

What survives every removal is Proposition 3, that a candidate everyone ranks below another does not lead, and the absence of a loss on average over electorates with uniform utilities. What does not survive any of them is the maximal lottery; and the election of an existing Condorcet winner, which the base shares with every play that has memory and the leader rule, is lost with the challenger and with the rule.

## 6. Reading

*Interpretation.* The maximal lottery is where this play goes under all four assumptions together, and in the electorates computed under no three of them. It is therefore a property of one exact form of strategic behaviour and not of strategic behaviour, which confirms and sharpens what *Strategy and the Maximal Lottery* found for the leader rule alone. The theorem of *The Leader Rule with Memory as Fictitious Play* explains why: the play is fictitious play of the game of margins only as long as a candidate's gain depends on the leader alone and the leader's credit is taken back by the candidate who catches it, and each removal breaks one of the two.

For step 4 of the argument this means that the play gives no level that strategy cannot undercut. Without the assumptions the outcome is not bounded below by the maximal lottery, not confined to the top cycle, and not sure to be a Condorcet winner where one exists; in single electorates the searches found losses of up to 0.24 per voter where the maximal lottery loses nothing, and without memory a family loses 1 − 2/k (Worst cases, below). The only bound that held throughout is that no candidate wins whom everyone ranks below another. On average over random electorates nothing is lost, so the departures are not a general decline: they are a loss of any guarantee.

The variants are those that were at hand, and all of them keep approval ballots, a single shared history of polls and voters who answer one poll. They do not include exact best replies, for which *Strategy and the Maximal Lottery*, Sections 5 and 6, has the corresponding computations, with a similar result on average and no runaway found.

## 7. What is not shown

- **Worst cases.** The searches are short, from one start, with 31 voters. For the variant that answers the latest poll only, a family of electorates with k candidates loses 1 − 2/k per voter where the maximal lottery loses nothing, so it has no bound beyond the 1 − 1/n that Proposition 3 gives; the maximal lottery itself loses at most one half (*Bounds on the Loss from Rankings*, Propositions 2 and 4). For the other variants no bound is proved beyond Proposition 3.
- **The size of the electorate** in the sampled play, and noise of other kinds.
- **Why the weights lock.** Proposition 2 explains the lock for an independent challenger. For voters who weigh a candidate against a mixture the lock is computed and not explained.
- **The limits of the cycling plays.** For the latest poll they are the cycles of the map that sends a leader to the candidate beating it by most; for the other variants that neither converge nor lock, what the frequencies are was not examined.
- **Combinations.** One assumption is removed at a time.
- **Other starting histories.** Locks and cycles can depend on the first polls; each play was started from one poll for every ordered pair, the latest-poll play from one poll.

## Computations

`scripts/strategy/leader_ablation.py`: the tables of Sections 3 and 4, the example of Section 2, and the checks of Propositions 1 and 3.

## References

As in *Strategy and the Maximal Lottery* and *The Leader Rule with Memory as Fictitious Play*. That iterating the leader rule on the latest poll can cycle without electing an existing Condorcet winner is known (Kloeckner 2022, arXiv:2001.04216, cited there from the abstract and a summary).
