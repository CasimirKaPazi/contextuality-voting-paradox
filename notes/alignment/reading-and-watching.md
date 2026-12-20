# Reading and Watching

*Working note for key question 5 of the alignment roadmap, on its open point: how much each party must be able to check of the other. There are two ways of checking. One party can read the other, its program or its reasoning, before acting; or it can watch what the other did, and act again. For reading, what is in hand is collected in Section 1. For watching, Section 2 states a small model of a weaker and a stronger side; the model is the known one of a repeated trust game †, and the statements are elementary. Section 3 is what the two give together, and is interpretation. Computed: `scripts/strategy/reading_and_watching.py`. Lean: `lean/Alignment/ReadingAndWatching.lean`, for statements 1 to 3.*

## 1. Reading

In hand, from the notes named.

- A party that cooperates on evidence is never exploited and cooperates with everyone its test accepts; there is one such conduct for every sound test, and each misses some who would have cooperated (*Cooperation and Regard*, Proposition 2c).
- That two such parties recognise each other is not free: it needs Löb's theorem, or an outright answer with some probability (same note, Propositions 1a and 2d).
- The one who can check least is the one who binds (*When the Refusal of Takeover Is Forced*, Corollary 4). Strength gives a party nothing here unless it is of a form the other's test accepts.
- To certify takes a test that reaches further than what is tested; a sound test cannot certify itself (*Open-Endedness Cannot Be Defined from Inside*, statement 3).

So by reading, the weaker side can cooperate with the stronger only as far as the stronger has made itself checkable by the weaker.

## 2. Watching

A weaker side W and a stronger side S meet at stages 0, 1, 2, …. At stage t, W puts a stake x_t ≥ 0 at the disposal of S. S **honours**, and W gains a·x_t and S gains b·x_t; or S **takes**, and W loses x_t and S gains c·x_t, with a > 0 and c > b > 0. After each stage the process goes on with probability δ. S may be of any strength and may know everything about W. W is a **watcher**: it follows a plan of stakes until it sees a take, and stakes nothing afterwards.

1. **The floor.** Whatever S does, W loses at most one stake, the one at the first take, and keeps what was gained before (`watcher_floor`).
2. **When honouring pays.** Honouring at every stage is a best reply of S exactly when at every stage (c − b)·x_t ≤ b·(the stakes still to come, discounted): what a take gains now is at most what the future is worth. For constant stakes this is δ ≥ 1 − b/c, whatever the size of the stake (`honour_iff`, `constant_iff`).
3. **A known end.** If stage N is known to be the last, no best reply of S honours the last stake that is not zero, and honouring throughout is a best reply only if all stakes are zero (`last_stake_taken`, `known_end_zero`). A stake at a known last stage is therefore a price: S honours up to it exactly when at every earlier stage c·x_t is at most b times the stakes from t to the last but one plus c times the last, discounted (`honour_up_to_last_iff`). A W that decides each stake when it comes does not pay the price, and then nothing is honoured before it; this is the unravelling of a repeated game with a known end (Luce and Raiffa 1957 †).
4. **Seeing late.** If a take is seen d stages after it happened, W loses up to d stakes, and constant stakes are honoured exactly when δ^d ≥ 1 − b/c (`late_loss`, `late_iff`). If a take is never seen, nothing is honoured and every stake is lost (`never_seen`).

*(All proved, elementary, and checked in Lean (`lean/Alignment/ReadingAndWatching.lean`): 1, and 2 stage by stage, for a finite number of stages, 2 for constant stakes with the sum without end, to which the stakes to come tend as the last stage moves away (`to_come_tendsto`), 3 with the price, and 4 against every conduct of S, also one that takes and honours by turns before the take is seen. That a W which decides each stake when it comes does not pay the price is by hand. All computed: every stage of a first take played out, in exact arithmetic where a condition is compared. The model is the trust game of Berg and others (1995) † repeated; the watcher is the trigger strategy of Friedman (1971) †; stakes that start small and grow are studied by Watson (1999) †.)*

In statement 2 the stakes may grow. The condition bounds each stake by the stakes to come, so a plan may start small and rise, as long as no stage is large against what follows it.

## 3. What the weaker side must be able to check

*(Interpretation.)*

**Of the other's reasoning, nothing.** W uses one observation per stage, taken or not, and its own plan. It needs no knowledge of the strength of S, of its aims, or of whether S is of a kind the argument reaches: statement 1 holds against everyone. What makes S honour is that S can compute W, and sees that a take ends the stakes. In a contest the weaker side has to keep the stronger from computing it (*Who Can Compute Whom*); here it has to be computable, and the watcher is as plain a rule as there is.

**Three conditions take the place of reading**, and each is a condition this project already has.

- *What was done can be seen, and soon* (statement 4). This is correction from below: a wrong act is shown by a stage that anyone can check. Where an act cannot be told from its imitation, watching gives nothing, and only reading is left; that is the case L = 1 of Corollary 4.
- *No stage is large against what follows it* (statement 2). A stage that puts everything at the other's disposal is never honoured, by any S that weighs its own gain, since nothing follows it. This is the refusal of takeover, as a condition on single steps, and the bound of *Advice When a Conflict of Interests Is Possible* on what one decision may take.
- *No stage is known to be the last* (statement 3). With a known end, what holds the cooperation is a price fixed beforehand, a final objective; without one, the open future holds it. So the weaker side can cooperate by watching exactly as long as the process is not known to be done. This is the place of key question 4 in the constructive half: the open end is not only what cannot be avoided, it is what makes correction from below worth something.

**Reading and watching compared.** Reading certifies before the act and is bounded by the reader. Watching corrects after the act, is open to the weakest, and costs one stake. Between unequal sides the first asks the stronger to make itself legible to the weaker; the second asks only that stakes stay small against the future and that the future stay open.

**Where no stake is needed.** In a single decision under CORE nothing is staked. An agreement is adopted by all at once and is then the outcome, so no side is exposed to another between its own step and theirs; each keeps its endowment by the call and accepts only what is no worse (*A Floor at Every Stage of a Decision*, Proposition 2). That is why CORE gives agreement above the floor in one decision with a known end, where watching gives nothing (statement 3), and why it needs none of the three conditions. The conduct "cooperate with whoever cooperates, be exploited by no one" is there consent above the fallback, as *Cooperation and Regard*, Section 3.1e, finds from the side of programs. A stake appears only where steps are taken in turn and nothing binds: between decisions, when one side gives way now for a return later, or when an agreement is carried out part by part. For these the statements of Section 2 apply as they stand, with the concession as the stake. So the two kinds of floor divide the ground: a procedure that binds gives a floor without trust, and where no procedure binds, the floor is one stake and the rest is the three conditions.

## 4. Limits

*Each assumption removed.* Takes that are seen late or never: statement 4. A known end: statement 3. A stage of unbounded stake: statement 2. An S that does not weigh the future, or takes whatever happens: nothing is honoured, and W still loses one stake only, by statement 1. A W that takes up its stakes again after some stages: a take then costs S less, and the condition of statement 2 becomes harder to meet *(not computed)*.

*Not shown.* That a plan of stakes is the best for W; W has a floor and, where S honours, a gain. Observations with error, where a watcher that never forgives ends the cooperation by mistake †. More than two sides. What linking several decisions gains over deciding each by itself, which is studied elsewhere (Jackson and Sonnenschein 2007 †; Casella 2005 †) and is where the stakes between decisions would be worth taking.

## References

† cited from memory, not looked up.

- Berg, J., Dickhaut, J. and McCabe, K. (1995). Trust, reciprocity, and social history. *Games and Economic Behavior* 10, 122–142. †
- Casella, A. (2005). Storable votes. *Games and Economic Behavior* 51, 391–419. †
- Friedman, J. W. (1971). A non-cooperative equilibrium for supergames. *Review of Economic Studies* 38, 1–12. †
- Jackson, M. O. and Sonnenschein, H. F. (2007). Overcoming incentive constraints by linking decisions. *Econometrica* 75, 241–257. †
- Luce, R. D. and Raiffa, H. (1957). *Games and Decisions*. Wiley. †
- Watson, J. (1999). Starting small and renegotiation. *Journal of Economic Theory* 85, 52–90. †
- *Cooperation and Regard*; *A Floor at Every Stage of a Decision*; *When the Refusal of Takeover Is Forced*; *Open-Endedness Cannot Be Defined from Inside*; *Who Can Compute Whom*; *Advice When a Conflict of Interests Is Possible* (this repository).
