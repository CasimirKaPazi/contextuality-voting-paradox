# The Vow as a Floor

*Working note for key question 8c of the alignment roadmap. The vow: do not let a belief or a goal decide whether it gets questioned. The note says how a belief comes to decide this, what keeps its hold up and what happens when that ends, how to tell a belief that carries itself from one that is supported, why every goal votes against being questioned, what becomes of the vow when it is applied to itself, and how the refusal of takeover is the same on the level of a society. The propositions are proved here and in Lean (`lean/Alignment/VowAsFloor.lean`), and computed (`scripts/takeover/vow_as_floor.py`). The steps are elementary and in part known; the models are small, and their use for the vow is a reading.*

## 1. The trap

Someone believes that all media lie except the one that says so. So they listen to that one only, and are lost. Nothing in this need be a refusal to learn. They may grant that they could be wrong. The fault is that the belief has taken over the choice of what can count against it.

A goal can do the same: pursued far enough, it leads to where nobody asks any more whether it is the right one.

What is wanted is not a better belief, nor more information. It is a way of holding beliefs and goals under which none of them closes the way back.

## 2. How a belief seals itself

Let x be the degree to which a claim is held, between 0 and 1, and let its *hold* be the log-odds of x. An observation has the chance a if the claim is true and b if it is false.

**Proposition 1.** An observation leaves the degree where it is exactly when a = b. *(Lean, `sealed_iff`.)* On average over what one may see, the degree stays where it is, so not everything one may see can confirm. *(Known; Lean, `average_kept`, `not_all_confirm`.)*

*Proof.* The new degree is xa/(xa + (1 − x)b). Its average over the observations, with their chances xa + (1 − x)b, is the sum of the xa, which is x. ∎

Take the listener. If the claim is true, the other media contradict it, since they lie. If it is false, they contradict it as well, since they do not. So a = b, and reading them would change nothing. The one trusted source asserts the claim in either case, so its reports say nothing either. The belief is *sealed*: whatever comes, it has an explanation. More exposure does not help, which is what Nguyen (2020) observes of echo chambers.

For one who reckons with all this, the degree stays as it is, and does not grow. It grows when the reports are counted as if they could have been otherwise. If the listener thinks that the source would assert a false claim with chance 0.8 only, twenty reports carry them from 0.6 to 0.99. So a belief that is always confirmed is one whose confirmations are being counted wrongly. *The question to ask of a confirmation is whether it would have come anyway.*

There is a third way, without any mistake. If asking costs something, one stops when the doubt is no longer worth the cost, and what learning can add is at most the weight of being wrong times the stakes (Section 7). From then on nothing is asked. That a correct and patient learner can stop at a false belief is known (Rothschild 1974 †).

## 3. Loosening

Who loosens a hold? If someone behind the belief chose to, some want would do the choosing, and it would either rest on something not chosen or choose itself as well, which is the circle again. So no one is assumed here who stands behind the hold and decides. What is described is what keeps a hold up, and what happens when that ends.

At each stage let a hold x become (1 − ε)x + s. Here ε is the share that *fades*, as in anything that is not kept up, and s is what *feeds* the hold. Let a mark T > 0 be given, above which the belief decides what is met.

**Proposition 2.** Let 0 < ε < 1.
1. *Not fed.* If above T nothing feeds the hold, it falls below T after finitely many stages, however small ε is. *(Lean, `sealed_opens`.)*
2. *Feeding itself.* If above T the belief adds s > 0 to its own hold at each stage, the hold falls to T if s < εT, and stays above T for ever if s ≥ εT. *(Lean, `let_go`, `held_up`.)*

*Proof.* The first is (1 − ε)ⁿ → 0. In the second the hold tends to s/ε as long as it is above T, and this lies below T exactly when s < εT. ∎

**What ends the feeding.** In the example the feeding is a miscount: reports are counted that would have come anyway. Counted as what they are, they add nothing, by Proposition 1. So once the circle is seen, s = 0 and the first case holds. The hold fades, and nobody has to let go. No new information about the media is needed for this, only a view that takes in how the reports come about. This is a step to a larger view, and that view has an outside of its own (*Agreement between Views*, Section 2). *(That seeing the circle ends the feeding is an interpretation. The proposition says what follows if it does.)*

**A share that does not depend on the belief.** What fades goes toward "I do not know". This is the ground in the sense of *A Map inside the Map*, Proposition 3, whose condition is the second case here: the share that does not depend on the belief has to be large enough for the strength with which the belief confirms itself. That share need not come from outside.

**How a supported belief stands.** With support t per stage that comes whatever one holds, the hold rests at t/ε. So where holds fade nobody is ever certain, and a well supported belief is held firmly and not absolutely.

*The assumption is ε > 0.* If nothing fades by itself, a belief that is no longer fed stays where it is. By the rule of conditioning nothing fades; some fading is right where a hold may have come about wrongly, so that past evidence counts a little less at each stage.

## 4. What comes back

**Proposition 3.** With support t that does not depend on the hold, every start leads to the same end, t/ε. *(Lean, `same_end`.)*

So a supported belief can lapse altogether, and it comes back. One that carries itself does not, if what is met below the mark speaks against it. In the simulation the claims start with a hold of 4, and ε = 0.05 is too small to undo the second by itself:

| Claim | rests at | after lapsing once to 0 |
|---|---|---|
| true, supported whatever one holds | 4.0 | 4.0 |
| false, feeds itself above the mark 2 | 4.0 | −4.0 |

**At rest the two look exactly alike.** They are held equally firmly, and each is confirmed at every stage. What tells them apart is what happens after the hold has lapsed once. This takes no information that was not available before.

Three conditions and one exception.

- *It has to be lived.* What one meets has to follow the looser hold. A hold that is looser in words only, while the one source is still the only one heard, has not lapsed.
- *Something below the mark has to be independent.* If all that can be met has been arranged, a false belief comes back as well. Here the test fails, and others are needed.
- *Once can be enough.* A steady share has to exceed s/T, while a hold that lapses once in full is below the mark at once.
- *Not coming back does not mean false.* Trust between two people carries itself too, and lost trust need not return though it was deserved. The test shows that a belief was carrying itself. What to do about it is a further question.

## 5. Goals

Belief and goal are not two things here. A goal is a model as well, of how the world should be, and where world and model differ it changes the world and not the model. So a goal held fast is a belief that makes itself true as far as it can. It seals itself by acting, where a belief does so by explaining.

In its simplest form a goal U judges acts, and the act chosen under a goal is one that is best by it.

**Proposition 4.** By the measure of U, acting on U is at least as good as acting on any other goal. *(One line; Lean, `goal_keeps_itself`.)*

So if the question "shall U be given up?" is put to U, the answer is never yes, whatever U is. If questioning costs anything, U is against that as well. *Every* goal enforces itself in this sense, a good one no less than a bad one, and its own approval says nothing about it. This is the known tendency of agents to preserve their goals (Omohundro 2008 †), read as a reason why a goal is no judge of itself.

It follows that the vow cannot be one more goal, weighed by the goal one has: it would lose. It concerns who is asked. What can be put to the goal is how much the vow costs by its measure. An agent that gives the weight e to something else than its goal, and does what is best by the mixture, loses at most e/(1 − e) times the stakes *(Lean, `room_costs`)*. For a goal this weight is the share that does not depend on it. It is enough for questioning to be done, and it does not say what will replace the goal.

## 6. The vow applied to itself

To whom is the vow addressed? "Do not let a belief decide" sounds like an order to someone who stands behind the beliefs, and Section 3 assumes no such one. The vow is then itself one of the things that act on a view: something heard, that can make a circle visible. Whether it does is not decided by anyone either. *(Interpretation.)*

Is the vow a belief that seals itself? By its own words it must not decide whether it is questioned. So it has to be held loosely as well. Does it then dissolve?

Let the vow have the strength v₀ between 0 and 1. Read the vow as something that acts on every hold, itself included: at each stage every hold loses the share that is the vow's present strength, v_{n+1} = v_n(1 − v_n).

**Proposition 5.**
1. The vow never ends, v_n > 0, and it fades: v_n ≤ 1/(n + 1). *(Lean, `own_rule_pos`, `own_rule_le`.)*
2. What is left of a sealed hold is in proportion to what is left of the vow, x_n/x₀ = v_n/v₀. So it goes to 0, and every sealed belief is opened. *(Lean, `loosened_by_own_rule`, `own_rule_opens`.)*

*Proof.* Both are multiplied by 1 − v_n at each stage. The bound is by induction. ∎

So the vow can be applied to itself and still does its work. That is not so for every way of fading. If the strength falls by a tenth at each stage, starting from 0.3, a sealed hold keeps 4 per cent of its strength for ever, and one that was strong enough stays sealed. The exact condition is that the strengths add up without bound (†), and the vow's own rule meets it.

*The limit.* Against a belief that feeds itself, a fading vow is in the end too weak, since ε > s/T fails from some stage on. It has to do its work early or be met again. This is the exact sense here in which a vow is *renewed* and not possessed.

## 7. What evidence alone can say

This section holds the statements on states of belief that change by evidence only, and says what they leave out. Let a state be a lottery over finitely many answers.

**Proposition 6.** A commitment about one's state is kept under all evidence (with positive likelihoods) exactly when it depends only on which answers are possible. *(Lean, `kept_iff`, from `reach_iff`.)* Every answer can still become as likely as one wants exactly when none is ruled out. *(Lean, `open_iff`.)*

- *Ruling nothing out is necessary and not enough.* An answer with weight 0 never returns. But the listener of Section 1 may grant one per cent to being wrong and stay where they are, since the evidence that could raise it never comes, or counts for nothing when it does.
- *Naming no content does not mark the vow either.* "Be certain of something, whatever it is" names none and is its opposite. *(Commitments that treat all answers alike depend only on how many are possible; Lean, `alike_card`.)*
- *The value of learning fades.* Free evidence is never expected to harm one who updates correctly while nobody else reacts (Savage 1954 †, Good 1967 †; Lean, `learning_gains`). What it can add is at most the weight of being wrong times the stakes *(Lean, `gain_pos_iff`, `gain_le`)*. So the interest in being corrected goes as certainty comes, as is known for agents built to be uncertain about their goal (Soares and others 2015).
- *Staying open can lose.* If at each stage a wrong state is repaired with chance r and a right one lost with chance f, where 0 < r + f ≤ 1, staying open is better at every later stage exactly when r/f exceeds the odds of being right already. *(Lean, `open_better_iff`.)* Among those who mislead more than they correct, someone rightly confident does better not to listen for a time. The vow permits this. It asks that the belief in question should not be what decides it, and that the way back stays.

## 8. Takeover: the same on the level of a society

An entity that dominates can enforce its belief or its goal against every resistance. Nobody is left who could give it a reason to question it. The maximiser of paperclips (Bostrom 2014 †) is this case: a goal that votes for itself (Proposition 4), with the power to make everything follow.

*The model.* Let x be the belief or goal of one participant, or of a bloc that acts as one, and let what comes about be wF(x) + (1 − w)g. Here w is its share in what comes about, and g is the part that does not depend on x, which is what the others contribute out of themselves. Let a change of x be confirmed by F up to c-fold (*A Map inside the Map*, Section 2).

**Proposition 7.** If wc < 1, at most one x is right about its own effect, whatever the others contribute. For c > 1 this means w < 1/c. For w ≥ 1/c there can be three, and the start decides which is reached. *(This is Proposition 3 there, with ε = 1 − w; Lean, `grounded_one` and `clip_three` in `lean/Loops/MapInsideMap.lean`.)*

A takeover is w = 1: the share that does not depend on the ruler is gone. So the refusal of takeover keeps on the collective level what loosening keeps in one agent, and the strength with which a belief confirms itself sets a bound on the power it may have. If it confirms itself twofold, nobody who holds it may decide half or more of what comes about.

Three remarks.

- *What counts is independence and not number.* If the others come to believe what the ruler spreads, their part follows x as well, and w is in effect larger than the formal share. A society in which all share one self-confirming belief is in the same position without any ruler. So the refusal of takeover is necessary for this and not sufficient.
- *The world still resists.* Whoever dominates can still be contradicted by what cannot be commanded, and a goal is contradicted wherever the world does not follow it. But a goal takes this as something left to be done and not as something about itself. After a takeover the only thing left that could question the goal is the ruler's own loosening, and the goal is against that.
- *Whom the reason reaches.* The ruler too, however well-meaning, loses with the others' independence what could show it that it is wrong. This is the third of the reasons in the alignment roadmap (Section 3, "Whom the argument reaches"), in the form of a bound. It reaches those who care whether they are wrong.

## 9. Reading

*Interpretation.*

- **Being right about everything one meets is what the trap looks like from inside.** So the absence of contradiction is no reason to hold more tightly. The sign to watch for is that a belief or a goal has begun to choose what is met.
- **Correction is first of all a matter of the hold.** Information helps one who can still be moved. A hold that has been seen as feeding itself loosens, also without knowing what is true instead.
- **Nobody follows a pull, and nobody resists it.** To say that one feels the pull of a goal and does not let it decide puts a second one behind the pull. What can change is the pull, when what feeds it is seen.
- **It is a floor.** It does not say what to believe or to want. It is kept at each step and has no end. It cannot be derived from the goal one has, and by Proposition 5 it does not need to be exempt from itself.
- **For an AI system** it says that approval by its own goal is no evidence for the goal, and that a goal under which questioning the goal looks useless or harmful is the case the vow is for. Being correctable by others is the outer half, needed where everything the agent can meet, or what could show it the circle, has been captured.

## 10. What is not shown

- *How to notice that a belief is choosing what is met.* Proposition 1 gives a question to ask, and Section 4 something to look at. That an agent can answer or see these reliably is not shown, and the faculty that would do it may be the one affected.
- *That holds fade,* and how fast. For a belief that goes on feeding itself the share has to exceed s/T, and s and T are not known from inside.
- *That seeing the circle ends the feeding.* Where the feeding is a miscount this is plausible. Not everything that carries itself rests on one.
- *What a loosened goal is replaced by* is not said here. What can count as evidence about a goal is the subject of *What Counts as Evidence about a Goal* (`evidence-about-a-goal.md`).
- *Beliefs that carry themselves and are worth having,* such as trust. The vow asks that they can lapse, and not that they do.
- *How independent the others are.* The share 1 − w of Section 8 is given there, and for a society it would have to be found.
- *Several whose holds loosen together,* or one among others who hold. For claims that cannot all be true this is *How Much Has to Be Let Go*.

## References

† cited from memory. For the others an abstract or an extract was read.

- Bostrom, N. (2014). *Superintelligence*. Oxford University Press. †
- Good, I. J. (1967). On the principle of total evidence. *British Journal for the Philosophy of Science* 17, 319–321. †
- Nguyen, C. T. (2020). Echo chambers and epistemic bubbles. *Episteme* 17, 141–161.
- Omohundro, S. M. (2008). The basic AI drives. In *Artificial General Intelligence 2008*, IOS Press, 483–492. †
- Rothschild, M. (1974). A two-armed bandit theory of market pricing. *Journal of Economic Theory* 9, 185–202. †
- Savage, L. J. (1954). *The Foundations of Statistics*. Wiley. †
- Soares, N., Fallenstein, B., Yudkowsky, E. and Armstrong, S. (2015). Corrigibility. AAAI Workshop on AI and Ethics.
- *Agreement between Views* (`../loops/agreement-between-views.md`); *A Map inside the Map* (`../loops/a-map-inside-the-map.md`); *How Much Has to Be Let Go*; *When the Refusal of Takeover Is Forced*.
