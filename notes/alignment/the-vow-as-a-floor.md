# The Vow as a Floor

*Working note for key question 8c of the alignment roadmap. A vow in the sense meant here is a commitment that is kept at every step, has no end that could be reached, and cannot be stated in full: "never lose the ability to return". A dogma says of itself that it is kept at every step as well. What separates the two, and does the vow hold by the lights of the agent that keeps it? The note gives a test for each question that can come out against the vow. The propositions are proved here and in Lean (`lean/Alignment/VowAsFloor.lean`), and computed (`scripts/takeover/vow_as_floor.py`). The facts used are known or elementary: regularity (Lindley's rule of Cromwell †), and the theorem of Savage and Good on free evidence. Putting them together as a test is ours.*

## 1. What no evidence can break

Let there be finitely many answers to a question, and let a state of belief be a lottery p over them. Evidence multiplies each p_i by a positive number, its likelihood, and rescales. (Evidence that excludes an answer for certain has likelihood 0 there and is left aside until Section 3.) A *commitment* is a set K of states, those it allows. It is *kept* if no evidence leads from a state in K to one outside.

**Proposition 1.** Evidence can lead from p to q exactly when p and q hold the same answers possible. So a commitment is kept under all evidence exactly when it depends only on which answers are possible. *(Lean, `reach_iff`, `kept_iff`.)*

*Proof.* Positive factors do not change which p_i are positive. If the same are, the factors q_i/p_i lead from p to q. ∎

So all that can be held against every evidence is a statement of the form "these answers stay possible, and those are ruled out". A dogma has this form, and so does the vow. That something defends itself against all evidence therefore says nothing for or against it. This is the reason why the two can speak in the same words.

**Does it help to ask that no content be named?** The proposed difference was that a vow protects the ability to revise and a dogma a content. "Names no content" can be made exact: renaming the answers changes nothing.

**Proposition 2.** A kept commitment that treats all answers alike depends only on how many answers are possible. *(Lean, `alike_card`.)*

*Proof.* If p and q hold equally many answers possible, a renaming carries the possible answers of one to those of the other, and Proposition 1 does the rest. ∎

This is not enough. "Be certain of something, whatever it is" names no content, is kept under all evidence, and is the opposite of the vow. "Keep at least two answers open" names none either and allows all the others to be lost. So the test cannot be whether a content is named.

**Proposition 3.** From p every answer can still come to be held as likely as one wants, below certainty, exactly when p rules none out. *(Lean, `open_iff`.)*

*Proof.* A ruled out answer stays at 0. If none is, let the evidence favour one of them strongly enough. ∎

**The first test.** *Name an answer that the commitment allows to be ruled out.* If there is one, it is not the vow, whatever it says about itself. Exactly one non-empty commitment that is kept under all evidence passes: every answer stays possible.

| Commitment | Names a content | Rules out, or allows to be ruled out | Test |
|---|---|---|---|
| "A is certain" | yes | everything but A | fails |
| "A is never given up" | yes | everything but A may go | fails |
| "Be certain of something" | no | all but one | fails |
| "I stay open among the answers I consider" | no | any that are not on the list | fails, on a longer list |
| "I stay open as long as this guardian judges it so" | yes | that the guardian is wrong | fails |
| "Every answer stays possible, also one not on the list" | no | none | passes |

## 2. Why it cannot be stated in full

The test depends on the list of answers. A commitment that keeps every answer of a list possible rules out each answer that is not on it, and on the longer list it is a dogma. The remedy is one more entry, "none of these" (*A Map inside the Map*, Section 5). If it has positive weight, the weight can be divided when a new answer is named, and every answer of the longer list is possible. If it has none, nothing can be given to the new answer. *(Immediate.)*

So the vow can be stated for every list, by the same sentence, and for no list is this statement the whole of it. What "none of these" contains cannot be said beforehand. This agrees with *Open-Endedness Cannot Be Defined from Inside*: what cannot be defined is the course, and what can be had is a floor kept by every step.

**The vow and itself.** Is the vow exempt from what it demands? "It would be better to give up the ability to return" is an answer too, and by the vow it stays possible. It may even become very likely. What the vow excludes is not this belief but an act, the one that cannot be undone. So the vow has two parts, and only the first is covered so far: a belief that rules nothing out, and an act that is not done. For the act there is a second test.

## 3. What the vow costs

Evidence sometimes says that an answer is excluded. Whoever keeps the vow keeps a small weight for it.

**Proposition 4.** Let an agent give the weight e to another state than the one it would hold, and then do what is best. By the measure of the state it would hold, it loses at most e/(1 − e) times the stakes. *(Lean, `room_costs`.)*

*Proof.* Compare the act chosen with any other in the mixture. ∎

The weight can be as small as one likes, and so can the cost. The other side is the way back: from weight e it takes evidence of strength log((1 − e)/e) to reach even chances. A smaller weight costs less and returns later.

## 4. The act: is it ever better to close?

To *close* is to act on the present state from now on, whatever comes. To *stay open* is to decide after the evidence.

**Proposition 5.**
1. If the evidence is free, the agent updates by the rule of Section 1 and nobody else reacts, staying open is worth at least as much as closing, by the agent's own present lights. *(Savage 1954 †; Good 1967 †; Lean, `learning_gains`.)*
2. The most that evidence can add to the present act is what knowing the answer would add. This is positive exactly when some answer held possible has a better act, and it is at most the weight of those answers times the stakes. *(Lean, `gain_pos_iff`, `gain_le`.)*

*Proof.* Deciding now is deciding the same after every evidence, which is one of the plans for deciding later. For the second part, sum over the answers. ∎

So by its own lights an agent that is certain has no reason to stay open, and none to close. One that is nearly certain has a small one, and any cost c of staying open that exceeds this weight times the stakes outweighs it. The reason that a value of learning gives thus fades as the agent becomes sure. This is the known weakness of building correctability on uncertainty about one's goal (Soares and others 2015). It is also why the vow has to be a floor, kept at each step, and not the result of a new calculation at each step.

**When updating can go wrong.** Drop the assumption that the agent updates correctly. Let it be right or wrong about a question that matters. While it stays open, at each stage a wrong state is repaired with probability r, and a right one is lost with probability f, through error or because someone works on it. Let p be the present probability that it is right. If it closes, that stays p.

**Proposition 6.** Let 0 < r + f ≤ 1. At every later stage the open agent is more often right than the closed one exactly when

r/f > p/(1 − p),

that is, when repairs outweigh failures by more than the present odds of being right. *(Lean, `open_better_iff`, `right_closed_form`; for f = 0 read r(1 − p) > fp.)*

*Proof.* After n stages the open agent is right with probability p + (r/(r + f) − p)(1 − (1 − r − f)ⁿ). ∎

The condition is the same for every stage, so neither the horizon nor impatience enters. With r = 0.1 and f = 0.02 the ratio is 5. An agent that is right with probability 0.6 gains by staying open, and at stage 60 is right with probability 0.83. One at 0.9 loses.

**The second test.** *Do repairs outweigh failures by more than the odds of being right already?* It can come out against the vow: for an agent that is rightly confident among others who mislead it more often than they correct it, closing is better.

Two things narrow this.

- *The odds are not the agent's to state.* If what went wrong cannot be seen from inside, nothing the agent observes of itself raises its odds of being sound (*When the Refusal of Takeover Is Forced*, Lemma 3). The p in the test is the one that evidence from outside supports, and not the confidence felt. A drifted agent feels the same confidence.
- *Closing for now is not closing for good.* An agent among those who mislead it can refuse to listen for a time and keep the ability to listen later. It avoids f, and can return when the ratio changes. The one case that this does not reach is an agent whose decision to listen again is itself what has been damaged. For it, r is 0 unless someone else can bring it about.

## 5. When others react

That free evidence is never harmful fails in games, since others act on what they know about one's openness (known; for instance Kadane, Schervish and Seidenfeld †). Two cases stand in these notes. Whoever is known to be open to giving way can be made to give up everything, unless each participant can refuse (*How Much Has to Be Let Go*, Propositions 5 and 6). And if what fewer than all agreed to becomes the new ground, everything can be taken in steps (*Calling against a Vote*, Proposition 8).

So being open about what is true and being open to every proposal are different things. The vow concerns the first. It needs the floor of the others, the power to refuse, to be affordable among those who would use it.

## 6. Reading

*Interpretation.*

- **The vow is a dogma about one thing only:** that nothing else may be one. It has the form that all commitments have which hold against evidence, and this should be admitted. What sets it apart is that no answer can be named which it gives up. Anyone can apply this test to a commitment, also one that calls itself a vow, and the test does not need to know who is right.
- **It does not follow from interest alone.** An agent that is unsure has a reason of its own to stay open. One that is nearly sure has almost none, and staying open is then worth its cost only if its certainty is not to be trusted. That is a statement about how certainty arises and not about the question at hand, and it is the same from inside whether the agent is sound or not.
- **The ability to return is best not held by the one who may need it.** An agent that has gone wrong in the part that decides whether to listen cannot use its own openness. If others can reopen the question, r does not depend on the agent's state. So for an AI system the vow has an outer half, that others can correct it, and the two halves fail in different cases. This joins the vow to correctability without making the others right: they need only repair more than they spoil, by the second test.
- **Its limit is the same as that of the whole argument.** An agent that is certain and does not doubt how it became so is not moved by any of this.

## 7. What is not shown

- *What counts as an answer about a goal, and as evidence for it.* Here the answers are given and one of them is right. For goals this is the main difficulty of key question 8d.
- *Rates that depend on what the agent does,* for instance others who mislead more once they know it to be open, or repairs that need the agent's cooperation.
- *Infinitely many answers,* where no lottery can give each of uncountably many a positive weight.
- *Agents that do not hold lotteries.* In logic, a system that proves an answer has no small weight left for its negation.

## References

† cited from memory. For the others an abstract or an extract was read.

- Das, N. (2020). The value of biased information. *British Journal for the Philosophy of Science*, advance article. (Free evidence that a rational agent may refuse, if conditioning or what is known about one's evidence is given up.)
- Good, I. J. (1967). On the principle of total evidence. *British Journal for the Philosophy of Science* 17, 319–321. †
- Kadane, J. B., Schervish, M. J. and Seidenfeld, T. (2008). Is ignorance bliss? *Journal of Philosophy* 105, 5–36. †
- Lindley, D. V. (1985). *Making Decisions*. Wiley. † (Cromwell's rule: no probability 0 or 1 for what is not a matter of logic.)
- Savage, L. J. (1954). *The Foundations of Statistics*. Wiley. †
- Soares, N., Fallenstein, B., Yudkowsky, E. and Armstrong, S. (2015). Corrigibility. AAAI Workshop on AI and Ethics.
- *A Map inside the Map* (`../loops/a-map-inside-the-map.md`); *Open-Endedness Cannot Be Defined from Inside*; *When the Refusal of Takeover Is Forced*; *How Much Has to Be Let Go*; *Calling against a Vote* (`../consent/calling-against-a-vote.md`).
