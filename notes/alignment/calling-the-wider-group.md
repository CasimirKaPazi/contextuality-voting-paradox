# Calling the Wider Group

*Working note, continuing* Rules and Exceptions. *There a wider context has to be able to correct a smaller one, and should do so rarely. When does it step in? The answer examined here: a matter stays with the smaller group by default, and any part can call upon the larger group. A conflict that is not resolved where it arises is passed up. The propositions are short, proved here and in Lean (`lean/Alignment/CallingTheWiderGroup.lean`). Section 4 is interpretation.*

## 1. No list of competences

One could try to fix beforehand which level is responsible for what. Let the levels be numbered, and let level k follow a case n_k steps in thought before acting, with n_k growing beyond every bound.

**Proposition 1.** For every computable assignment of cases to levels there is a case in which the level assigned does harm, though all levels from some point on do none. *(Lean, `no_competence`.)*

*Proof.* The assignment together with the levels is one rule. By *Rules and Exceptions*, Proposition 1, there is a case in which it does harm and the other choice would not, and by Proposition 4 there all levels from some point on do none. ∎

So the level that a case needs shows only while the case is being dealt with. A list of competences can serve as a first guess, and somebody has to be able to say that it does not fit.

## 2. Settling below, with the right to call

A smaller group settles a matter, and x_i is what the settlement is worth to participant i. If the wider group decides instead, i has w_i. The settlement *stands* if nobody in the wider group has more from calling, that is, if x_i ≥ w_i for all i, members or not. Otherwise the wider group decides.

**Proposition 2.**
1. Everyone ends with at least w_i, whatever the smaller group settles. *(Lean, `result_floor`.)*
2. If the wider group's decision cannot be improved on for some without loss for others, a settlement that stands gives everyone exactly what the wider group would have given them. *(Lean, `stands_eq`.)*
3. The same floor holds through any number of levels, and a level put in below takes nothing from anyone. *(Lean, `climb_floor`, `climb_step`.)*

*Proof.* 1. If the settlement stands, x_i ≥ w_i, and if not, i has w_i. 2. If someone had more than w_i while nobody had less, the wider decision could be improved on. 3. Apply 1 level by level, from the widest down. ∎

If the wider group decides by CORE's one-shot variant, w_i is at least the endowment e_i of the whole, since everyone there can refuse. So the smaller group may go ahead, and nobody ends below what they would be sure of if all had met. The wider group need not meet for this. It is enough that it can be called.

**This removes the dilemma of settling early.** In *Consent across Levels of Delegation*, Section 5a, two groups of two each settle on something good for themselves and bad for the others. A member holds 1/4 if both wait and 3/20 if both settle. With the right to call, those outside have less than 1/4 from the settlements and call them up.

**Who may call.** The right has to reach beyond the members of the smaller group. If only one of the two groups settles, its members hold 2/5 and have no reason to call, and the two outside hold 0. *(Lean, `insiders_only`, with these numbers.)* So "each part can call" has to be read from the wider group: whoever is a part of it can call it, also against a group they are not in. For someone whom no existing group includes, the group has to be widened first (CORE paper, Section 8.4).

## 3. What has to be noticed

**Proposition 3.** If one member has seen that a choice does harm, a group that takes this up avoids it, provided the other choice does none. What no member has seen, the group does not see either. *(Lean, `called` and `uncalled`, in the model of* Rules and Exceptions*: the choice is to act, and seeing is following the case far enough.)*

*Proof.* The group has thought as far as the member who has thought furthest (*Rules and Exceptions*, Proposition 5). ∎

One who notices is enough, and they need not know the solution. They only pass the conflict on. The wider group does not have to watch everything. It hears what could not be settled below, and its thought goes there. The price is the second half: a harm that nobody notices, or that those who notice cannot voice, stays where it is.

## 4. Reading

*(Interpretation.)*

- *Neither level rules the other.* The smaller one decides without asking, and the larger one does not step in by itself. A larger group that takes up matters nobody has called up is the takeover from above of the earlier note. A smaller one that keeps a matter from being called up is the takeover from below. It leaves those affected without anyone to turn to.
- *What is done meanwhile.* Between the call and the decision something is done as well. If the settlement stands until then, those who gain by it gain by delay. If it is suspended, whoever is served by nothing happening gains. Neither is neutral, and which is better depends on the case. The doctor acts, and the call comes afterwards.
- *Calling as a means of pressure.* Someone may call where little is at stake for them, to obstruct. Under CORE they cannot keep things as they are, since the wider process also ends in something. But they can expect more from the wider group than from the smaller one, for instance when their view is rare below and common above. The propositions do not separate this from a justified call. They say only what it can lead to, which is the wider group's decision.
- *Not calling is not consent.* Someone may not call because they do not know, do not dare, or cannot. This is the difficulty of a yes given under pressure (*What Counts as Evidence about a Goal*).
- *No highest level.* Proposition 2 takes a widest group for each case, the one where it ends this time. Everyone in it has the floor of that group. Those outside it have nothing yet, and can call the next.
- *Inside one mind.* Something similar is familiar from oneself. Most of what conflicts in a person is settled without attention, and what cannot be settled comes to mind and stays there until all of one's thought is on it. Theories of cognition have this form: in Soar an impasse at one level opens a level in which it is worked on (Laird, Newell and Rosenbloom 1987 †), and in the global workspace theory what matters is made available to the whole (Baars 1988 †). For the single person, consciousness is then the widest level there is. For the groups the person is part of, it is one part that can call.

## 5. What is not shown

- *That people judge well when to call.* In Proposition 2 everyone knows what calling would bring them. Someone who expects too little does not call, and ends below what they could have had.
- *What calling costs.* If a call costs its caller c, harms smaller than c to each are not called up, even where many suffer them. Many small harms then remain that would weigh much together. Sharing the cost among callers would help, and is not examined.
- *Floors are expectations.* Under CORE the endowment is what a draw is worth beforehand and not what one gets.
- *That the case ends.* How many levels a case needs cannot be known beforehand, by Proposition 1.
- *Those who cannot call.* Someone has to call for them (CORE paper, Section 14).

## 6. Related work

The European Union's principle of subsidiarity gives a matter to the lower level unless the higher one can do it better. In economics the question is usually which level to choose, by weighing effects on others against differences between places (Oates 1972 †; Inman and Rubinfeld, of which an extract was read). There somebody assigns the levels beforehand. Here the matter moves when someone affected calls. In one short search no model of this kind was found, which says little.

## References

† cited from memory.

- Baars, B. J. (1988). *A Cognitive Theory of Consciousness*. Cambridge University Press. †
- Inman, R. P. and Rubinfeld, D. L. Economics of federalism.
- Laird, J. E., Newell, A. and Rosenbloom, P. S. (1987). Soar: an architecture for general intelligence. *Artificial Intelligence* 33. †
- Oates, W. E. (1972). *Fiscal Federalism*. †
- *Rules and Exceptions* (`rules-and-exceptions.md`); *What Counts as Evidence about a Goal* (`evidence-about-a-goal.md`); *Consent across Levels of Delegation* (`../consent/consent-across-levels.md`); the CORE paper (`../../papers/CORE.md`).
