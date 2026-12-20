# Numbers on Loops: Loss, Price and Translations

*Working note for key question K5 of the roadmap. For a loop of contexts it works out the numbers that* Agreement between Views *asks for: what it costs to force the views into one whole (the loss), what it costs to keep them and tell the turns apart (the price), which states with amplitudes rest, and when one loop can be read as another (translations). Propositions are numbered through the note. They are proved here unless marked; the steps named are checked in Lean (`lean/Loops/LoopMeasures.lean`, `LossAsPrice.lean`, `Translations.lean`) and computed in `scripts/contextuality/` (`loop_measures.py`, `loop_prices.py`, `translations.py`). Readings are marked. The frame, and what the numbers are for, is in* Agreement between Views; *surfaces in place of loops are in* More than Loops.

## 1. Three numbers: the loss, the price and the resting states

*(Tests 2, 3 and 8 of* Agreement between Views, *for finite loops. Proved here unless marked; the steps named are checked in Lean, `lean/Loops/LoopMeasures.lean`; computed in `scripts/contextuality/loop_measures.py`.)*

**The loss.** Take a loop of n contexts on finite value sets and a model e of it, a distribution e_C for every context, agreeing on shared variables. A whole is a distribution p over global assignments, with marginals p_C. The *loss* of e is the least mean, over the contexts, of the divergence of e_C from p_C, in bits. It is the uniform relative entropy of contextuality of Grudka and others (2014).

**Proposition 1.** Let φ be the non-contextual fraction of e. Then

loss(e) ≤ (1 − φ) · log (n / (n − 1)),

and the loss reaches log (n / (n − 1)) exactly when φ = 0.

*Proof.* *Every model stays within the bound.* Cut the loop at one context C. What is left is a line, and on a line there is a law of assignments that shows e on every context other than C (*Runs, Models and Grounds of a Loop*, Section 4). Let p be the average of these laws over the n places to cut. In every context p_C is at least (n − 1)/n times e_C, so each divergence is at most log (n/(n − 1)) *(Lean, `div_le`; the law on the cut loop and the whole p are built in `cut_law`, `loss_le`, on `LoopModels.line_law`)*. *With the fraction.* Write e as φ times a model with a whole plus 1 − φ times a model e′. Mix the whole of the first with the p just built for e′. Divergence is convex in both arguments together, so the bound follows. *If φ = 0.* Then every global assignment misses the support of e in at least one context, so the probabilities that p gives to the supports add up to at most n − 1. A distribution carried by a set of probability q under p_C has divergence at least log (1/q), and the mean of these is least when all q are (n − 1)/n *(Lean, `div_ge`, `loss_ge`, and `loss_ge_loop`, in which the count that every assignment misses a context is proved from φ = 0, `miss_of_fraction_zero`; the whole is taken to be positive where e is, the divergence being infinite otherwise)*. If φ > 0 the first part gives less. ∎ *(Lean, `loss_le_fraction`: for every part of the model that comes from a whole, of weight φ, some whole has divergence at most (1 − φ) log (n/(n − 1)) in every context, by the convexity of the divergence in both arguments, `logsum2`, `div_add_le`; and `loss_reaches_iff`: the bound log (n/(n − 1)) is reached exactly when no part of the model comes from a whole. That the largest such weight is attained is not in Lean, and the wholes are taken positive where the model is.)*

For two values and one reversed context the value log (n/(n − 1)) is in Grudka and others (2014, Appendix D), with the observation that it tends to zero as n grows. The argument above is for any number of values and any model.

The four numbers asked for, for a loop of one-to-one steps that closes after k ≥ 2 turns, with uniform lotteries:

| | Liar on three sentences | three steps that close after k turns | n contexts, k turns |
|---|---|---|---|
| log k | 1 | log k | log k |
| loss per context | log 3/2 = 0.585 | 0.585 | log n/(n − 1) |
| non-contextual fraction | 0 | 0 | 0 |
| quadratic loss per context | 1/9 | 2/(9k) | 2/(n²k) |

*(The quadratic loss is the sum of squared differences in a context. The loops of the table are single orbits; in general the last row has the number of values in place of k, Section 2, Proposition 7.)*

None of them is log k. The loss does not depend on k at all, and it agrees with the non-contextual fraction on the two ends, no loss and full loss, and is smaller than in proportion between them: with three sentences, each the opposite of the next with probability 0.9, it is 0.216 and the bound 0.410. So the loss counts contexts: one of n has to be given up, and it does not matter which. Section 2 makes this precise. Log k counts turns.

**Adding coordinates gives the nearest whole.** Soften the views, so that each context gives the pairs it forbids a small chance ε, and add the log-coordinates (*Agreement between Views*, Section 3). An assignment that misses j contexts then has a weight proportional to ε^j, up to factors that tend to one. As ε goes to zero the sum is spread evenly over the assignments that miss exactly one context, and this is a whole with the least loss. So the two ways of combining of that section meet here: the whole that always exists is the best one when the views cannot be kept. *(For loops of one-to-one steps with uniform lotteries.)*

**The majority cycle.** On the line the cycle has no model, so it has no loss either. (With lotteries that add up only over finitely many pieces it has both, and the loss is the usual one; *Where the Fixed Point Goes*, Section 5b.) On m places its three steps close after k = m/gcd(3, m) turns: for m = 3 there is a whole, and for every m that 3 does not divide the loss is log 3/2, whatever m. The cycle has another reading, which is closer to voting. Let the three views be "a above b", "b above c" and "c above a", each certain, and let a whole be a distribution over rankings, which is an electorate.

**Proposition 2.** The electorate nearest to a certain majority cycle is the Condorcet electorate: one third each of abc, bca and cab, and no other. Each of the three statements then holds for two thirds of the voters, and the loss is log 3/2 per statement.

*Proof.* A ranking satisfies at most two of the three statements. So the shares of voters who agree with them add up to at most 2, and the mean of log (1/share) is least when each is 2/3 *(Lean, `loss_ge`)*. This needs an electorate of rankings that satisfy two of them, which are abc, bca and cab, and shares of 2/3 for all three statements make their weights equal. ∎ *(Lean, `prop2_condorcet`: for an electorate of the six rankings in which each of the three statements has a positive share, the sum of log (1/share) is at least 3 log (3/2), with equality exactly for one third each of abc, bca and cab.)*

So the profile that shows the paradox is also the best that any electorate can do for it. The majority relation says with certainty what its electorate says with two thirds, and log 3/2 is the certainty it adds. This is "a claim to more certainty than the distribution holds" of *Agreement between Views*, Section 3, with a number. *(The last sentence is a reading.)*

**The price.** *Agreement between Views*, Section 7, proposed that for a motion with orbits of size k three prices are log k.

**Proposition 3.** Let a motion act on a finite set so that every orbit has k points.
(a) A certain position has divergence log k from the average over its orbit, and a lottery p on one orbit has log k minus the entropy of p.
(b) Every lottery that the motion leaves in place has entropy at least log k, with equality exactly for the uniform lottery on one orbit.
(c) A machine that gives out the positions of an orbit in turn has at least k states, and k suffice.

*Proof.* (a) is a computation *(Lean, `div_uniform`)*. (b) A lottery left in place gives all points of an orbit the same weight, so it is a mixture of uniform lotteries on orbits, and its entropy is log k plus the entropy of the mixture. *(Lean, `entropy_ge`, for the inequality.)* (c) Different positions need different states. ∎

So the three currencies agree, and the divergence in (a) is the asymmetry of Section 3 there. For the Liar this is one bit, and for a dictator among n voters, with random dictatorship as the resting lottery, log n. If the orbits differ in size, the price belongs to an orbit and not to the motion: it is zero at a point left in place, and one counter that serves orbits of two and three points needs six states.

**Two different prices.** Forcing the views into one whole costs at most log n/(n − 1) per context, never more than a bit. Keeping them all exact and telling the turns apart costs log k and has no bound. The first is paid by changing the views and the second by adding to them. These are the two payments of *Agreement between Views*, Section 2, with amounts. *(The last sentence is a reading.)*

**Resting states.** With amplitudes in place of chances, let the turn act on the amplitudes over m places.

**Proposition 4.** (a) Up to a factor, exactly m states are only multiplied by a number: the waves with the value λ^x at the place x, one for each λ with λ^m = 1. (b) On the line the shift multiplies no state by a phase. *(Lean: `circle_states`, `circle_state_exists`, `line_states`.)*

*Proof.* If a step multiplies the amplitudes by λ, they are λ^x times the amplitude at 0. Going once around gives λ^m = 1. On the line all places have the same size of amplitude, so the squares have no finite total unless all vanish. ∎

Does the reduction mod m carry resting states to resting states? Not downwards: on the line there are none to carry. Upwards a resting state on the circle becomes a wave on the line that the shift still only multiplies *(Lean, `pull_back`)*, and it is no longer a state, since its total is infinite. The Liar has two resting states, the constant and the alternating one, and the staircase has none. So resting states tell the two apart, as test 3 of that note asked, and a translation "each into the other" that had to preserve them does not exist.

## 2. The loss as a price

*(Proved here unless marked; the steps named are checked in Lean, `lean/Loops/LossAsPrice.lean`; computed in `scripts/contextuality/loop_prices.py`. Logarithms are natural in this section, and the unit is the nat, 1.44 bits.)*

Section 1 gives the loss as a mean over the contexts. Added up over the n contexts of a loop without any common part it is n log (n/(n − 1)): 1.216 for three contexts, 1.116 for five, and it falls to 1 as the loop grows. This section says what the one unit is, how the loss behaves when turns are added and when loops are combined, and what the other numbers of the table count.

**One nat for one context.** A whole for such a loop gives up context C with some probability t_C, and these add up to at least 1, since every assignment misses a context. The divergence in C is at least log (1/(1 − t_C)), which is t_C for small t_C and more than t_C always. So the total is more than 1 for every loop, and it approaches 1 when the one miss is spread over many contexts. The nat is the unit in which a small chance of a miss costs exactly that chance. In the same way, if every assignment misses at least m of n contexts, the total loss is at least n log (n/(n − m)), which is more than m; for m Liars side by side with l sentences each it is m · l log (l/(l − 1)). So the total loss in nats counts the contexts that have to be given up, with a surplus for spreading them over few.

Is it the price of not knowing which context to give up? Not in the sense of a whole that is told which one to miss: a whole that always misses the same context has an infinite divergence there, and for every model without a common part the total is the same. But there is a second chance in the loss, that with which the contexts are asked. Let context C be asked with probability w_C, known in advance, and weight the divergences by w.

**Proposition 5.** For a loop of n ≥ 3 contexts without any common part, if no w_C exceeds 1/(n − 1), the weighted loss is

H(w) − log (n − 1),

where H(w) is the entropy of w, and the best whole keeps context C with probability (n − 1) w_C. If some w_C is larger, such contexts are never given up, and the same formula holds for the others among themselves.

*Proof.* The chances q_C = 1 − t_C of being kept add up to at most n − 1, and for such numbers the mean of log (1/q_C) is at least H(w) − log (n − 1), with equality at q_C = (n − 1) w_C *(Lean, `weighted_loss_ge`)*. The whole that reaches it cuts the loop at C with probability t_C, as in Proposition 1. If some (n − 1) w_C exceeds 1, set q_C = 1 there. With r such contexts the others share n − r − 1 in the same way; this is repeated until none exceeds 1. That it is the minimum is the condition for a convex function on a simplex. ∎

With equal chances this is log n − log (n − 1). So the loss is the uncertainty about which of n contexts will be asked, less the uncertainty that n − 1 contexts can hold. If one context is never asked, it can be given up, and the loss is zero. The reading "one of n has to be given up, and it is not known which" holds in this form: what is not known is which context will be asked. *(The last two sentences are a reading.)*

**The exchange between the two prices.** Section 1 has two payments: changing the views, at most log (n/(n − 1)) per context, or adding to them, log k for a loop that closes after k turns. They can be mixed. Tell j turns apart, so that the whole lives on the cover of j turns, and let each view be compared with what that whole shows in it.

**Proposition 6.** For a loop of one-to-one steps with uniform lotteries, all of whose orbits close after k turns, the loss per context on the cover of j turns is zero if k divides j, and log (nj/(nj − 1)) otherwise. It is the same whether every lift of a context is compared or the mean of the j lifts.

*Proof.* The cover is a loop of nj contexts whose monodromy is the j-th power, and this has a fixed point only if k divides j. So Proposition 1 applies to it. For the mean of the lifts the loss is not larger, by convexity. It is not smaller either: the chances of being kept, averaged over lifts, add up over the n contexts to at most (nj − 1)/j = n − 1/j, and the mean of log (1/q) is then at least log (n/(n − 1/j)). ∎

| three contexts, loss per context in nats | j = 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| k = 2 | 0.405 | 0 | | | | |
| k = 3 | 0.405 | 0.182 | 0 | | | |
| k = 4 | 0.405 | 0.182 | 0.118 | 0 | | |
| k = 6 | 0.405 | 0.182 | 0.118 | 0.087 | 0.069 | 0 |

*(The cases with up to 20,000 assignments also by the iteration.)*

So the loss does not depend on what j and k have in common, only on whether the loop has closed. Three turns of a loop of six, which are half of it, are worth as much as three turns of a loop of four. Until it closes, the whole cover gives up one context, one nat for all its turns together, and each added turn dilutes it. A loop that closes late can be brought near to a whole by adding turns, but the last step is a jump. If the two payments are added as they stand, total loss and log j, then for three contexts a mixture is never the cheapest: for k = 2 and 3 it is best to add all turns (0.693 and 1.099 against 1.216), and from k = 4 on to change the views. With two contexts and k ≥ 4 the mixture j = 2 is the cheapest (1.268 against 1.386). *(That the two may be added one to one is a choice and not a result.)*

**The quadratic loss** counts something else.

**Proposition 7.** For a loop of n ≥ 2 contexts on m values, with one-to-one steps, uniform lotteries and no section, the quadratic loss per context is 2/(n² m).

*Proof.* Rename the values so that every step but the last is "equals" and the last is the monodromy h, which moves every value. The whole that cuts the loop at a random context and is uniform there reaches the number: in each context it lacks 1/(nm) on each of the m allowed pairs, and has 1/(nm) too much on each of the m pairs that are off by exactly the turn. For the lower bound take any whole p and look only at these 2m pairs in each context. By r² ≥ 2cr − c² with c = 1/(nm), the sum of the squared differences is at least 2c times the sum of what is lacking on the first and what is too much on the second, less 2nm c². What is lacking adds up, over the contexts, to the mean number of contexts missed; what is too much to the mean number missed by exactly the turn. An assignment that misses one context misses it by exactly the turn, and counts 1 + 1; one that misses more counts at least 2. So the sum is at least 4c − 2nm c² = 2/(nm), and per context 2/(n² m). ∎

For two values this is a known formula in other coordinates. Amaral and Terra Cunha (2017, Section VII.1) give the distance of a model of the n-cycle with two outcomes from the models with a whole, in any ℓ_p norm on the vector of means and correlations, as the violation of the one inequality that fails, divided by a power of n; for p = 2 and the largest violation this is 2/(n√n) with their factor 1/n, the same least change, 2/n in every correlation, that gives 1/n² per context here. Their formula is the distance to the plane of that inequality. For more than two values we found no counterpart.

So the number in the table of Section 1 is the number of values and not that of turns. The two agree there because the loop is a single orbit; two Liars side by side close after two turns and have four values, and their quadratic loss is 2/(4n²). The factor 1/m is the chance that two draws from the lottery of a context coincide. The quadratic loss is therefore 2/n², which counts contexts as the loss does, times a measure of how spread out the lotteries are, which has nothing to do with the paradox. For lotteries that are not uniform, 2 Σπ²/n² was not exceeded in the cases computed and is not always reached *(computed; not proved as a bound)*. This speaks for the logarithmic measure: it gives the same loss to the same obstruction whatever the number of values. *(The last sentence is a reading.)*

**When is it a price?** In the theory of tensors a price is a number that does not rise when each site acts on its own index, and that adds up over independent pieces (Strassen's asymptotic spectrum, through Christandl, Vrana and Zuiddam, who state it in the multiplicative form). The loss has both properties, the first in one of its two readings.

**Proposition 8.** (a) The loss does not rise when the values of a variable are renamed or merged in all contexts that contain it. (b) It can rise when a single context renames its values alone. (c) For any two models, not only on loops, let the contexts of the pair be all pairs of contexts, with independent outcomes. Then the loss of the pair is the sum of the two losses. This holds for equal weights, for the product of any fixed weights, and for the largest loss over all weights.

*Proof.* (a) Apply the same map to the whole; a divergence does not rise when both its arguments are sent through one map. (b) The Liar is the loop of three "equals" with one context renamed alone: the loss goes from 0 to log 3/2. (c) The product of the two best wholes loses the sum. For the other direction let p be any whole for the pair. The divergence in a pair of contexts (C, D) is that of the first model from p in C, plus the mean, over the outcomes x in C, of the divergence of the second model from p in D given x *(Lean, `chain`)*. The first part is a whole for the first model, and for fixed C and x the conditional p is a whole for the second, the same for every D. So the mean over C and D is at least the sum *(Lean, `loss_add`)*. For the largest loss over all weights the products of weights give "at least", and "at most" holds because it is also the least, over the wholes, of the largest divergence in a context, for which the product of two wholes has the sum. ∎

Grudka and others (2014) prove (c) for two copies of a family of symmetric boxes and for any number of copies of the extreme ones, and state it for that whole family as a conjecture. The proof above needs no symmetry. Later accounts list both forms of the quantity as additive among their properties and refer to that paper for it (Amaral and Terra Cunha 2017, Theorem 1; Amaral 2019, Theorem V.1), where additivity is required of a quantifier in the form "at most the sum"; Horodecki and others (2015) name additivity as a property one would ask for and use it for copies of one box, citing the same cases. So the statement is in print as a property, and a proof for any two models was not found in these four papers. A later paper, on preparations and measurements (Duarte and Amaral 2018), has "at most the sum". In the corresponding quantity for entangled states the step fails, as there is no conditional state given an outcome of the kind used here †.

So the sites of the analogy are the variables and not the contexts. A variable is an index that two contexts share, and an action on it has to reach both; a context that acts alone on its copy changes what the two agree about, and this is how a paradox is made. *(A reading.)* That these prices decide which model can be turned into which, as in Strassen's theorem, is not claimed.

**Sections as a trace.** Write the relation of each context as a table of zeros and ones, and multiply the tables around the loop.

**Proposition 9.** (a) The trace of the product is the number of sections. (b) If the steps are one-to-one, it is also the sum of the numbers by which the resting states of Proposition 4 are multiplied, taken over all orbits: 0 for a turn without fixed point, m if every value stays. (c) For channels, the trace is the sum over all assignments of the products of their transition chances. If every value has positive probability, it is positive exactly when the non-contextual fraction is.

*Proof.* (a) and the first part of (c) expand the product *(Lean, `trace_sections`, `trace_count`)*. (b) is the trace as the sum of the eigenvalues. For the rest of (c), a term is positive exactly when the assignment is in the support in every context. ∎

The trace for channels is not the largest chance of return, in either direction. For a Liar of three sentences in which each step fails with chance 0.1 the trace is 0.488 and the fraction 0.3; if each fails with chance 1/3 the trace is 0.963 and the fraction 1. What the diagonal gives is the chance that a run returns which forgets its start: Σ π(x) K(x, x), the trace weighted by the lottery at the start and, with uniform lotteries on m values, the trace divided by m. It is at most the fraction, which is the same chance for a run that remembers as much as it likes (*Runs, Models and Grounds of a Loop*, Theorem 6). So counting sections is linear and can be done step by step, and measuring how nearly there is one is not.

**Two counts of a triangle.** Put a weight on each edge of a triangle, and ask for the least total that gives every corner at least 1. It is 3/2, by adding the conditions at the three corners, and equally: with total weight 1 some corner has at most 2/3. This one count has two readings.

- *Votes.* The corners are the three statements of a majority cycle, and the edges the rankings abc, bca and cab, each of which satisfies two statements. Total weight 1 is an electorate, and 2/3 is the share in Proposition 2.
- *Wires.* The corners are three parties and the edges the wires between them. For each bit that all three are to share, every party needs wires of one bit in all, so the three wires together have at least 3/2. That this is also enough in the long run is Strassen's result on the tensor of matrix multiplication †.

The difference is in the unit. For wires the total 3/2 is itself an amount of information; for votes it is the inverse of a probability, and its logarithm is the loss. In general, for a model without any common part, let an assignment be the set of contexts that it keeps. The least total weight on assignments that keeps every context with weight at least 1 is a fractional covering number ρ, and the loss in the context that loses most is at least log ρ, for the loops above exactly log ρ. For a loop of n contexts ρ is n/(n − 1).

**The inequalities of entropy.** If a loop has a whole, the uncertainty of one variable given its neighbour is at most the sum of these uncertainties over the other contexts (Braunstein and Caves; Chaves 2013). A violation shows that the loss is positive. The converse fails. Three sentences, each opposite to the next with chance 0.9, have a loss of 0.150 and satisfy the inequalities with room to spare, since each of the three conditional entropies is 0.325. The Liar itself satisfies them, all its conditional entropies being zero. The reason is in Proposition 8 (b): entropy does not change when a context renames its values alone, and the loss does. For two values this can be repaired: mixed with a suitable model that has a whole, every contextual model of a loop violates an inequality (Chaves 2013). On the example this is what we find, for chances of opposition down to 0.7, and no violation at 2/3, where the loss is zero *(computed)*. For more than two values the question is open in that paper.

## 3. Translations between loops

*(Proved here; the steps named are checked in Lean, `lean/Loops/Translations.lean`; computed in `scripts/contextuality/translations.py`.)*

**The class.** *Agreement between Views*, Section 8, proposes to take maps that carry agreements to agreements as the basic notion. Let S and T be systems of contexts with relations. A *translation* from S to T says for every variable of T which variable of S it reads, so that the variables of a context read variables that lie in one context, and how the value read is turned into a value of its own, so that allowed pairs become allowed pairs. A variable may also be a constant that reads nothing. These are the deterministic maps between scenarios of Abramsky and others (2019), in the simplest form, in which a variable reads one variable. Two maps of the notes are of this kind:

- *reduction mod m*: the variables stay, and the values are read mod m;
- *passing to a cover*: the values stay, and the variables of the cover read those below them.

A translation goes from what is harder to satisfy to what is easier. A section of S is turned into a section of T. So a paradox in T comes from one in S, and a paradox in S need not arrive. With chances, a model of S becomes a model of T. The non-contextual fraction does not fall. The largest loss over all weights does not rise: send the best whole along, and read the weights of the contexts of T as weights on those of S. With Proposition 8 (c) this has a short consequence: no contextual model on finite values can be translated into two independent copies of itself, since these lose twice as much. *(That contextuality cannot be copied is known, for the wider class with protocols that adapt; Karvonen 2021.)*

**Two things decide for loops of one-to-one steps.** Say that a loop *closes after j turns* if the loop run j times has a section.

**Proposition 10.** Let S and T be loops of n and n′ contexts, at least three each, with one-to-one steps, finitely or infinitely many values, and without section. A translation from S to T exists exactly when

1. T has at least as many contexts as S, n ≤ n′, and
2. T closes after every number of turns after which S closes.

*In print.* Translations without chance are the deterministic simulations of Abramsky, Barbosa, Karvonen and Mansfield (2019), who prove that the non-contextual fraction does not fall along a simulation (Theorem 21 there) and a theorem against cloning, and treat no family of scenarios in particular. Santos and others (2024) order the models of one n-cycle scenario under wirings without contextuality and do not pass between cycles of different lengths. A statement of when one cycle can be read as another was found in neither. *(Both read in the extracted text of the arXiv versions, by search for the relevant terms and not from end to end.)*

*Proof.* Write h and g for the monodromies. *Same length, variables kept.* Since the steps are one-to-one, the value map at one variable fixes the others, and a translation is a map f with f ∘ h = g ∘ f. If one exists and h^j x = x, then g^j f(x) = f(x), so condition 2 holds. Conversely choose a value x in every orbit of h. If the orbit has k values, then g^k has a fixed point w, by condition 2; if it is infinite, take any w. Send h^i x to g^i w. This is well defined and as required *(Lean, `equivariant_iff`, and `translation_iff_equivariant`, `translation_iff` for the first sentence: a translation along the same loop is such a map. Loops of different lengths and the necessity: `prop10`, with `prop10_necessary` and `prop10_sufficient`, for a translation in which every variable of T reads a variable of S, and `prop10_constants` in `lean/Loops/ArrangementTranslations.lean` with constants allowed: a constant at one place gives constants all round, and they are a section. The necessity is proved by carrying a line of the cover of S along a lift of the variables read, `lift_exists`, `transport`, in place of f ∘ h^d = g ∘ f. Lean needs less than is assumed here: three contexts for S only, T without section for the necessity only, and nothing of the kind for the sufficiency; the value sets are not empty.)*. *More contexts.* If n′ > n, let the variables of T that are too many read the same variable of S as a neighbour. *Necessity.* The variables read by T, taken around, are a closed walk on the cycle of S that goes around some number d of times, with |d| n ≤ n′. If d = 0, the steps of S taken along the walk cancel, and any value of S gives a section of T. So d ≠ 0, which gives n ≤ n′, and f ∘ h^d = g ∘ f. If S closes after j turns, h^j fixes a value, so does h^{dj}, and so does g^j. ∎

The first condition is the loss and the second the turns: by Proposition 1 the loss of a loop without section is log (n/(n − 1)), so condition 1 says that T loses no more per context than S. The two numbers of Section 1, which had nothing to do with each other there, are together all that a translation respects.

For single orbits condition 2 says that the turns of T divide those of S. So for loops of equal length the order is that of divisibility, with the staircase, which never closes, before all others:

- the staircase translates into every turn, and no turn into the staircase;
- a turn of six places translates into the Liar and into the turn of three, and these two do not translate into each other;
- two loops translate into each other exactly when they close after the same numbers of turns. So the Liar and the staircase are not the same, as Proposition 4 found for resting states.

**What is preserved.** The closings, forwards. Lotteries left in place also go forwards, and the staircase has none to send, unless they need to add up only over finitely many pieces: then it has many, and all go to the uniform lottery (*Where the Fixed Point Goes*, Section 5b). The numbers by which waves are multiplied go backwards: a wave on the places of T, read through f, is a wave on S with the same number. For single orbits the numbers of T are then among those of S, the m-th roots of one among all numbers of size one for the reduction mod m. So the reduction is a translation, and what it preserves is the number of a wave and not the property of being a state. This settles what Proposition 4 left open.

**The majority cycle in full.** The staircase has steps of exactly one. A majority cycle says only "above", and allows steps of any height.

**Proposition 11.** Let S be the cycle of n ≥ 3 statements "x_i is above x_{i+1}" on an ordered set of levels.
(a) If there are at least three levels and the steps of T are functions, a translation from S to T along the same loop exists only if T has a section.
(b) If the levels are infinitely many, and T is any system with finitely many variables and values, on a loop or not, a translation exists only if T has a section. If T is on the same loop, n|W| + 1 levels are enough, where W is the set of values at one variable of T.

*Proof.* (a) Let 0, 1, 2 be levels in rising order, f_i the value maps and σ_i the steps of T. Since 2 is above 0 and above 1, f_{i+1}(0) = σ_i(f_i(2)) = f_{i+1}(1), for every i. Since 1 is above 0, f_{i+1}(0) = σ_i(f_i(1)). Together f_{i+1}(1) = σ_i(f_i(1)), which is a section *(Lean, `order_three_levels`)*. (b) Give each level the list of the values into which the variables of T turn it. There are finitely many lists, so two levels have the same one, and this list is a section of T: a context of T reads "x above y", the higher of the two levels can stand at x and the lower at y, and the image is the part of the list in this context *(Lean, `order_any`)*. *The number on the same loop.* Among the levels 0, n, 2n, …, |W| n two have the same value under f₀, say x and y with y ≤ x − n. Go down from x by single steps, and with the last one to y. This is a path of allowed pairs, and its image returns to where it started *(Lean, `order_finite`, for the whole numbers)*. ∎

So the Liar is a translation of the staircase and not of the majority cycle. *(By computation: on two levels the majority cycle of three still translates into the Liar, on three it does not. Into loops of three arbitrary relations on two values without section it translates on at most four levels.)* The staircase does translate into the majority cycle, since a step of exactly one is a step down. The two paradoxes have a common source, and neither is an image of the other: the Liar keeps of the staircase that it turns, the majority cycle that it goes down. The one that turns can be repaired by counting turns, and closes on a cover; the one that goes down cannot, and shows no trace in any system with finitely many values. *(The last two sentences are a reading.)*

**Where the closings do not decide.** If the steps are not one-to-one, condition 2 is still necessary and no longer enough. "Different" on four values closes after the same numbers of turns as "different" on three, namely all but one, and a translation from the first to the second, with all other steps "equals", would be a colouring of four points, all joined, with three colours. In general the translations of such loops are the homomorphisms of directed graphs, for which no list of simple invariants is to be expected. *(That deciding them is hard in general is known; Hell and Nešetřil 1990.)*

## References

How far each was read is said in brackets. † cited from memory, not looked up.

- Abramsky, S., Barbosa, R. S., Karvonen, M. and Mansfield, S. (2019). A comonadic view of simulation and quantum resources. *LICS 2019*. arXiv:1904.10035. [Abstract and extracts; Section IV in the extracted text.]
- Braunstein, S. L. and Caves, C. M. (1988). Information-theoretic Bell inequalities. *Physical Review Letters* 61, 662–665. [Through Chaves; details †.]
- Chaves, R. (2013). Entropic inequalities as a necessary and sufficient condition to noncontextuality and locality. *Physical Review A* 87, 022102. arXiv:1301.5714. [Read.]
- Christandl, M., Vrana, P. and Zuiddam, J. (2018). Universal points in the asymptotic spectrum of tensors. *STOC 2018*. arXiv:1709.07851. [Sections 1 to 4; Strassen's theorem through it. The value for the tensor of matrix multiplication is †.]
- Amaral, B. (2019). Resource theory of contextuality. *Philosophical Transactions of the Royal Society A* 377, 20190010. arXiv:1904.04182. [Section V; journal details †.]
- Amaral, B. and Terra Cunha, M. (2017). On geometrical aspects of the graph approach to contextuality. arXiv:1709.04812. [Sections III and VII.1 and the statement of Theorem 1 with its proof in the appendix.]
- Duarte, C. and Amaral, B. (2018). Resource theory of contextuality for arbitrary prepare-and-measure experiments. *Journal of Mathematical Physics* 59, 062202. arXiv:1711.10465. [Extract, for "at most the sum"; journal details †.]
- Grudka, A., Horodecki, K., Horodecki, M., Horodecki, P., Horodecki, R., Joshi, P., Kłobus, W. and Wójcik, A. (2014). Quantifying contextuality. *Physical Review Letters* 112, 120401. arXiv:1209.3745. [Main text and Appendix B; the appendices on additivity and monotonicity in extracts.]
- Hell, P. and Nešetřil, J. (1990). On the complexity of H-coloring. *Journal of Combinatorial Theory, Series B* 48, 92–110. †
- Horodecki, K., Grudka, A., Joshi, P., Kłobus, W. and Łodyga, J. (2015). Axiomatic approach to contextuality and nonlocality. *Physical Review A* 92, 032104. arXiv:1506.00509. [Through a reading of the arXiv text for what it says on additivity.]
- Karvonen, M. (2021). Neither contextuality nor nonlocality admits catalysts. *Physical Review Letters* 127, 160402. arXiv:2102.07637. [Abstract, and the author's slides for the statement on copies; journal details †.]
- Santos, T. and others (2024). Convexity of noncontextual wirings and how they order the set of correlations. arXiv:2407.02120. [Searched for cycles of different lengths; full list of authors not taken down.]
- *Agreement between Views*; *Loops of Relations*; *Loops inside a System*; *Runs, Models and Grounds of a Loop*; *Covers and Division*; *Where the Fixed Point Goes*; *How Cycles Compose*; *More than Loops* (working notes, this repository).
