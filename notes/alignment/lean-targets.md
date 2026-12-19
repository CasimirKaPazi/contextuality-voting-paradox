# Outside work and possible Lean targets

Survey date: 2026-12-01. Status: candidates to explore; Sections 2.1, 2.2, 2.7, 3.2 and 3.4 have been taken up (see there).

This note looks outward. `lean/roadmap.md` says what remains to be formalised of
the project's own results, and `notes/alignment/roadmap.md` sets the threads
T1–T7. This note lists (1) Lean work elsewhere that the project could use or
contribute to, and (2) precise results from the alignment and social-choice
literature that could be stated in the project's frame and checked in Lean. It
adds no results.

## Conventions

- **[found]** Located in a literature search on the survey date and linked. The
  linked work was not audited.
- **[not found]** A few search queries turned up no formalization. Weak evidence.
- **†** Stated from memory, not checked against the source.
- **(interpretation)** A proposed reading that connects an outside result to
  this project. Not a claim.
- "Not cited here" means a text search of `notes/`, `papers/` and `lean/` found
  no mention.

## 1. Lean work elsewhere

| Area | Work | Relation to this project |
|---|---|---|
| Arrow, Gibbard–Satterthwaite | [arrow-impossibility-lean](https://github.com/Arthur742Ramos/arrow-impossibility-lean), [gibbard-satterthwaite-lean](https://github.com/Arthur742Ramos/gibbard-satterthwaite-lean), [SocialChoiceLean](https://github.com/DominikPeters/SocialChoiceLean) | Parallel to `Arrow.lean`, `Gibbard73.lean`. Not cited here. |
| Economics library | [EconCSLib](https://arxiv.org/abs/2606.16144): games, mechanisms, social choice; also hosts open problems as formal statements | Possible home for results of general use (1.1). Not cited here. |
| Approval-based committees | [ABCVotingLean](https://github.com/DominikPeters/ABCVotingLean) | See 2.3. Not cited here. |
| Nash existence | [Scarf, Brouwer and Nash in Lean](https://arxiv.org/abs/2607.05987) | Brouwer and Kakutani are the "fixed point" side of *The Switch Between Fixed Point and No Fixed Point*. |
| Provability logic | [Mechanizing Gödel's incompleteness theorems and provability logic](https://arxiv.org/abs/2609.13780) | Base for 2.1. |
| SAT with Lean checking | [Holliday et al.](https://arxiv.org/abs/2208.06907) (encoding verified in Lean); [SocialChoiceAtlas](https://github.com/SHayashida/Sen-Lean4) (LRAT certificates checked by the kernel); [voting method synthesis](https://arxiv.org/abs/2608.08897) | See 2.4. |

### 1.1 Contributing outward

The search found no Lean proof elsewhere of Gibbard's 1977 random dictatorship
theorem, of Strassen's theorem, or of the isotropy lemma in the form used
here. `Gibbard1977.lean`, `RandomDictatorship.lean` and `Strassen.lean` may be
the only ones. Offering them to EconCSLib or Mathlib would make the project
visible to the people most able to help with formalization, which the README
names as the bottleneck. Conversely, the theorems the Lean roadmap takes as
hypotheses (Gibbard 1978 Corollary 2; Ehlers, Peters and Storcken, which is no longer needed for the theorem on the line, `CoreLine.lean`), the theorem of
Chein, Habib and Maurer for arbitrary families (proved here only for the clone sets of
rankings, `CloneTree.lean`) and the determinant as the square of the Pfaffian (Pfaffians
are built in `Pfaffian.lean`) could be posted there as open formalization targets.
Whether any of these already exists elsewhere was not searched.

## 2. Targets that connect to the threads

### 2.1 Löbian cooperation: the fixed-point face of the diagonal (T6, thread D)

- **Outside result.** Programs that read each other's source can cooperate in
  the one-shot prisoner's dilemma by proof search: FairBot cooperates with
  FairBot by Löb's theorem; PrudentBot does so without being exploitable
  (Barasz et al. 2014†). A bounded version for proofs up to a length bound
  was stated by Critch (2019). It is false as stated and holds once the proof
  system itself certifies each comparison of budgets
  ([MAIS-P2](https://github.com/Math-for-AI-Safety/MAIS/tree/main/papers/P2),
  read as an abstract). What Löb's rule costs, at which budget two bounded
  FairBots cooperate, how that budget grows with the agents' size, and a
  bounded form of Payor's lemma are posed as open problems in the agenda
  [MAIS-A1](https://github.com/Math-for-AI-Safety/MAIS/tree/main/agendas/A1). Simulation-based variants:
  [Oesterheld et al.](https://arxiv.org/abs/2412.14570).
- **Further sources** (read as abstracts only). The ε-grounded Fair Bot
  cooperates with probability ε and otherwise runs the other program and copies
  it; paired with a proof-based Fair Bot it is still a cooperative equilibrium
  ([Oesterheld 2022](https://arxiv.org/abs/2211.05057)). Designs expected to
  cooperate can defect and the reverse, with ten open problems
  ([Critch, Dennis and Russell 2022](https://arxiv.org/abs/2208.07006)). Payor's
  lemma read for a group, with x as "everyone cooperates"
  ([post](https://www.lesswrong.com/posts/iCDBQtby4L2fZ7yns/payor-s-lemma-in-natural-language)).
  An invitation to mathematicians with open problems by field, cooperation
  among them ([Levine 2026](https://arxiv.org/abs/2609.15289)).
- **Status.** A Lean 4 model of the prisoner's dilemma with bots and proofs
  exists as a thesis project
  ([repository](https://github.com/ColombanD/open-source-game-theory)): a
  bounded Löb theorem in Peano arithmetic, on the library *Foundation*, and
  the outcomes of pairs among twelve programs; a second Lean development
  proves FairBot's cooperation with itself from the Löb theorem of the same
  library. Both are described, with what else was found, in *Cooperation and
  Regard*, Section 5. The negative half is in this repository
  (`lean/Alignment/ProgramCooperation.lean`). Löb, Critch and this literature are cited
  in *Cooperation and Regard* and *Runs, Models and Grounds of a Loop*;
  *Walls and Strategy* cites Tennenholtz only.
- **Connection (interpretation).** *Walls and Strategy*, Lemma 2, is the
  diagonal: no strategist is right against every opponent that can run it.
  Löbian cooperation is the other face of the same construction, in the sense of
  *The Switch Between Fixed Point and No Fixed Point*: mutual simulation closes into a fixed point instead
  of a contradiction. A Lean file with both, on shared definitions, would show
  exactly which hypothesis makes the difference (the class of opponents; the
  payoff structure; proof search in place of simulation).
- **Cheapest start.** Payor's lemma (3.4).
- **Open and precise.** [One exploratory repository](https://github.com/Mihonarium/modal-udt-cooperation)
  argues, without proof, that with several cooperative outcomes the equilibrium
  selected depends on the proof-length budget. That is a statement about game
  forms with three or more outcomes, the setting of thread D.
- **Two questions of our own.** (a) *The default when computation runs out.*
  Every participant is bounded, so each needs a default. Cooperating whenever
  the other is too costly to model rewards being costly to model. The
  alternative to examine: cooperate by default only with a small probability
  of one's own choosing, defect when the bound is reached because of the
  other, and accept a proof, which a weaker party can check without being able
  to find it. (b) *Voting.* Sincerity cannot be read off a ballot, but it can
  be a checkable property of the rule that produces the ballot: the rule does
  not look at polls or at others' ballots. "I vote sincerely if I can verify
  that your rule does" would then be the conditional cooperator of an
  election. (Both are interpretation; neither is worked out.)

### 2.2 Aggregation under disagreeing beliefs, placed by level (T2)

- **Outside results.** Harsanyi (1955): Pareto plus expected utility gives a
  weighted sum. Mongin (1995): this fails when individuals differ in both
  beliefs and tastes. Gilboa, Samet and Schmeidler (2004): Pareto restricted to
  acts with agreed probabilities restores linear aggregation of both. Recent:
  [almost-objective uncertainty](https://onlinelibrary.wiley.com/doi/full/10.3982/TE5164),
  [when respecting all preferences is possible](https://arxiv.org/abs/2508.12542).
- **Status.** Lean [not found]. Mongin (1995) is placed, in part, in *A Table of
  Conflicts by Level and Exit* (`../consistency/table-of-conflicts.md`): level 3 at a single
  profile under the weaker Pareto conditions; level 1 under the strong one when
  the members order some pair of consequences oppositely, by eleven acts on four
  states (Section 3.5 there; `lean/Consistency/ParetoActs.lean`); no conflict on finitely many
  acts when they order all consequences alike, where the impossibility rests on
  Savage's divisibility postulate (same section; `lean/Consistency/ParetoAlike.lean`).
- **Question.** Where does Mongin's impossibility sit in the four levels, and
  which exit is the restricted Pareto condition? "Spurious unanimity" is an
  agreement on an act that hides disagreement on every event, which has the
  shape of local sections that agree on an overlap without a common extension
  (interpretation). A finite example written as a scenario decides the
  level; it is checked in Lean (`lean/Consistency/ParetoActs.lean`).

### 2.3 Proportional committees and joins of electorates (T4)

- **Outside result.** The core of an approval-based committee election is
  always non-empty. This was a central open problem for about nine years and
  was settled in September 2026 by
  [Becker, Greger and Peters](https://arxiv.org/abs/2609.11912), with the
  Hare-quota result verified in ABCVotingLean.
- **Connection.** The alignment roadmap notes that proportional lotteries
  compose across any grouping and no deterministic majority hierarchy does.
  Committees are the deterministic proportional case. Consistent committee
  rules are characterised as scoring rules (Lackner and Skowron†), and the
  best-known one, PAV, fails the core†.
- **Question.** Is there a committee rule that is in the core and consistent on
  joins? If not, at which level does the obstruction sit, and from how many
  voters? This is the electorate scenario of *Consistency as an Extension
  Problem* with committees in place of winners, and small cases can be searched
  the same way.

### 2.4 Certificates for the searches of thread D

- **Situation.** The two exact searches behind Proposition 5′ are beyond what
  the kernel can check directly; the Lean roadmap lists the chain under its
  large open items with the route below, and sets the count over all
  two-player forms aside.
- **Possibility.** State the search as a SAT instance and check an LRAT proof,
  as SocialChoiceAtlas does in the kernel for Sen's theorem. Unsatisfiability
  proofs with millions of clauses are checked routinely by verified checkers†.
- **Unknown.** Whether the summaries encode compactly, and what checking costs
  inside Lean at that size. The three-outcome case, already proved by hand,
  would serve to calibrate before committing.

### 2.5 Power-seeking theorems as orbit arguments (thread B)

- **Outside result.** [Turner et al.](https://arxiv.org/abs/1912.01683): in
  Markov decision processes with suitable symmetries, for most reward
  functions the optimal policy keeps more options open. The later form is
  stated over orbits of a permutation group acting on rewards†.
- **Status.** Lean [not found]; a [public proposal](https://github.com/ejhong/aletheia-lab/issues/67)
  to formalize it exists. Scope is disputed (Thorstad, "What power-seeking
  theorems do not show"). Not cited here.
- **Connection (interpretation).** The argument is a count within orbits of a
  group action, the setting of `Isotropy.lean`, with the symmetry acting on
  goals instead of voters. The Lean target is self-contained; the reading in
  this project's terms is a separate, open step.

### 2.6 The shutdown problem beside undefinability (T1)

- **Outside results.** Thornley (Philosophical Studies 2024): an agent with
  complete preferences that is useful will often prefer to cause or prevent
  its own shutdown; proposed exit: incomplete preferences, with a
  [non-domination result](https://www.alignmentforum.org/posts/sHGxvJrBag7nhTQvb/invulnerable-incomplete-preferences-a-formal-statement-1)
  for them. [A 2026 paper](https://arxiv.org/abs/2606.08296) disputes what the
  theorem implies.
- **Status.** Lean [not found]. Not cited here.
- **Connection (interpretation, weak).** *What Cannot Be Defined from Inside*
  treats a shared goal as a rule over reports. The shutdown theorems treat one
  agent's goal as a complete ordering and find a similar forced choice. Whether
  incomplete preferences correspond to one of the exits of *Four Levels* is
  unexamined.

### 2.7 Aligned and opposed parts of a game (key question 3, T7)

- **Outside results.** [found], added 2026-12-13, read as abstracts and summaries only.
  - *The decomposition.* Every finite game is the sum of a potential part, a harmonic part and a part without strategic effect. Potential games always have equilibria in pure strategies, harmonic games generically none (Candogan, Menache, Ozdaglar and Parrilo, [arXiv:1005.2405](https://arxiv.org/abs/1005.2405)). The paper describes the potential part as what amounts to a game of common interest and the harmonic part as the conflict; for the games of the notes that description does not hold as it stands (see "First step, taken" below).
  - *What learning does in each part.* Under exponential weights in continuous time, play converges in potential games, and in harmonic games it returns arbitrarily close to its start again and again; a game is harmonic exactly when the dynamics preserve volume (Legacci, Mertikopoulos and Pradelski, ICML 2024, [arXiv:2405.07224](https://arxiv.org/abs/2405.07224); for the wider class of learning rules, [arXiv:2412.20203](https://arxiv.org/abs/2412.20203)).
  - *Random games.* Learning ends in one fixed point, in many fixed points where the game is cooperative, or in limit cycles and chaos where it is competitive, and the region of convergence shrinks as players are added (Galla and Farmer 2013, [arXiv:1109.4250](https://arxiv.org/abs/1109.4250); Sanders, Farmer and Galla 2018, [arXiv:1612.08111](https://arxiv.org/abs/1612.08111)).
  - *Learning can compute.* Replicator dynamics on a matrix game can approximate any smooth dynamical system and can simulate any Turing machine, so whether play reaches an equilibrium is undecidable in general (Andrade, Frongillo and Piliouras, [arXiv:2103.03405](https://arxiv.org/abs/2103.03405), [arXiv:2202.11871](https://arxiv.org/abs/2202.11871)).
  - *Where computation can live.* Chaotic systems of the standard kind and volume-preserving systems cannot robustly simulate a universal machine ([arXiv:2409.12179](https://arxiv.org/abs/2409.12179); authors not recorded).
  - *The Liar, halting and the edge of chaos* as one self-referential structure: Prokopenko, Harré, Lizier, Boschetti, Peppas and Kauffman, [arXiv:1711.02456](https://arxiv.org/abs/1711.02456). Prokopenko is a co-author of the complex of preferences used in *Cycles and Twists*.
  - *Scope of goals.* Intelligence measured by the largest goals in space and time an agent can pursue, and cooperation of parts as a growth of the self they belong to: Doctor, Witkowski, Solomonova, Duane and Levin (2022), *Entropy* 24, 710. A conceptual essay.
- **Readings (interpretation).**
  - *Withdrawn.* The first reading recorded here, that the three cases of the overview (positions unknown, opposed, mixed) are the three parts, was made from the abstract and is wrong. What takes its place is under "First step, taken" below.
  - *A harmonic game circulates.* In it play neither settles nor blows up. Chaos belongs to competitive games with many options, a neighbouring regime. An analyst outside solves a zero-sum game without modelling anyone †, while those who learn inside it go round: the distinction of *What Cannot Be Defined from Inside*, Section 4.
  - *Computation needs the mixture.* An inference from two of the sources, stated in none: potential games settle, harmonic ones preserve volume and so cannot robustly compute, hence robust universal computation in games has to come from games that are neither.
  - *All outcomes, none decided.* A universal system has every kind of long-run behaviour available, and which one it reaches cannot be decided from the start. This is the exact form available for "includes every goal and is limited to none". It is not a system without attractors.
  - *Two classifications with the same names.* Converging, parallel and diverging paths (curvature) and turning, sliding and flowing motions (*The Line and the Circle*, Step 5) are different trichotomies. By kind of motion the potential part is a flow to a resting point and the harmonic part a turning whose resting point lies one level up, in the mixture. By volume the harmonic part is the neutral case, neither converging nor diverging. The two should be kept apart until one of them is shown to do the work.
  - The decomposition is the splitting into a gradient and a cyclic part that the notes use for majority margins (*Where the Symmetry Goes*, Section 6, the row on Borda; *A Map of Voting Paradoxes*).
- **First step, taken** (*The Three Parts of a Game*, `three-parts-of-a-game.md`). The reading above, potential part as common interest and harmonic part as conflict, does not hold as stated: the prisoner's dilemma has no harmonic part, its incentive to defect is its potential part, and its reason to cooperate lies in the part without strategic effect. In the game of majority margins the potential part is the Borda scores and the harmonic part the cyclic part of the margins; the random ballot has no harmonic part for any electorate; under majority the outvoted side's payoff is wholly without strategic effect. The note proposes what each part corresponds to here, and two numbers for T7 in place of one. The step as it was posed: compute the three parts for games already in the notes: the dilemma put to a vote (*When the Refusal of Takeover Is Forced*, Proposition 8), the game of majority margins behind the leader rule, and one game for three sides (roadmap, key question 7). Compare the size of the harmonic part with where consent reaches an agreement and where the strategic vote settles.
- **Lean.** Not searched.

## 3. Work outside journals: MIRI, LessWrong, Alignment Forum

Much of the relevant alignment theory exists only as forum posts and technical
reports. It is unrefereed, some of it contains retractions by its own authors,
and precision varies from full proofs to prose. None of it is cited here
except where noted. Each item says how precise the source is.

### 3.1 Whether CEV can be defined (T1, T3)

- **Source.** Coherent extrapolated volition (Yudkowsky 2004; current
  statement on the [LessWrong wiki page](https://www.lesswrong.com/w/coherent-extrapolated-volition-alignment-target)).
  Precision: prose only. No formal definition exists, by the author's own
  account, and none is standard.
- **What the proposal contains.** Three separable parts: (a) extrapolate each
  person's volition; (b) act only where the extrapolations cohere; (c) let the
  extrapolation procedure itself be chosen by the extrapolated volition. The
  wiki page allows that every construal may fail to cohere, in which case
  another notion of helping would be needed.
- **Known objections, by part.**
  - (a) [Carlsmith, "On the limits of idealized values"](https://www.lesswrong.com/posts/FSmPtu7foXwNYpWiB/on-the-limits-of-idealized-values):
    idealization procedures are circular and indeterminate, with no privileged
    one. Armstrong and Mindermann ([NeurIPS 2018](https://arxiv.org/abs/1712.05812),
    a theorem): behaviour does not determine a unique split into preferences
    and planning, even with a simplicity prior.
  - (b) The most recent published version, Parliamentarian CEV, has delegates
    negotiate from a baseline in which each has a random chance of becoming
    dictator. [Cederborg](https://www.lesswrong.com/posts/LRuaCRpTc2zMhDDbb/a-problem-with-the-most-recently-published-version-of-cev)
    observes that this baseline gives outsized influence to anyone who
    intrinsically values harming others.
- **What this project can say (interpretation).**
  - Part (b), once specified as a negotiation among delegates, is a game form
    with lotteries as outcomes. Theorems 3 and 6 of *Walls and Strategy* then
    apply to it as they stand. This is the sense in which the alignment roadmap
    doubts that a shared goal can be defined, stated for the best-known
    proposal.
  - Part (c) is a rule that selects its own revision. The corollary of *What
    Cannot Be Defined from Inside* (`Composition.lean`) covers revision by any
    fixed procedure to finite depth. Whether (c) falls under it depends on
    whether "as we wish that extrapolated" is read as a fixed procedure.
  - Part (a) is outside social choice. The project has nothing to say about it.
- **How CORE differs.** Parliamentarian CEV's baseline is also CORE's fallback, but the
  objection is to a fixed mechanism that stands above the participants with a binding outcome:
  whoever can exploit it wields its power. CORE is formulated as a voluntary agreement, open
  to revision by the group at any time, and a group that uses it to dominate the rest loses
  the others' consent to be bound. The objection therefore does not transfer as it stands.
- **What remains.** The checked guarantees (the floors of *CORE and the Formal Results*) are
  statements about the procedure while it runs. That participants can leave is the condition
  that answers the objection, and it lies outside the formal results. It is also the
  condition that fails in the setting the objection was made for, a sovereign system from
  which no one can withdraw. A possible target: state which floors hold when some
  preferences refer to others' losses, and which rest on the freedom to leave.

### 3.2 Maximal lottery-lotteries: refuted, and what is left (T5, thread B)

- **Source.** Garrabrant's voting theory sequence (2022):
  [Maximal Lottery-Lotteries](https://www.lesswrong.com/posts/vwrNprXfEzeQ2cy3d/maximal-lottery-lotteries),
  [Open Problem in Voting Theory](https://www.lesswrong.com/posts/CAKZsP2v7SqqEExz9/open-problem-in-voting-theory).
- **Statement.** Voters have utilities in [0,1] on candidates. A lottery-lottery is a
  distribution over lotteries. A dominates B if, drawing a lottery from each and a voter at
  random, the voter is at least as likely to prefer the first in expected utility as the
  second. A maximal lottery-lottery dominates every other. The conjecture was that one
  always exists.
- **Status: refuted.** A [comment by harfe](https://www.lesswrong.com/posts/CAKZsP2v7SqqEExz9/open-problem-in-voting-theory?commentId=6oHmSpLDMNG3ntqy8)
  (November 2026) gives an electorate without one, with a
  [Lean proof](https://github.com/harfe/ai-safety-math-lean4/tree/master/AISafetyMath/Solutions)
  against a statement written by hand beforehand. Three candidates x, y, z; four voters
  with utilities (1, 0, 0), (1, 0, 1), (0, 1, ½), (0, 0, 1) and weights 10, 10, 10, 1.
- **The certificate.** Five test lotteries, three of them moved an infinitesimal step in a
  given direction, with weights such that the weighted margin against them is at most −2
  (of 31 · 500) at every lottery. Then every lottery-lottery loses to one of the tests
  once the step is small enough. The arithmetic was checked here independently, in exact
  fractions on one point of every face of the arrangement of the tests' indifference lines
  and on all multiples of 1/240. The certificate is now also checked in this repository's
  own Lean (`certificate` and `no_maximal` in `lean/Consistency/LotteryLotteries.lean`); the original
  Lean proof was not built here.
- **What the example uses.** Three of the four voters are indifferent between two
  candidates, so the electorate is not in general position. A plain finite certificate
  cannot exist, since a mixture of tests ties with itself; the infinitesimal steps are
  what make it work. The failure is one of attainment at ties: a voter indifferent
  between a lottery and a test counts for neither, and an opponent can break such ties one
  way while the lottery-lottery cannot answer in kind at the boundary of the simplex.
- **Connection.** In the terms of *Where the Symmetry Goes*, the symmetry cannot be placed
  in a lottery over lotteries with ties left uncounted. It has to go into a rule for the
  ties. For discontinuous games in general, solutions exist once ties may be broken by a
  rule chosen with the solution (Simon and Zame 1990†). This is the situation of
  *Equality of Voters and Alternatives*, where maximal lotteries need a tie-breaker.
  The game itself is a known one: with voters as battlefields it is a Colonel Blotto game on
  a polytope (noted in the source), and for voters who each care about one candidate it is
  the divide-the-dollar game of electoral competition (Laslier and Picard 2002†).
- **After the refutation.** The working note *Maximal Lottery-Lotteries after the
  Counterexample* (`notes/consistency/maximal-lottery-lotteries.md`) connects the problem to
  electoral competition, where existence for diffuse electorates (no positive mass of
  voters indifferent between two given lotteries) is a theorem of Kramer (1978), and
  gives a short proof of it. For finite electorates without indifferences between candidates it proves
  that the limit of grid solutions can be beaten only by a pure candidate, and that it is
  maximal if it has no atoms away from the candidates; whether that always holds is open.
  Its statements are checked in Lean: Lemmas 1 and 4 and the counterexample
  (`lean/Consistency/LotteryLotteries.lean`), Proposition 2 and Corollary 3 (`lean/Consistency/LotteryLimits.lean`),
  Theorem 8 in a wider form (`lean/Consistency/LotteryDiffuse.lean`), Proposition 5, Corollary 6 and
  Theorem 7 (`lean/Consistency/LotterySupport.lean`). No target remains from that note.

### 3.3 Bargaining from a random-dictator point (thread G)

- **Sources.** Garrabrant, [Geometric Rationality](https://www.lesswrong.com/s/4hmf7rdfuXDJkxhfg):
  Nash bargaining as maximizing the geometric expectation of utility over
  uncertainty about which participant one is; the author states that this
  rejects the von Neumann–Morgenstern axioms. Diffractor,
  [Unifying Bargaining](https://www.lesswrong.com/posts/vJ7ggyjuP4u2yHNcP/threat-resistant-bargaining-megapost-introducing-the-rose):
  the ROSE value, a bargaining solution meant to resist threats, required to be
  at least as good for everyone as the random-dictator point. Precision:
  Garrabrant's is conceptual with exact examples; Diffractor's has a formula
  for two players, with uniqueness failing and the n-player case open by the
  author's account.
- **Connection.** CORE's call game is solved in Lean with every equilibrium one
  Raiffa step (`CallGame.lean`). These sources propose other solutions from the
  same disagreement point. The threat-resistance condition is aimed at exactly
  the weakness of 3.1.
- **Targets.** (1) Compare the call game's values with the Nash bargaining
  solution from the random-dictator point, on a line and in the examples of
  *CORE and the Formal Results*. (2) State the two-player ROSE value and its
  claimed properties in Lean; they are unverified.

### 3.4 Payor's lemma (T6, thread D)

- **Source.** Critch, [Modal Fixpoint Cooperation without Löb's Theorem](https://www.lesswrong.com/posts/2WpPRrqrFQa6n2x3W/modal-fixpoint-cooperation-without-loeb-s-theorem);
  [a Kripke-frame proof](https://www.lesswrong.com/posts/LaCP6WyNzX8kiZn3w/payorian-cooperation-is-easy-with-kripke-frames);
  [a probabilistic version](https://www.lesswrong.com/posts/wmJT2j3rdT8ngFkPN/self-referential-probabilistic-logic-admits-the-payor-s).
  Precision: full proofs.
- **Statement.** If ⊢ □(□x → x) → x then ⊢ x. It uses only necessitation and
  distribution, so it holds in every normal modal logic, and it yields
  cooperation in a group of any size without constructing an auxiliary
  fixed-point sentence.
- **Status.** Lean: proved in `lean/Alignment/GroupCooperation.lean` (`payor`, `group_payor`),
  with the group form and consent of all; used in *Cooperation and Regard*,
  Section 3.1e.
- **Use.** This is the cheapest entry into 2.1: the lemma is a few lines, and
  the group version speaks about n participants agreeing, which is the
  project's setting, where Löbian cooperation is usually stated for two.

### 3.5 One agent as a parliament (thread B, T4)

- **Source.** Bostrom's parliamentary model of moral uncertainty; Newberry and
  Ord, [FHI Technical Report 2021-2](https://fhi.web.ox.ac.uk/files/parliamentary-approach-moral-uncertainty.pdf),
  which recommends proportional chances voting and notes that the approach
  inherits intransitivity across decisions. Precision: semi-formal.
- **Connection (interpretation).** Moral theories are the participants, credences
  their weights, and proportional chances voting is the random ballot. The
  roadmap's recursion for voters who are themselves composed applies with a
  single person as the electorate. Theorem 6 would then say that the delegates'
  negotiation carries the strategic barrier and the fallback does not.
- **Target.** State proportional chances voting with negotiation as a game form
  with lotteries and check that the hypotheses of Theorem 6 hold.

### 3.6 Aggregation with different priors (adds to 2.2)

- **Source.** Critch and Russell, [Servant of Many Masters](https://arxiv.org/abs/1711.00363);
  Desai, Critch and Russell (NeurIPS 2018). Precision: theorems.
- **Statement.** For principals with different priors, a Pareto optimal policy
  is not a fixed weighted sum of utilities. The weight of each principal
  shifts over time in proportion to how well that principal's beliefs
  predicted the observations.
- **Connection.** This is a constructive companion to Mongin's impossibility,
  and it places the obstruction in time, as T3 asks: the aggregate has a
  definite state at every moment and no fixed weights.

### 3.7 Precise but far, or near but not yet precise

- Precise, Lean [not found], far from the project: logical induction; Cartesian
  frames†; finite factored sets† (all Garrabrant et al.).
- Near the project, not yet precise: the [commitment races problem](https://www.lesswrong.com/posts/brXr7PJ2W4Na2EW2q/the-commitment-races-problem),
  whose author calls its definition fuzzy; updateless decision theory and its
  open problems. These concern agents that bind themselves before others do,
  which is T3 and T6, but there is no agreed statement to formalize.

## 4. Further from the project

Listed for completeness; none is recommended here.

| Topic | Precise content | Lean |
|---|---|---|
| Coherence arguments | Savage, Bolker–Jeffrey†, Dutch book, money pumps, with assumptions explicit. [Thornley](https://www.elliott-thornley.com/src/writing/there-are-no-coherence-theorems/) disputes what they show. | [vNM found](https://arxiv.org/abs/2506.07066); rest [not found] |
| Natural latents | [Wentworth and Lorell](https://arxiv.org/abs/2509.03780); the approximate case lacks explicit error bounds | [not found] |
| Compact proofs about networks | [Gross et al.](https://arxiv.org/abs/2406.11779) | computer-assisted, not Lean† |
| Singular learning theory | Watanabe's free-energy asymptotics | [not found] |

## 5. Literature not cited here that may bear on the notes

- [Localizing preference aggregation conflicts with sheaves](https://arxiv.org/abs/2512.02416):
  an incompatibility index on a comparison graph, compared with the Hodge
  cohomology of thread F. Not read.
- Brandl, Brandt, Eberl and Geist: efficiency and strategy-proofness for
  lotteries are incompatible, [proved by SMT](https://arxiv.org/abs/1604.05692)
  and verified in Isabelle. Relevant to T5.
- [Survey of Lawvere's fixed-point theorem](https://arxiv.org/abs/2503.13536),
  with a section on what a formalization of it establishes.

## 6. Scope

- Sections 2 to 4 rest on abstracts, search summaries and single posts, not on reading the
  papers. Each connection marked (interpretation) should be checked against the
  source before it is used.
- Left out: complexity-theoretic results on debate and oversight; heuristic
  arguments; anything empirical.
