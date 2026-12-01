# Outside work and possible Lean targets

Survey date: 2026-12-01. Status: candidates to explore, nothing here is started.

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
hypotheses (Gibbard 1978 Corollary 2; Ehlers, Peters and Storcken; Chein, Habib
and Maurer; Pfaffians) could be posted there as open formalization targets.
Whether any of these already exists elsewhere was not searched.

## 2. Targets that connect to the threads

### 2.1 Löbian cooperation: the fixed-point face of the diagonal (T6, thread D)

- **Outside result.** Programs that read each other's source can cooperate in
  the one-shot prisoner's dilemma by proof search: FairBot cooperates with
  FairBot by Löb's theorem; PrudentBot does so without being exploitable
  (Barasz et al. 2014†). A bounded version holds for proofs up to a length
  bound (Critch†). Simulation-based variants:
  [Oesterheld et al.](https://arxiv.org/abs/2412.14570).
- **Status.** Lean proof [not found]. Löb, Critch and this literature are not
  cited here; *Walls and Strategy* cites Tennenholtz only.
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

### 2.2 Aggregation under disagreeing beliefs, placed by level (T2)

- **Outside results.** Harsanyi (1955): Pareto plus expected utility gives a
  weighted sum. Mongin (1995): this fails when individuals differ in both
  beliefs and tastes. Gilboa, Samet and Schmeidler (2004): Pareto restricted to
  acts with agreed probabilities restores linear aggregation of both. Recent:
  [almost-objective uncertainty](https://onlinelibrary.wiley.com/doi/full/10.3982/TE5164),
  [when respecting all preferences is possible](https://arxiv.org/abs/2508.12542).
- **Status.** Lean [not found]. Mongin is not cited here.
- **Question.** Where does Mongin's impossibility sit in the four levels, and
  which exit is the restricted Pareto condition? "Spurious unanimity" is an
  agreement on an act that hides disagreement on every event, which has the
  shape of local sections that agree on an overlap without a common extension
  (interpretation). A finite example written as a scenario would decide the
  level, and is a small Lean target.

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

- **Situation.** The Lean roadmap sets aside the two exact searches behind
  Proposition 5′ and the count over all two-player forms as beyond what the
  kernel can check.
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
- **Target.** Parliamentarian CEV's baseline is CORE's fallback. Cederborg's
  objection is therefore a question about CORE: state it as a claim about
  bargaining from a random-dictator disagreement point when some preferences
  refer to others' losses, and decide which of CORE's floors survive. On a line
  with losses increasing in distance such preferences are excluded by the
  domain; the question is what happens beyond it.

### 3.2 Maximal lottery-lotteries: an open existence problem (T5, thread B)

- **Source.** Garrabrant's voting theory sequence (2022):
  [Maximal Lottery-Lotteries](https://www.lesswrong.com/posts/vwrNprXfEzeQ2cy3d/maximal-lottery-lotteries),
  [Open Problem in Voting Theory](https://www.lesswrong.com/posts/CAKZsP2v7SqqEExz9/open-problem-in-voting-theory).
  Precision: exact definitions, no proof.
- **Statement.** Voters have utilities in [0,1] on candidates. A
  lottery-lottery is a distribution over lotteries. A dominates B if, drawing a
  lottery from each and a voter at random, the voter is at least as likely to
  prefer the first in expected utility as the second. A maximal lottery-lottery
  dominates every other. **Open: does one always exist?**
- **Status.** Open since 2022. The author first claimed and then withdrew that
  the rule is consistent. A 2024 post titled "(Geometrically) Maximal
  Lottery-Lotteries Exist" is, according to Garrabrant's comment on it, a
  redefinition that amounts to the Nash bargaining solution, not a proof.
- **Connection.** `MaximalLotteries.lean` proves existence of maximal lotteries
  from Sion's minimax theorem. Here the comparison is still a symmetric
  zero-sum game, but on distributions over a continuum and with a payoff that
  jumps where a voter is indifferent, so the minimax theorem does not apply as
  it stands (interpretation; not checked against the sequence's own
  discussion). In the terms of *Where the Symmetry Goes* this asks whether the
  symmetry can be placed one level higher, in a lottery over lotteries.
- **Target.** Three candidates and two or three voter types: search for a
  maximal lottery-lottery or a certificate that none exists, then check it in
  Lean. Either outcome settles a published open problem.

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
- **Status.** Lean [not found].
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
