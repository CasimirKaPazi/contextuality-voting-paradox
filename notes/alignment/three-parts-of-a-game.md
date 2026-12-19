# The Three Parts of a Game

*Working note for key question 3 of the alignment roadmap and thread T7, and for the division into three cases (a common aim, opposed positions, a mixture) that the overview names as the next thing to work out. It takes the first step proposed in* Outside Work and Possible Lean Targets, *Section 2.7: the decomposition of a game into a potential part, a harmonic part and a part without strategic effect (Candogan, Menache, Ozdaglar and Parrilo 2011, read for the definitions, formula (31) and Theorem 5.4) is computed for games that occur in the notes. The result corrects the reading with which that section starts. The harmonic part is not "the conflict" and the potential part is not "the common interest": the prisoner's dilemma has no harmonic part at all. Each of the three parts does correspond to something this project already has. Propositions 1 to 7 are proved here; 1, 2, 6 and 7 are checked in Lean as far as stated (`lean/Alignment/GameParts.lean`), all by computation (`scripts/strategy/game_parts.py`). Sections 4 and 5 are interpretation where marked.*

## 1. The decomposition

A finite game gives every participant a payoff at every profile of choices. Three kinds of game:

- **Without strategic effect:** each participant's payoff depends only on what the others choose. Nobody can change her own payoff.
- **Potential:** there is one function φ of the profile such that whenever one participant changes her choice, her payoff changes by as much as φ. Play that follows gains climbs φ and comes to rest.
- **Harmonic:** at every profile, the gains of all changes by single participants add up to zero. There is generically no profile at rest, and drawing every choice uniformly is an equilibrium.

Every game is the sum of one of each kind, uniquely once the last two are normalised (each participant's payoff averages to zero over her own choices). *(Cited.)* The part without strategic effect of a participant is her payoff averaged over her own choices: what the others' choices do to her, whatever she does.

## 2. Four games from the notes

**Proposition 1 (the game of majority margins).** Two players each name a candidate, and the one whose candidate a majority prefers is paid the margin by the other. This is the game whose equilibrium is the maximal lottery and whose fictitious play is the leader rule with remembered polls (*The Leader Rule with Memory as Fictitious Play*). Write β(i) for the mean margin of candidate i against all candidates, its Borda score up to scale, and c(i, j) = m(i, j) − (β(i) − β(j)) for the cyclic part of the margins. Then:
- the potential part is the game in which each player is paid the Borda score of her own candidate, whatever the other names; its potential is β(i) + β(j), and it has a dominant choice, the Borda winner;
- the harmonic part is the same game played with the cyclic part c in place of the margins; in it every candidate is paid zero against a uniformly drawn one.

*(Proved, from formula (31) of the paper. Lean, `normalised_eq`, `borda_potential`, `cyc_row_sum`, `cyc_harmonic`, `cyc_uniform`, for the properties of the two games; that they are the two parts follows from the uniqueness in the paper, which is not formalised. Computed on 300 random electorates.)*

So the splitting of majority margins into a gradient and a cyclic part, which the notes use for the Condorcet paradox (*Where the Symmetry Goes*, Section 6; *A Map of Voting Paradoxes*), is this decomposition for the game behind the maximal lottery. Borda's rule is the equilibrium of the potential part alone, the uniform lottery that of the harmonic part alone, and the maximal lottery that of their sum. The division averages over the candidates uniformly. Taken with a lottery p in place of the uniform one, the potential part pays the margin against p and the harmonic part leaves p in place; the maximal lottery is the p for which the potential part vanishes on the support (*The Maximal Lottery as a Model of a Loop*, Proposition 7; proved there by hand).

**Proposition 2 (the random ballot).** Let sides with shares w name options, and let the outcome be the option named by a side drawn with its share. For any utilities, the game has no harmonic part: each side's payoff is its share times the utility of what it names, plus a term that depends on the others alone. The first is a potential game with a dominant choice, the second has no strategic effect. The same holds for every procedure in which the lottery over outcomes is a sum of terms each depending on one participant's choice. *(Proved; immediate. Lean, `separable_potential`, for two players, and `ballot_separable`, `ballot_potential` for the random ballot with any number of sides. Computed on 50 random cases.)*

**Proposition 3 (the prisoner's dilemma).** Every symmetric game of two players with two choices has no harmonic part. In the prisoner's dilemma with payoffs T > R > P > S, the potential part pays for defecting, (T − R)/2 against a cooperator and (P − S)/2 against a defector, and the part without strategic effect pays each player (R + T − S − P)/2 more when the other cooperates. Mutual cooperation is better for both than mutual defection because the second is larger than the first where it counts: R > P. *(Proved from formula (31): with normalised payoffs [[x, y], [−x, −y]] for the row player and the transpose for the column player, D and Γ of the formula are equal. Computed for one dilemma and 200 random symmetric games.)*

**Proposition 4 (being outvoted).** In a vote between two options by two sides under majority, the larger side decides. The smaller side's payoff is entirely in the part without strategic effect. *(Immediate; computed.)*

**Three sides, any two of which outnumber the third** *(computed)*. Sides of 40, 35 and 25 per cent each name one of three options. Shares of the three parts in the squared size of the payoffs:

| preferences | rule | without strategic effect | potential | harmonic |
|---|---|---|---|---|
| a cycle (a b c, b c a, c a b) | random ballot | 0.67 | 0.33 | 0 |
| | plurality | 0.48 | 0.24 | 0.28 |
| two ends and a middle (a b c, c b a, b first) | random ballot | 0.62 | 0.38 | 0 |
| | plurality | 0.46 | 0.30 | 0.24 |
| all agree (a b c) | random ballot | 0.67 | 0.33 | 0 |
| | plurality | 0.48 | 0.52 | 0 |

Under plurality a harmonic part appears, in the three patterns of preferences computed, as soon as the sides disagree, and not only when the preferences form a cycle. Under the random ballot it is zero whatever the sides want (Proposition 2).

**Proposition 5 (floors).** Call a participant's floor what she can secure, with a lottery over her own choices, whatever the others do.
(a) Her part without strategic effect is her payoff when she draws her own choice uniformly. So her floor is at least the least value of that part, and exceeds it by what her own choice can safely add.
(b) Under the random ballot, a side with share w and utilities between a worst value and a best value has the floor w · best + (1 − w) · worst. This is the least value of its part without strategic effect plus w · (best − mean): the excess is the side's share times what its own choice is worth.
(c) Under plurality among three sides of which any two outnumber the third, every side's floor is its worst outcome, and equals the least value of its part without strategic effect: the other two can name it together.
*(Proved; (a) because a uniform draw is one of her lotteries, (b) from Proposition 2, (c) as stated. Computed on 60 random cases. Checked in Lean, `lean/Alignment/GameParts.lean`, for any number of sides and options, with the floor as the largest value that one of her lotteries secures against every choice of the others: `floor_ge_still`, `ballot_floor`, `plurality_floor`. Part (c) holds there more widely than stated: for any number of sides and any rule for ties, the floor of a side with less than half the share is its worst outcome.)*

On the cyclic preferences of the table, with shares 40, 35 and 25 per cent and utilities 1, ½, 0: under the random ballot the floors are 0.40, 0.35 and 0.25, against least values 0.20, 0.175 and 0.125 of the parts without strategic effect; under plurality all six numbers are 0.

## 3. What the first step shows

The step proposed was to compare the size of the harmonic part with where consent reaches an agreement and where the strategic vote settles.

- **Where consent reaches an agreement, the harmonic part is not what matters.** In the dilemma it is zero. The dilemma put to a vote (*When the Refusal of Takeover Is Forced*, Proposition 8) reaches cooperation under consent for shares up to (R − S)/(T − S), a condition on payoffs that the decomposition places in the potential part and the part without strategic effect together.
- **Where the strategic vote settles, it is what matters.** In the game of margins the harmonic part is the cyclic part of the margins. With none, the Borda winner is a Condorcet winner and play rests on it. A Condorcet winner can exist with a harmonic part present and need not be the Borda winner (in 25 of 256 random electorates with a Condorcet winner it is not), so the size alone does not decide whether play rests on one candidate; whether the harmonic part reverses the order that the potential part gives does.

## 4. A reading: three parts, three things the project already has

*(Interpretation.)*

- **The harmonic part is the loop without section.** It is where gains circulate, where no profile rests and where the resting point is a lottery one level up, the uniform one. In the game of margins it is the Condorcet cycle. This is the first row of the table of *Runs, Models and Grounds of a Loop*, Section 8. The strategy-proof fallback of this project, the random ballot, is a procedure without harmonic part for every electorate (Proposition 2); plurality has one as soon as sides disagree.
- **The potential part is what settles by itself,** with one resting point or several. It is not the common interest: in the dilemma it is the incentive to defect. With several resting points it is the loop with several sections, and which is reached is a matter of the ground.
- **The part without strategic effect is what the others do to a participant:** her payoff if she chooses blindly. It has no bearing on what anyone chooses, and it carries two things this project is about. One is being outvoted: under majority the smaller side's whole payoff is there (Proposition 4). The other is the gain from agreement: in the dilemma the reason to cooperate is there and the reason to defect is in the potential part (Proposition 3). Play, which follows the first two parts, cannot see it. Consent can: an agreement is an exchange in which each gives up something in her own potential part for something in the part that only the others control.
- **A floor is the part of a participant's payoff that is her own and safe.** It is not a bound on what the others can do to her: under the random ballot the others can still give a side its worst with all of their weight. What the random ballot secures is a term that depends on the side's own choice alone, of size equal to its share, and that term is the floor above the worst case (Proposition 5). The proportional share is, exactly, the weight of a side's own choice in its own payoff. Plurality gives a side that is not a majority no such term, and its floor is the worst outcome. So the two halves of "what can be built" sit in two parts: the floor in a potential part with a dominant choice that belongs to each participant, and improvement by consent in the part without strategic effect.

The three cases of the overview are then not the three parts. A common aim is a potential game whose potential is also what everyone is paid. Opposed positions with a safe move for each side are games without harmonic part, such as the random ballot. The mixture, in which each has to model the other's modelling, is where a harmonic part is present. And the question what participants can gain by agreement cuts across all three, since it is asked of the part that the decomposition sets aside.

For thread T7 this suggests two numbers and not one: the share of the harmonic part, which says how far a procedure fails to settle and needs lotteries, and the weight of the part without strategic effect against the potential part, which says how much there is to gain by agreement and how much a participant can lose without having a say.

## 5. An open future, regard and consent

The overview's first case is that of participants who do not yet know their positions. Give this a degree. Let the positions be drawn afresh, uniformly, with probability θ after the choices are made. Each participant is then paid (1 − θ) times her own payoff plus θ times the mean payoff of all. With two participants this is the same as each giving the other's payoff the weight θ/2, the regard of *Cooperation and Regard*, Section 3.2, returned in kind.

**Proposition 6 (an open future).**
(a) The harmonic part of the game with openness θ is (1 − θ) times the harmonic part of the game. At θ = 1 there is none: everyone is paid the mean, the game has the mean as its potential, and a profile that maximises the total is at rest.
(b) What changes in a participant's incentive is this: to her own gain from a change of her choice, the game adds θ/n times the change that her choice makes to the payoffs of the others, and takes away the same fraction of her own. The change her choice makes to another's payoff contains that other's part without strategic effect, which before entered nobody's incentive.
(c) In the prisoner's dilemma, mutual cooperation is at rest exactly when θ ≥ 2(T − R)/(T − S). At θ = 1 this is 2R ≥ T + S: the condition under which two sides of equal size accept cooperation for certain in place of the random ballot (*When the Refusal of Takeover Is Forced*, Proposition 8 (3)).
*(Proved: (a) because the decomposition is linear and a game in which all are paid the same function is a potential game; (b) by writing out the payoff; (c) by comparing R with (1 − θ)T + θ(T + S)/2. Lean, `harmonic_scales`, `regard_cooperate_iff`, `veil_iff`: of (a) only that gains which add up to zero still do after every payoff is multiplied by a constant, at one profile; that a game in which all are paid the same function is a potential game is `common_potential`, with `openFuture_split` for the decomposition of the payoff with regard; (c) is. Computed on 60 random games and 2000 random dilemmas. With plurality among three sides and cyclic preferences the squared size of the harmonic part falls as (1 − θ)²: 1, 0.56, 0.25, 0.06, 0.)*

That the two conditions in (c) agree is no accident. The random ballot is the lottery over who decides; to be paid by it is to not know one's position. Accepting an agreement in place of the random ballot is preferring it to the veil.

**Proposition 7 (sides of unequal size).** Let two sides have shares p ≥ 1/2 and 1 − p, let positions be drawn by size with probability θ, and write b = (R − S)/(T − S), the threshold of Proposition 8 of *When the Refusal of Takeover Is Forced*.
(a) Cooperation is at rest for a member of a side exactly when the probability that she finds herself on the other side is at least 1 − b = (T − R)/(T − S). For the larger side that probability is θ(1 − p). With positions wholly open this is p ≤ b, the condition of Proposition 8 (3) there.
(b) For p > b, with positions wholly open, the lottery that is best for every member lets the larger side defect for certain. Under consent above the random ballot the larger side defects with a probability between (p − b)/(1 − b) and 1 − (1 − p)/b, and the upper end is below one for every p < 1. The range is not empty because 2R ≥ T + S, that is b ≥ 1/2.
*(Proved: (a) by comparing R with (1 − θ)T + θ(pT + (1 − p)S); (b) because pT + (1 − p)S > R exactly when p > b, and from the two conditions of acceptance. Lean, `sides_cooperate_iff`, `small_accepts_iff`, for (a) and for the upper end of the range in (b); the lower end is `large_accepts_iff`, and `range_nonempty` shows that for p below 1 the range is not empty exactly when b ≥ 1/2, so the condition is needed and not only enough. Computed on 3000 random cases.)*

So an open future and consent agree up to the threshold and part above it. Whoever does not know her position wants the larger total, and above the threshold the larger total is the larger side's defection: before positions are known the smaller side's loss is a risk that everyone shares and accepts. Under consent the smaller side keeps its share after positions are known, and that caps what the larger side can ask for at 1 − (1 − p)/b. The difference between the two is the persistent minority: an open future has none. This is what a majority can ask for under consent (key question 6 of the alignment roadmap) set against what it gets behind a veil.

*(Interpretation.)* So there are three ways in which the part without strategic effect, which play cannot see, comes to count:

| | what it does | what it needs |
|---|---|---|
| an open future | puts what a participant's choice does to others into her own incentive, because she may be one of them | that positions are in fact not yet known |
| regard | the same, because she gives their payoff weight | that the weight is returned (one-sided it hands the goal over) |
| consent | exchanges it: each gives up something of her own for something only the others control | a fallback that each can hold alone, the floor |

The first two change the game; the harmonic part shrinks in proportion and is gone when positions are wholly open or regard is equal. The third leaves the game as it is and works where positions are known and nobody regards anybody, which is the case the project argues from. This places the three cases of the overview on one scale, the openness θ: a common aim at θ = 1, the mixture between, and at θ = 0 opposed positions, where what is left is the floor and what consent can add to it.

For the mixed case with private information, key question 3 of the alignment roadmap, this suggests what is uncertain: not only whether an adviser is sound, but how open its own future is. An adviser who may yet find itself among those it advises has, to that degree, their aim. The model of *Advice When a Conflict of Interests Is Possible* has the two ends, a sound adviser and one whose interest is fixed. The scale between is worked out in Section 6a there: an adviser is sound exactly when the weight it gives the others is at least κ/(1 + κ), with κ what it gains for each unit they lose, a threshold that belongs to the decision and not to the size of the stake.

## 6. What is not shown

- The readings of Section 4 are not theorems. A first form of the reading of floors, as a bound on the part without strategic effect, was wrong and is replaced by Proposition 5: the floor is the least value of that part plus what the own choice safely adds. The rational floor of CORE, which holds against others who act rationally and so against fewer profiles, is not placed.
- The decomposition depends on the scale of each participant's utilities and treats them as comparable in size.
- Only small games are computed. The voting games are among sides that each name one option; games among many voters with ballots, and the dilemma put to a vote as a game among the members, are not.
- What learning does in each part (the second group of outside results in Section 2.7) is not taken up; for the game of margins it is the convergence question of key question 1 of the main roadmap.
- Lean has the properties of the two games of Proposition 1, the potential of Proposition 2 and the algebra of Proposition 6, not the decomposition theorem.
- Proposition 7 treats two sides whose members act as one. Whether its bounds on what the larger side can ask for coincide with those already in the notes for key question 6 was not compared line by line.

## References

- Candogan, O., Menache, I., Ozdaglar, A. and Parrilo, P. A. (2011). Flows and decompositions of games: harmonic and potential games. *Mathematics of Operations Research* 36(3), 474–503. arXiv:1005.2405. Read for the definitions, the decomposition, formula (31) for games of two players and Theorem 5.4.
- *Outside Work and Possible Lean Targets*; *The Leader Rule with Memory as Fictitious Play*; *Where the Symmetry Goes*; *A Map of Voting Paradoxes*; *When the Refusal of Takeover Is Forced*; *Runs, Models and Grounds of a Loop* (working notes, this repository).
