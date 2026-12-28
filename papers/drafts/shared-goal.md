---
title: "A Shared Goal Cannot Be Defined from Inside"
subtitle: "What every procedure for finding one has to bring in from outside (draft)"
author: "Kōmyō (Hiveism) and Claude (Anthropic)"
date: 2026-12-28
abstract: |
  Alignment is often posed as the search for the goal that an AI system, or everyone, should follow. We ask what it would take to define such a goal if those who share it are to apply the definition themselves. It would be a procedure in which each can find her part from what she wants, without having to guess what the others will do. Gibbard's theorem on voting says that with three or more possible outcomes no procedure is like this unless one participant decides alone. We add that the guess cannot be handed to a program: there are opponents against whom no program finds the right answer, by an argument of the kind used for the halting problem. Both hold for procedures that revise themselves, without a bound on the number of revisions, as long as they always come to an end. The ways out that we know of all bring in something that the participants' answers do not supply: a person who decides, a question already cut down to two answers, a limit on what may be wanted, a draw of lots, or knowledge about the others. So the best outcome may well exist, and even be plain to somebody looking on. What cannot be had is a definition of it that the participants could apply by themselves, without a cost of this kind.
documentclass: article
mainfont: "Libertinus Serif"
mainfontoptions:
  - FallbackFonts={DejaVu Sans}
---

*Draft, December 2026. The theorems are cited or proved in the text; Section 7 says what is checked in the Lean proof assistant. What is interpretation is marked. Paths refer to the repository github.com/CasimirKaPazi/contextuality-voting-paradox.*

## 1. The question

Which goal should an AI system be given? The question assumes that there is a goal to give. Perhaps it is what people want, on the whole; or what they would want if they knew more; or what a constitution says that they have agreed on. Each of these has to be found out from the people concerned, and they have different aims. They will answer with those aims in mind.

Take a small case. Ann, Ben and Cem choose between a, b and c. Each names one, the one named most often is taken, and if all three differ, Ann's is taken. Cem likes a best, then b, then c. What should he name?

| Cem names | if Ann and Ben name | the outcome is | he could have had |
|---|---|---|---|
| a | c and b | c | b, by naming b |
| b | c and a | c | a, by naming a |
| c | c and b | c | b, by naming b |

No answer is right whatever the others do. Cem has to guess.

The guesses decide more than his own success. Let Ann want c most, and name it. Let Ben like b best, then a, then c. If Ben and Cem expect each other to name b, both name b, and b is taken. If they expect each other to name a, both name a, and a is taken. In either case each of them has done the best he could. So the same three people with the same wishes arrive at b or at a, and which of the two depends on what they expect of one another. What do the three want together? The procedure does not say. It returns what they want mixed with what they guess.

This is not a flaw of this way of voting. This paper says how far it reaches, why it cannot be repaired by thinking harder or by changing the rules on the way, and what the ways out have in common.

## 2. What a definition would be

A goal that is shared has to be settled somehow among those who share it. We assume that this happens by a **procedure**, a fixed way in which what the participants do leads to an outcome.

- There are finitely many *participants*, and finitely many *outcomes* that can come about.
- A participant's *strategy* says what she does in every situation that the procedure can bring her into. Filling in a ballot is one case, a long negotiation in turns is another.
- The procedure assigns an outcome to every combination of strategies.

The assumption is a wide one. Votes, markets, negotiations, courts, and training on people's judgments are procedures in this sense. So is a system that never asks and only watches what people do, if what they do can change the result.

A participant has a *preference*, an order of the outcomes in which some may be equally good. A strategy is a *best reply* to what the others do if no other strategy would have given her a better outcome. It is *always right* if it is a best reply to everything that the others might do. A participant *decides alone* if for every outcome she has a strategy that brings it about whatever the others do.

We call a procedure a **definition from inside** if every participant, whatever her preference, has a strategy that is always right. Then each can find her part from what she wants, and the outcome follows from what they want. If this fails, the procedure still returns something, but, as in the example, not something that their wishes settle. The missing part comes from their guesses about one another.

## 3. Two theorems

**Theorem 1 (Gibbard 1973).** In a definition from inside with at least three outcomes, one participant decides alone.

So wherever a decision between three or more outcomes is really shared, somebody has to guess at some preference. Could the guess be replaced by reasoning, if one reasons well enough?

Let every participant use a *program* to find her strategy. Each program is given the programs of all participants, so nothing is hidden, and it returns a strategy. Where a strategy is too long to be written out as a list, it is returned as a program as well.

**Theorem 2.** Let a procedure have at least three outcomes, let it be carried out by a rule that a program can follow, and let it come to an end whatever the participants do. Then one participant decides alone, or there are a participant, a preference of hers and programs for the others such that no program of hers succeeds: whichever she uses, it returns nothing, or it returns a strategy that is not a best reply to what the programs of the others return.

*Proof.* Suppose that nobody decides alone. By Theorem 1 there are a participant, call her Dana, and a preference for which no strategy is always right.

*Every strategy of Dana's can be refuted, and a refutation can be found.* Take any strategy s of hers. Since it is not always right, there are strategies of the others and another strategy s′ of hers with which she would have done better. So two plays show that s is wrong, one with s and one with s′. Both come to an end, so only finitely many moves of the others and of s′ occur in them. A program can look for such a pair. It goes through all finite lists of moves, each completed to a full strategy by some fixed move wherever the list says nothing. For each it carries out the two plays and compares the outcomes. Since a pair exists, the search ends.

*The others use this.* Let each of the others have the following program: run Dana's program, whichever it is, on the same input; if it returns a strategy s, search for a refutation of s as above, and return your own part of it. They all carry out the same search and find the same thing. So if Dana's program returns a strategy, the others return strategies to which it is not a best reply. ∎

The second step is the argument of the halting problem: a program is asked about something that contains the program, and that does the opposite of what it says. For games with finitely many strategies it is due to Canning (1992, Theorem 3), after Binmore (1987) and Anderlini (1990). The weight lies in Gibbard's theorem, which says that only a participant who decides alone keeps everyone out of Dana's position.

**Can Dana wait?** The others in the proof wait for Dana's answer. If she could wait for theirs instead, and were sure to get it, she would only have to reply to it. For finitely many strategies such a program exists and is right against all who are sure to answer (Canning 1992, Theorem 4). But it is not itself sure to answer. If everybody waits for the others, nobody returns anything. So the guess can be taken from one participant by letting her go last, and it then falls to those who have to go first. An order of this kind is part of the procedure, and Theorem 1 applies to the procedure with it.

**Drawing lots in private** does not help. If the others know with which chances Dana draws, and not the result, then a draw is a best reply only where every strategy that it may pick is one. So it is always right only if each of them is, and then no draw was needed.

**What is not said.** For given strategies of the others there is a best reply, and for programs that all return something the outcome can be found by running them. Somebody who looks on from outside, whose own reasoning is not among the things to be predicted, meets no obstacle. Nor do the theorems say that things must go badly. In the example the outcome was one that two of three liked best or second best. They say that the procedure leaves something open which the participants cannot settle by reasoning.

## 4. Revision does not help

A natural answer is that no definition has to be final. If a procedure turns out badly, let the participants change it.

But a way of changing the procedure is part of the procedure. If first a rule is chosen and then applied, a strategy consists of what to do in the choice of the rule, and what to do under each rule that may be chosen. The two stages together assign an outcome to every combination of strategies, and the theorems apply to the whole. The same holds for three stages, or for a constitution with an article on its own amendment.

It also holds if nobody has fixed how many revisions there may be. Theorem 2 does not ask for a bound. It asks only that every course comes to an end at some point, however late. The participants may go on proposing new rules, and rules for choosing rules. If it is certain that this ends with an outcome, the whole was one procedure from the start.

What if it need not end? There are two cases.

- *Something happens in the meantime.* Things stay as they are while nothing is settled, and this is better for some than for others. Then not coming to an end is itself an outcome, and Theorem 1 applies. Theorem 2 carries over if there are finitely many strategies. For infinitely many we do not know, since a play that never ends cannot be recognised by carrying it out.
- *Nothing counts as the outcome.* Whatever is arrived at can be taken up again, always. Then no outcome is assigned to the strategies, and the theorems have nothing to say. But then there is no definition either.

Nor can one tell in general whether a given rule always comes to an end. A rule can be written so that it ends exactly when some given program does, and no program can tell of every other whether it ends (Turing 1936).

So a procedure that is sure to give an answer, with three or more possible, meets the theorems, and one that they do not reach gives no final answer. This is a reason to think of alignment as something that goes on between participants, and not as a target that a good enough procedure could fix once. *(Interpretation.)*

## 5. The ways out, and what they bring in

There are ways out, and they are used with good reason. The five that we know of have something in common: each brings in something that the participants' answers do not supply.

**One person decides.** Then nobody has to guess, and the goal is no longer shared.

**There are only two outcomes.** With two, naming the one you prefer is always right under majority vote, and with three or more voters nobody decides alone. So a question that is by its nature yes or no can be settled by a vote without any guessing. But most matters have more than two answers. Somebody has to cut them down to two, and that is a choice among many again.

**Not everything can be wanted.** A definition from inside has to work for every preference. Suppose that the outcomes lie on a line, and that everyone likes an outcome less the further it is from her favourite on either side. Then the middle one of the favourites can be taken, and naming one's true favourite is always right (Black 1948; Moulin 1980). Suppose that everything can be weighed in money, and that a sum is worth the same to a person however much she has. Then there are payments that make it always right to say what an outcome is worth to you (Vickrey 1961; Clarke 1971; Groves 1973). These work where the condition is met. The procedure itself does not establish that it is, and whoever wants something else does not fit into the form.

**Lots are drawn.** If a participant is drawn at random and her favourite is taken, naming one's favourite is always right, and nobody decides alone. The price is a different one. Let two people have opposite favourites, a and b. Let both value a third outcome c at 0.9, their own favourite at 1 and the other's at 0. The draw gives each of them 0.5 on average. Taking c would give each 0.9, and the draw never takes it. This is no accident. By a second theorem of Gibbard (1978, Corollary 2), if a procedure with lots, at least three outcomes and finitely many strategies always gives everyone a strategy that is always right, and one participant does not decide alone, then for some wishes it misses something that all would prefer.

**The others are not just anybody.** Theorem 2 lets the others be programs of any kind. Where it is known that they pursue their own ends, Dana's difficulty can remain, or disappear, depending on the procedure. More generally one can ask only that the participants' strategies fit together, each being a best reply to the others. Much more can then be reached (Maskin 1999). But each has to know enough about the others to find her part, and has to count on them to find theirs, as Ben and Cem had to.

| Way out | What it brings in | What it costs |
|---|---|---|
| one person decides | the person | the goal is not shared |
| only two outcomes | the question | somebody has cut it down |
| limits on what can be wanted | the limits | those who want something else are left out |
| lots | the draw | some agreements that all would prefer are missed |
| knowledge of the others | the knowledge | it holds only as far as they are as assumed |

## 6. What this means for alignment

*(Interpretation.)*

**Learning a goal from people's judgments.** That no single way of combining many people's judgments is fair in every respect has been pointed out with Arrow's theorem (Mishra 2023), and social choice has been proposed as a guide to choosing among the ways (Conitzer and others 2024). The point here is a further one. Even when a way is chosen, the answers that go into it come from people who care about the result and may know the rule. What comes out may be their guesses about one another as much as their wishes.

**What we would want if we knew more.** Coherent extrapolated volition (Yudkowsky 2004) asks for what people would want if they knew more and thought faster, as far as their wishes agree, and lets this also decide how it is to be worked out. On how a single person's wishes are to be extrapolated the theorems are silent. But where wishes differ and have to be brought together, a procedure is needed, and if those concerned can influence what goes into it, the theorems apply. That it may rewrite itself changes nothing, as long as it is sure to arrive somewhere.

**A system that knows what we want.** One could object that an able enough system would not depend on what people say or do. It would see what they want, and could take the outcome that is best for all by some measure. Nothing above excludes this. But such a system is not one of the participants, and its result does not come from anything they do. Somebody has chosen the measure, which says how one person's gain weighs against another's loss, and the others have to trust that it is followed. In the terms of the table this is the first way out.

So the words "from inside" matter. The best outcome may exist, and be as definite as it is whether a given program will ever stop. What cannot be had is a definition of it that those concerned can apply to themselves, and that

- settles more than a yes or no,
- takes them with whatever wishes they have,
- leaves nobody in charge and nothing to chance, and
- does not depend on their guesses about one another.

None of this says that it does not matter which procedure is used. The costs in the table are of different kinds, and some are easier to bear than others. A draw in which everyone has the same chance puts nobody in charge, and nobody's chance depends on guessing right. What it misses are agreements. Those can be sought before the draw. The whole is then a new procedure and guessing returns, but only over what is gained beyond the draw, if everyone can insist on it. Nor does any of this say that people cannot come to share a goal. They do so all the time. It says that they do so by dealing with one another, and that no procedure could have settled the matter for them beforehand.

## 7. Limits, and what is checked

**Limits.** That a shared goal has to be settled by a procedure is assumed. Preferences are fixed while it runs, so people who change their minds by talking to one another are not described. The outcomes are given in advance, so a deliberation in which somebody thinks of a possibility that was on no list is not covered. The theorems say that somebody at some preference is in Dana's position, and not how often this happens or how much is lost by it.

**In Lean.**

- *Theorem 1:* `lean/Strategy/Gibbard73.lean`, from Gibbard's definitions, for any number of strategies.
- *Theorem 2:* `lean/Alignment/UnboundedRevision.lean`, for procedures in stages without a bound on their number, with programs in the usual sense and the search of the proof. There, at every stage all participants act at once, and all see afterwards what was done. Strategies are those that a program can follow, also in "decides alone". That turns taken one after another are a special case is not spelled out there, and moves that stay hidden are covered by the proof above only. An abstract form for any single table of strategies, which assumes that the others can run Dana's program, is in `lean/Strategy/Dichotomy.lean`, and its application to rules that choose rules in `lean/Alignment/Composition.lean`.
- *Not in Lean:* the examples, the remarks after Theorem 2, the case of Section 4 in which a procedure need not end, and the ways out.

The case in which the others are known to pursue their own ends is worked out for two participants in the draft *Walls and Strategy*, and for procedures of two stages in the note *What Cannot Be Defined from Inside*, both in the same repository.

**Related work.** Koray (2000) asks which rules for choosing would choose themselves if put to the vote among other rules. Among those that respect unanimity and treat the options alike, only those in which one person decides always do. Tennenholtz (2004) asks for programs that do well against each other when each can read the other, and there cooperation becomes possible that is not possible otherwise. This does not conflict with Theorem 2, which is about one participant who wants to be right whatever the others are.

## References

Entries marked † are cited for known results and were not read for this paper; their details were looked up or are from memory.

- Anderlini, L. (1990). Some notes on Church's thesis and the theory of games. *Theory and Decision* 29, 19–52. †
- Binmore, K. (1987). Modeling rational players, part I. *Economics and Philosophy* 3, 179–214. †
- Black, D. (1948). On the rationale of group decision-making. *Journal of Political Economy* 56, 23–34. †
- Canning, D. (1992). Rationality, computability, and Nash equilibrium. *Econometrica* 60, 877–888.
- Clarke, E. H. (1971). Multipart pricing of public goods. *Public Choice* 11, 17–33. †
- Conitzer, V. and others (2024). Social choice should guide AI alignment in dealing with diverse human feedback. arXiv:2404.10271. †
- Gibbard, A. (1973). Manipulation of voting schemes: a general result. *Econometrica* 41, 587–601.
- Gibbard, A. (1978). Straightforwardness of game forms with lotteries as outcomes. *Econometrica* 46, 595–614.
- Groves, T. (1973). Incentives in teams. *Econometrica* 41, 617–631. †
- Koray, S. (2000). Self-selective social choice functions verify Arrow and Gibbard–Satterthwaite theorems. *Econometrica* 68, 981–996. †
- Maskin, E. (1999). Nash equilibrium and welfare optimality. *Review of Economic Studies* 66, 23–38. †
- Mishra, A. (2023). AI alignment and social choice: fundamental limitations and policy implications. arXiv:2310.16048. †
- Moulin, H. (1980). On strategy-proofness and single peakedness. *Public Choice* 35, 437–455. †
- Tennenholtz, M. (2004). Program equilibrium. *Games and Economic Behavior* 49, 363–373. †
- Turing, A. M. (1936). On computable numbers, with an application to the Entscheidungsproblem. *Proceedings of the London Mathematical Society* 42, 230–265. †
- Vickrey, W. (1961). Counterspeculation, auctions, and competitive sealed tenders. *Journal of Finance* 16, 8–37. †
- Yudkowsky, E. (2004). Coherent extrapolated volition. Machine Intelligence Research Institute. †
