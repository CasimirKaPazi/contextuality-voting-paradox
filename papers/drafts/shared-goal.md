---
title: "A Shared Goal Cannot Be Defined from Inside"
subtitle: "What Every Procedure for Finding One Has to Bring In"
author: "Kōmyō (Hiveism) and Claude (Anthropic)"
date: 2026-12-28
abstract: |
  Alignment is often posed as the search for the goal that an AI system, or everyone, should follow. We ask what it would take to define such a goal if those who share it are to apply the definition themselves. It would be a procedure in which each participant can find their part from what they want, without having to guess what the others will do. Gibbard's theorem on voting says that with three or more possible outcomes no procedure is like this unless one participant decides alone. We add that the guess cannot be handed to a program: there are opponents against whom no program finds the right answer, by an argument of the kind used for the halting problem. Both results hold for procedures that revise themselves, without a bound on the number of revisions, as long as they always come to an end. The ways out that we know of all bring in something that the participants' answers do not supply: a person who decides, a question already cut down to two answers, a limit on what may be wanted, a draw of lots, or knowledge about the others. The best outcome may well exist, and even be plain to somebody looking on. What cannot be had is a definition of it that the participants could apply by themselves without a cost of this kind.
documentclass: article
mainfont: "Libertinus Serif"
mainfontoptions:
  - FallbackFonts={DejaVu Sans}
---

\newpage

\tableofcontents

\newpage

## 1. Introduction

Which goal should an AI system be given? The question assumes that there is a goal to give. Perhaps it is what people want, on the whole, or what they would want if they knew more, or what a constitution says that they have agreed on. Each of these has to be found out from the people concerned, and they have different aims. They will answer with those aims in mind.

This paper asks what it would take to define a shared goal if those who share it are to apply the definition themselves. We show that such a definition always needs something that the participants' own answers do not contain. Thinking harder does not supply it, and neither does changing the rules along the way.

### An example

Ann, Ben and Cem choose between $a$, $b$ and $c$. Each names one, the one named most often is taken, and if all three differ, Ann's is taken. Cem likes $a$ best, then $b$, then $c$. What should Cem name?

| Cem names | if Ann and Ben name | the outcome is | Cem could have had |
|---|---|---|---|
| $a$ | $c$ and $b$ | $c$ | $b$, by naming $b$ |
| $b$ | $c$ and $a$ | $c$ | $a$, by naming $a$ |
| $c$ | $c$ and $b$ | $c$ | $b$, by naming $b$ |

No answer is right whatever the others do, so Cem has to guess.

The guesses decide more than Cem's own success. Suppose that Ann wants $c$ most, and names it, and that Ben likes $b$ best, then $a$, then $c$. If Ben and Cem expect each other to name $b$, both name $b$, and $b$ is taken. If they expect each other to name $a$, both name $a$, and $a$ is taken. In either case each of the three has done the best they could, given what the others did. The same people with the same wishes arrive at $b$ or at $a$, and which of the two it is depends on what they expect of one another.

What do the three want together? The procedure does not say. It returns what they want mixed with what they guess. This is not a flaw of this particular way of voting, as the paper will show.

### Outline of the paper

Section 2 says what we mean by a procedure and by a definition from inside. Section 3 states the two theorems: where a decision is shared, somebody has to guess, and no program can take the guess from them. Section 4 shows that revising the rules does not help, however often it is done. Section 5 goes through the ways out and what each of them brings in. Section 6 is interpretation and applies the results to proposals for aligning AI systems. Section 7 states the limits and what has been checked by computer. Section 8 relates the results to existing work, Section 9 lists open problems, and Section 10 is a summary.

## 2. Procedures and definitions

A goal that is shared has to be settled somehow among those who share it. We assume that this happens by a **procedure**, a fixed way in which what the participants do leads to an outcome. The assumption is a wide one. Votes, markets, negotiations, courts, and training on people's judgments are procedures in this sense. So is a system that never asks and only watches what people do, if what they do can change the result.

Let $N = \{1, \dots, n\}$ be the participants and $X$ the finite set of outcomes that can come about. A **strategy** $s_i$ of participant $i$ says what $i$ does in every situation that the procedure can bring them into. Filling in a ballot is one case, and a long negotiation in turns is another. We write $S_i$ for the set of strategies of $i$, which may be infinite, and $s_{-i}$ for the strategies of all the others. The procedure is a function $g$ that assigns an outcome $g(s_i, s_{-i})$ in $X$ to every combination of strategies.

Each participant $i$ has a **preference** $\succsim_i$, an order of the outcomes in which some may be equally good. A strategy $s_i$ is a **best reply** to $s_{-i}$ if

$$g(s_i, s_{-i}) \succsim_i g(s'_i, s_{-i}) \quad \text{for every } s'_i \in S_i.$$

It is **always right** if it is a best reply to every $s_{-i}$. Participant $i$ **decides alone** if for every outcome $x$ in $X$ there is a strategy $s_i$ with $g(s_i, s_{-i}) = x$ for every $s_{-i}$.

**Definition.** A procedure is a *definition from inside* if every participant, whatever their preference, has a strategy that is always right.

In a definition from inside, each participant can find their part from what they want, and the outcome follows from what they all want. If the condition fails, the procedure still returns something. But, as in the example, it need not be something that their wishes settle. The missing part comes from their guesses about one another.

## 3. Two theorems

### 3.1 Somebody has to guess

**Theorem 1 (Gibbard 1973).** In a definition from inside with $|X| \geq 3$, one participant decides alone.

Wherever a decision between three or more outcomes is really shared, then, there are a participant and a preference for which no strategy is always right. Could the guess be replaced by reasoning, if one reasons well enough?

### 3.2 No program can take the guess away

Let every participant use a program to find their strategy. The program $M_i$ of participant $i$ is given the programs $(M_1, \dots, M_n)$ of all participants, so that nothing is hidden from it, and it returns a strategy in $S_i$ or never returns. Where a strategy is too long to be written out as a list, it is returned as a program as well.

**Theorem 2 (No program succeeds).** Let $|X| \geq 3$, let $g$ be carried out by a rule that a program can follow, and let every play come to an end. If nobody decides alone, there are a participant $i$, a preference $\succsim_i$ and programs $M_j$ for all $j \neq i$ such that every program $M_i$ fails: it returns nothing, or it returns a strategy that is not a best reply to the strategies that the programs $M_j$ return.

*Proof.* By Theorem 1 there are a participant $i$ and a preference $\succsim_i$ for which no strategy is always right. We first show that every strategy $s_i$ can be refuted, and that a refutation can be found. Since $s_i$ is not always right, there are $s_{-i}$ and $s'_i$ with

$$g(s'_i, s_{-i}) \succ_i g(s_i, s_{-i}).$$

These are two plays, and both come to an end. Only finitely many moves of $s_{-i}$ and of $s'_i$ occur in them, so both can be replaced by strategies that are given by a finite list of moves and make some fixed move wherever the list says nothing. A program can go through all pairs of such strategies, carry out the two plays for each, and compare the outcomes. Since a pair with the property exists, the search ends.

Now let $M_j$, for every $j \neq i$, be the following program: run $M_i$, whichever program it is, on the same input; if it returns a strategy $s_i$, search for a refutation $(s'_i, s_{-i})$ of $s_i$ as above, and return $s_j$. All of them carry out the same search and find the same refutation. If $M_i$ returns $s_i$, the others therefore return $s_{-i}$, to which $s_i$ is not a best reply. $\square$

The second step is the argument of the halting problem. A program is asked about something that contains the program and does the opposite of what it says. For games with finitely many strategies the step is due to Canning (1992, Theorem 3), after Binmore (1987) and Anderlini (1990). The weight lies in Gibbard's theorem, which says that with three or more outcomes nothing but a participant who decides alone keeps everyone out of the position of $i$.

### 3.3 Waiting, and drawing lots

In the proof the others wait for the answer of $i$. If $i$ could wait for theirs instead, and were sure to get it, $i$ would only have to reply to it. With finitely many strategies such a program exists, and it is right against everyone who is sure to answer (Canning 1992, Theorem 4). But it is not itself sure to answer. If everybody waits for the others, nobody returns anything. Letting one participant go last takes the guess from them and leaves it with those who have to go first. An order of this kind is part of the procedure, and Theorem 1 applies to the procedure with it.

Drawing lots in private does not help either. Suppose that the others know the chances with which $i$ draws, and not the result, and that $i$ judges by expected utility. A draw is then a best reply to $s_{-i}$ only if every strategy that it may pick is one. It is always right only if each of these strategies is, and in that case no draw was needed.

### 3.4 What the theorems do not say

For given strategies of the others there is a best reply, and for programs that all return something the outcome can be found by running them. Somebody who looks on from outside, whose own reasoning is not among the things to be predicted, meets no obstacle of this kind. Nor do the theorems say that things must go badly. In the example, the outcome was one that two of the three liked best or second best. What the theorems say is that the procedure leaves something open which the participants cannot settle by reasoning.

## 4. Revision does not help

### 4.1 Changing the rules is part of the rules

A natural answer is that no definition has to be final. If a procedure turns out badly, the participants can change it.

But a way of changing the procedure is part of the procedure. Suppose that a rule is first chosen by a procedure $h$ and then applied, and let $g_r$ be the procedure under rule $r$. A strategy of $i$ consists of a strategy $t_i$ in $h$ and a strategy $s_i^r$ for every rule $r$ that may be chosen. The two stages together are the procedure

$$g(t, s) = g_r(s^r) \quad \text{with } r = h(t),$$

and the theorems apply to the whole. The same holds for three stages, or for a constitution with an article on its own amendment.

It also holds if nobody has fixed how many revisions there may be. Theorem 2 does not ask for a bound. It asks only that every play comes to an end at some point, however late. The participants may go on proposing new rules, and rules for choosing rules. If it is certain that this ends with an outcome, the whole was one procedure from the start.

### 4.2 Procedures that need not end

If the procedure need not end, there are two cases. In the first, something happens in the meantime. Things stay as they are while nothing is settled, and this is better for some than for others. Then not coming to an end is itself an outcome in $X$, and Theorem 1 applies. Theorem 2 carries over if there are finitely many strategies. For infinitely many we leave the question open, since a play that never ends cannot be recognised by carrying it out.

In the second case nothing counts as the outcome, because whatever is arrived at can always be taken up again. Then there is no function $g$, and the theorems have nothing to say. But then there is no definition either.

Nor can one tell in general whether a given rule always comes to an end. A rule can be written so that it ends exactly when some given program does, and no program can tell of every other whether it ends (Turing 1936).

A procedure that is sure to give an answer, with three or more possible, therefore meets the theorems, and one that they do not reach gives no final answer. We take this as a reason to think of alignment as something that goes on between participants, and not as a target that a good enough procedure could fix once.

## 5. The ways out, and what they bring in

There are ways out, and they are used with good reason. The five that we know of have something in common. Each brings in something that the participants' answers do not supply.

### 5.1 One person decides

If one participant decides alone, nobody has to guess, and the goal is no longer shared.

### 5.2 Only two outcomes

If $|X| = 2$, naming the outcome one prefers is always right under majority vote, and with $n \geq 3$ nobody decides alone. A question that is by its nature yes or no can therefore be settled by a vote without any guessing. But most matters have more than two answers. Somebody has to cut them down to two, and that is a choice among many again.

### 5.3 Limits on what can be wanted

A definition from inside has to work for every preference. Where preferences are known to be of a limited kind, more is possible. Suppose that the outcomes lie on a line, and that everyone likes an outcome less the further it is from their favourite on either side. Then the median of the favourites can be taken, and naming one's true favourite is always right (Black 1948; Moulin 1980). Suppose instead that everything can be weighed in money, and that a sum is worth the same to a person however much they have. Then there are payments that make it always right to say what an outcome is worth to oneself (Vickrey 1961; Clarke 1971; Groves 1973).

These procedures work where their condition is met. They do not themselves establish that it is met, and whoever wants something else does not fit into the form.

### 5.4 A draw of lots

If a participant is drawn at random and their favourite is taken, naming one's favourite is always right, and nobody decides alone. The price is a different one. Let two people have the utilities

$$u_1(a) = 1, \quad u_1(b) = 0, \quad u_1(c) = 0.9, \qquad u_2(a) = 0, \quad u_2(b) = 1, \quad u_2(c) = 0.9.$$

The draw gives each of them $\tfrac{1}{2}$ in expectation. Taking $c$ would give each $0.9$, and the draw never takes it.

This is no accident. Consider procedures with lots, at least three outcomes and finitely many strategies, in which everyone always has a strategy that is always right. By a second theorem of Gibbard (1978, Corollary 2), either one participant decides alone, or for some utilities the procedure misses a lottery that all would prefer.

### 5.5 Knowledge about the others

Theorem 2 lets the others be programs of any kind. Where it is known that they pursue their own ends, the difficulty can remain or disappear, depending on the procedure. More generally, one can ask only that the participants' strategies fit together, each $s_i$ being a best reply to $s_{-i}$. Much more can then be reached (Maskin 1999). But each participant has to know enough about the others to find their own part, and has to count on them to find theirs, as Ben and Cem had to.

### 5.6 The ways out compared

| Way out | What it brings in | What it costs |
|---|---|---|
| One person decides | the person | the goal is not shared |
| Only two outcomes | the question | somebody has cut it down |
| Limits on what can be wanted | the limits | those who want something else are left out |
| A draw of lots | the draw | some agreements that all would prefer are missed |
| Knowledge about the others | the knowledge | it holds only as far as they are as assumed |

## 6. Interpretation: what this means for alignment

The theorems are about procedures. This section applies them to proposals for aligning AI systems, and what it says is interpretation.

### 6.1 Learning a goal from people's judgments

That no single way of combining many people's judgments is fair in every respect has been pointed out with Arrow's theorem (Mishra 2023), and social choice has been proposed as a guide to choosing among the ways (Conitzer et al. 2024). The point here is a further one. Even when a way is chosen, the answers that go into it come from people who care about the result and may know the rule. What comes out may be their guesses about one another as much as their wishes.

### 6.2 What we would want if we knew more

Coherent extrapolated volition (Yudkowsky 2004) asks for what people would want if they knew more and thought faster, as far as their wishes agree, and lets this also decide how it is to be worked out. On how a single person's wishes are to be extrapolated the theorems are silent. But where wishes differ and have to be brought together, a procedure is needed, and if those concerned can influence what goes into it, the theorems apply. That it may rewrite itself changes nothing, as long as it is sure to arrive somewhere.

### 6.3 A system that knows what we want

One could object that an able enough system would not depend on what people say or do. It would see what they want, and could take the outcome that is best for all by some measure. Nothing above excludes this. But such a system is not one of the participants, and its result does not come from anything they do. Somebody has chosen the measure, which says how one person's gain weighs against another's loss, and the others have to trust that it is followed. This is the first way out.

### 6.4 What remains possible

The words "from inside" matter. The best outcome may exist, and be as definite as it is whether a given program will ever stop. What cannot be had is a definition of it that those concerned can apply to themselves, that settles more than a yes or no, that takes them with whatever wishes they have, that leaves nobody in charge and nothing to chance, and that does not depend on their guesses about one another.

It still matters which procedure is used. The costs of the ways out are of different kinds, and some are easier to bear than others. A draw in which everyone has the same chance $1/n$ puts nobody in charge, and nobody's chance depends on guessing right. What it misses are agreements, and those can be sought before the draw. The whole is then a new procedure and guessing returns, but only over what is gained beyond the draw, if everyone can insist on it.

Nor does any of this say that people cannot come to share a goal. They do so all the time. It says that they do so by dealing with one another, and that no procedure could have settled the matter for them beforehand.

## 7. Scope

### 7.1 Limits

That a shared goal has to be settled by a procedure is assumed. Preferences are fixed while the procedure runs, so people who change their minds by talking to one another are not described. The outcomes are given in advance, so a deliberation in which somebody thinks of a possibility that was on no list is not covered. The theorems say that somebody at some preference has to guess. They do not say how often this happens or how much is lost by it.

### 7.2 Formal verification

Both theorems have been checked in the Lean proof assistant, in the repository github.com/CasimirKaPazi/contextuality-voting-paradox. Theorem 1 is checked from Gibbard's definitions and for any number of strategies (`lean/Strategy/Gibbard73.lean`). Theorem 2 is checked for procedures that go in stages, without a bound on their number, and with programs in the usual sense (`lean/Alignment/UnboundedRevision.lean`). In that version all participants act at once at every stage, everyone sees afterwards what was done, and strategies are those that a program can follow, also in the definition of deciding alone. Procedures in which some moves stay hidden are covered by the proof in Section 3.2 only. The composition of a rule that chooses among rules is checked separately (`lean/Alignment/Composition.lean`). The example, the remarks in Sections 3.3 and 4.2, and the ways out are not checked in Lean.

## 8. Relation to existing work

Theorem 1 is Gibbard's, and the diagonal step in Theorem 2 is Canning's. Here the two are joined, the second is extended to procedures without a bound on their length, and the result is read as a statement about shared goals. Canning goes on to ask what remains if the others are known to be rational. For procedures with two participants this is worked out in the draft *Walls and Strategy* in the same repository.

Koray (2000) asks which rules for choosing would choose themselves if they were put to the vote among other rules. Among those that respect unanimity and treat the options alike, only those in which one person decides always do.

Tennenholtz (2004) asks for programs that do well against each other when each can read the other, and there cooperation becomes possible that is not possible otherwise. This does not conflict with Theorem 2, which is about one participant who wants to be right whatever the others are.

## 9. Open problems

**Procedures that may never end.** If not coming to an end counts as an outcome and there are infinitely many strategies, Theorem 1 still says that somebody has no strategy that is always right, unless one participant decides alone. Whether the others can also have programs against which every program fails is open.

**Others who pursue their own ends.** For two participants it is known for many procedures whether the difficulty remains when the others are rational. For three, a few common voting rules have been computed, and there is no general result.

**How much is left open.** The theorems do not say how far apart the outcomes lie that the same wishes can lead to. A measure of this would allow procedures to be compared by how much they leave to guessing.

## 10. Summary

A definition from inside is a procedure in which every participant can find their part from what they want. With three or more outcomes there is none unless one participant decides alone. Otherwise somebody has to guess what the others will do, and there are others against whom no program can make the guess for them. Changing the rules on the way does not help, since the changes are part of the procedure, whether or not their number is bounded. Only a procedure in which nothing ever counts as the outcome is not reached, and it gives no final answer.

The ways out bring something in: a person, a question with two answers, a limit on wishes, a draw, or knowledge about the others. Each has its cost, and choosing among them is a choice of which cost to bear. A shared goal is not thereby impossible. It is something that participants arrive at with one another, and not something that a definition could hand to them.

## References

- Anderlini, L. (1990). Some notes on Church's thesis and the theory of games. *Theory and Decision* 29, 19-52.
- Binmore, K. (1987). Modeling rational players, part I. *Economics and Philosophy* 3, 179-214.
- Black, D. (1948). On the rationale of group decision-making. *Journal of Political Economy* 56, 23-34.
- Canning, D. (1992). Rationality, computability, and Nash equilibrium. *Econometrica* 60, 877-888.
- Clarke, E. H. (1971). Multipart pricing of public goods. *Public Choice* 11, 17-33.
- Conitzer, V. et al. (2024). Social choice should guide AI alignment in dealing with diverse human feedback. arXiv:2404.10271.
- Gibbard, A. (1973). Manipulation of voting schemes: a general result. *Econometrica* 41(4), 587-601.
- Gibbard, A. (1978). Straightforwardness of game forms with lotteries as outcomes. *Econometrica* 46(3), 595-614.
- Groves, T. (1973). Incentives in teams. *Econometrica* 41(4), 617-631.
- Koray, S. (2000). Self-selective social choice functions verify Arrow and Gibbard-Satterthwaite theorems. *Econometrica* 68(4), 981-996.
- Maskin, E. (1999). Nash equilibrium and welfare optimality. *Review of Economic Studies* 66, 23-38.
- Mishra, A. (2023). AI alignment and social choice: fundamental limitations and policy implications. arXiv:2310.16048.
- Moulin, H. (1980). On strategy-proofness and single peakedness. *Public Choice* 35(4), 437-455.
- Tennenholtz, M. (2004). Program equilibrium. *Games and Economic Behavior* 49, 363-373.
- Turing, A. M. (1936). On computable numbers, with an application to the Entscheidungsproblem. *Proceedings of the London Mathematical Society* 42, 230-265.
- Vickrey, W. (1961). Counterspeculation, auctions, and competitive sealed tenders. *Journal of Finance* 16(1), 8-37.
- Yudkowsky, E. (2004). Coherent extrapolated volition. Machine Intelligence Research Institute.
