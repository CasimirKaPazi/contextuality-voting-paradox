# Rules and Exceptions

*Working note. "What to do?" has no answer that could be given for all cases beforehand, and yet in every case something is done. Rules such as "do not hurt anyone" settle many cases, and in some they have to be broken. Who decides when? The note makes the first part exact with the halting problem, and says what follows for the second. The propositions are proved here and in Lean (`lean/Alignment/RulesAndExceptions.lean`). They are short uses of the recursion theorem; that a machine can face two options of which one is better and be unable to tell is known (Englert, Siebert and Ziegler 2014). From Section 3 on everything but Propositions 5 and 6 is interpretation.*

## 1. The setting

A *case* is a situation in which one of two things is done: one acts, or one does not. **Not acting is one of the two, and no neutral ground.** A doctor who gives no injection has done something as well. What is done has consequences that run on, and at some stage it may do harm. What harm is, is left open: for the propositions the case is a program, and harm is that it halts.

Harm and its absence are not alike. That something did harm shows, at the stage where it happens. That it never will, no stage shows (*Open-Endedness Cannot Be Defined from Inside*, statements 1 and 3 d). So one can come to know that something was wrong, and in general not that it was right.

A *rule* says for every case, beforehand and by computation, what to do. It is *wrong* in a case if what it says does harm and the other thing would not have.

## 2. What rules can do

**Proposition 1.** For every rule there is a case in which it is wrong. *(Lean, `exists_case`, `no_rule`.)*

*Proof.* Take the case that contains the rule, asks it about this very case, and does harm exactly on the choice it names. It exists by Kleene's recursion theorem. ∎

So in each of these cases there is a harmless course, and no rule finds it in all of them. A rule that calls on other rules, weighs them or lists exceptions is one rule again. This is a statement about rules and not about cases: no single case is undecidable, and somebody who does the other thing there does well.

To know beforehand what to do in all cases would be to have the outcome of every course before it has run. For the cases above it cannot be had earlier than by letting them happen.

**Proposition 2.** Where a rule is wrong, another is right exactly if it disagrees. *(Lean, `seen_by_dissent`.)*

*Proof.* There are two choices, and one of them does no harm. ∎

This is a line, and it says who can see the mistake. It is not someone who stands higher or knows more in general. It is whoever says otherwise in this case. Those who agree with the rule there, however many, share its mistake. *(With more than two choices disagreement is necessary and no longer enough.)*

**Proposition 3.** Correct a rule in a case where it was wrong. The result is a rule, and it is wrong in the same cases but this one. After any finite number of corrections there is a case left in which it is wrong. *(Lean, `repair_computable`, `repair_wrong`, `never_done`.)*

*Proof.* Only one answer is changed, and the rest is Proposition 1. ∎

So each correction makes the rule better, none makes it worse, and it is never done. If the corrections themselves followed a rule given beforehand, the whole would be one rule and Proposition 1 would hold for it.

**Thinking more.** What a rule cannot know beforehand can often be found by following the case through in thought before acting. Let the *n-th level* be: act, unless n steps of thought have shown that acting does harm.

**Proposition 4.** Every level is a rule, so each is wrong somewhere. In every case with a harmless choice all levels from some point on do no harm. How much thought a case needs cannot be computed beforehand. *(Lean, `think_computable`, `think_right`, `no_bound`.)*

*Proof.* If acting does harm, some number of steps shows it, and from there on the levels say not to act. If a computation gave the number of steps for each case, the level it names would be a rule that is wrong nowhere, against Proposition 1. ∎

So deciding a case takes computation, and how much is not known before it is done. No level is the highest, and it always makes sense to be able to think further. When one has to act, one acts at the level one has reached.

**How far this reaches.** The case in the proof of Proposition 1 is one that has the rule in it. Such cases are made wherever others know the rule and answer to it, as someone does who looks for a gap in a law. In most cases of daily life the difficulty is another: the facts are not known, or both choices do harm. Then rules fail as well, and for plainer reasons.

## 3. Who decides on the exception

*(From here on interpretation, except for the propositions.)*

"Do not hurt anyone" has to be broken in self-defence, or by a doctor whose injection saves a child that does not want it. By Proposition 1 no list of exceptions will be complete. So there have to be exceptions that are on no list.

**Not the one who acts.** If whoever acts also decides whether the case is an exception, the rule forbids only what they would not have done anyway. It then binds nobody who is convinced, and those lost in a delusion are convinced. The case is also the one in which they can see least: it contains them. The sentence that sovereign is who decides on the exception (Schmitt 1922 †) describes this as power. Read here, it describes a takeover.

**Yet the one who acts has to act.** Self-defence does not wait for a decision. So two things come apart: what is done, which is settled in the moment and by whoever is there, and whether it was an exception, which is not theirs to settle. One acts to the best of one's judgement, and answers for it.

**The greater context.** What remains is that those in whose midst it happened come to an agreement, the ones affected included. A constitutional court is an attempt at this. Three things follow from the propositions.

- *It is not free of mistakes.* How it decides is again something that can be wrong somewhere. Its advantage is that it is not the one whose case it is, and that there are several who can disagree.
- *It lives on disagreement.* By Proposition 2 a mistake is seen by those who say otherwise. A context in which nobody can disagree has lost the ability to see its own, and that is what a takeover brings about, also where it is well meant. A decision by majority alone passes over those who say otherwise. That they are heard does not make them right.
- *There is no last one.* By Proposition 4 it must always be possible to think further, for longer or among more. Existing institutions stop at some court. Under CORE the deliberation has no fixed end, and every agreement is an interim one that a new process can take up.

**When is a group wiser than its members?** A single person can go wrong, and a group can correct them; a larger group can correct a smaller one that is part of it. This is not given by size. It depends on what becomes of the one who sees something.

**Proposition 5.** If a group takes up what any of its members can show, it has thought as far as the one among them who has thought furthest. *(Lean, `pooled`, for harm that thought has shown.)*

A larger group that does this never falls behind the smaller ones in it. A majority does fall behind: it goes only as far as more than half of its members have come, and outvotes whoever has come further. Socrates was condemned by one.

What can be shown can be checked by everyone, so one voice is enough. Often it cannot be shown, and then nobody outside can say who the wisest is. Under CORE the wise one can be decided against as well. But they cannot simply be outvoted. As long as they are part of the deliberation nothing is agreed without them, and in the draw that stands behind it their view has the weight of those whom it has convinced. The same protection is given to the one who is deluded, since no one can tell the two apart beforehand. That CORE decides better than a majority is not shown by this, and could be judged only from a further context.

How a context comes to an agreement is the subject of the notes on consent, and the obstacles are the ones found there. In particular one cannot simply ask everyone how much something hurts them and add up the answers. Where an answer has an effect, it pays to exaggerate (Gibbard 1973; *What Cannot Be Defined from Inside*).

## 4. Constraints in an order

There is another way to write down what is wanted than rules with exceptions. No language could be described by rules without exceptions, and optimality theory in linguistics replaced them by *constraints in an order* (Prince and Smolensky 1993 †). Every constraint may be broken, but only to serve one that stands higher. Among the options those are kept that break the first constraint least, among these those that break the second least, and so on. Asimov's laws of robotics have this form.

**Proposition 6.** Constraints in an order always leave at least one option. Where the first ones leave a single option, the later ones do not matter. *(Lean, `something_left`, `idle`.)*

*Proof.* Among finitely many options one breaks a constraint least, and this holds again for what is left. A single option stays. ∎

- *What is gained.* Strict rules can contradict each other and leave nothing. Constraints in an order never do, which fits that in every case something is done. And the exceptions need no list: each is a higher constraint at work. The injection breaks the constraint against hurting to serve the one above it.
- *What is not.* An order fixed beforehand, with constraints that can be computed, is a rule in the sense of Section 1, and Proposition 1 holds for it. The order does not replace the judgement of the case.
- *The highest should speak rarely.* A constraint that decides everything leaves the lower ones without any part. So the higher ones have to be silent in most cases, and step in only where something is at stake for them.

**Where the order comes from.** It is itself an agreement. The natural order is the nesting of groups, since a larger group includes the smaller ones and what they hold. Law has something of it: in Germany the first article, then the rest of the constitution, then the laws, then the executive. The last point above then says that a larger group should leave to the smaller ones what concerns only them, and that a level which decides everything is a takeover from above. By Proposition 5 the larger group is the better judge only if it keeps what the smaller ones can show. Decisions by majority do not pass upward in this way, and consent does (*Consent across Levels of Delegation*). And the nesting has no top. When a larger group steps in is taken up in *Calling the Wider Group* (`calling-the-wider-group.md`).

## 5. A principle that is not defined

The German constitution begins: "Die Würde des Menschen ist unantastbar", human dignity is inviolable. It does not say what dignity is. The constitutional court gives no abstract definition either; it finds in the single case whether dignity was violated, with the formula that nobody may be made a mere object. The principle is also withdrawn from amendment (Article 79, paragraph 3).

This is often held against it, as vague. By Proposition 1 it is what such a principle has to be. *Suppose dignity were defined, so that the definition decides every case. Then in some case following the definition violates what it was meant to protect.* A definition would be one more rule. Left undefined, the principle is what rules are judged by.

It has the form that these notes find elsewhere.

- It is judged from the violation and not from the fulfilment, as harm shows and its absence does not.
- It is a floor: every later step has to keep it, and it says nothing of where the steps lead (statement 7 of *Open-Endedness*).
- It stands first in the order, and is silent in most cases. Exceptions are made to rules and not to it. The injection breaks the rule against hurting, for the sake of what the rule is there for.

"Human" can be replaced by "sentient being", without defining that either. Whom the principle covers is then one of the things found case by case. It covers also those who cannot say no.

## 6. Becoming better at it

Not knowing what is right does not leave one with nothing. What is wrong can be judged, as well as one can at the moment, and one can want to become better at judging it. Proposition 3 has the outer side of this: what has been seen to be wrong is corrected, nothing is lost by it, and it has no end.

What it does not have is the wanting. It cannot be one of the corrections, nor the rule by which they are made, since that would be a rule. But it can be applied to itself: to want to become better at this includes wanting this wanting to be better, and whatever strengthens it makes becoming worse less likely. It is never complete, and at every moment there is a best that one can do. This is what the essays call recursive alignment. The note does not capture it. It shows only that nothing given beforehand could take its place.

## 7. What is not shown

- *That corrections in life are like those of Proposition 3.* There a correction changes one case and leaves the others. A lesson from one case is carried over to others and can make those worse.
- *Harm that nobody notices.* That harm shows is an assumption. It may show only to those who suffer it, and they may not be heard.
- *How the greater context should decide.* Only that it cannot be the one who acts, that disagreement has to stay possible, and that it should be able to go on.
- *That thinking further helps in life.* In Proposition 4 thought follows the case exactly and only the time is lacking. Where facts are missing, or are misjudged, more thought can lead further astray.
- *A greater context that shares one delusion* (*The Vow as a Floor*, Section 8).

## References

† cited from memory. For the others an abstract or an extract was read.

- Englert, M., Siebert, S. and Ziegler, M. (2014). Logical limitations to machine ethics with consequences to lethal autonomous weapons. arXiv:1411.2842.
- Gibbard, A. (1973). Manipulation of voting schemes: a general result. *Econometrica* 41, 587–601.
- *Grundgesetz für die Bundesrepublik Deutschland*, Articles 1 and 79 (3). The formula of the object is due to G. Dürig; that the court gives no abstract definition is taken from teaching material of the University of Potsdam and not from the decisions.
- Prince, A. and Smolensky, P. (1993). *Optimality Theory: Constraint Interaction in Generative Grammar*. Rutgers University and University of Colorado; published 2004, Blackwell. †
- Schmitt, C. (1922). *Politische Theologie*. †
- *Open-Endedness Cannot Be Defined from Inside* (`open-endedness.md`); *What Cannot Be Defined from Inside* (`undefinability.md`); *The Vow as a Floor* (`the-vow-as-a-floor.md`); *Consent across Levels of Delegation* (`../consent/consent-across-levels.md`); the CORE paper (`../../papers/CORE.md`).
