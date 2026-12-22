# Widening until It Fits

*Working note for key question 8f of the alignment roadmap. Views that each depend on their context may agree wherever they overlap and still have no whole. How much less sharply do they have to be held until there is one, and does everyone have to widen by the same amount? The propositions are proved here for loops with one-to-one steps, checked in Lean (`lean/Loops/Widening.lean`), and compared with a linear program over all assignments (`scripts/contextuality/widening.py`). Section 5 is interpretation. That noise removes contextuality is well known, and the inequalities behind Proposition 2 are those of the n-cycle (Araújo and others 2013). The two statements in the form given here were not found in a short search.*

## 1. Three ways of letting go

There are n questions in a loop, and n views, each of which sees two neighbouring questions. View i claims how the answer to question i + 1 follows from the answer to question i. All answers are equally likely. The claims fit pair by pair, and once round the loop they do not close.

- *Giving up a claim.* A view admits that its claim is false with some chance. This is treated in *How Much Has to Be Let Go*: the chances have to add up to at least 1.
- *Blurring a view.* With some chance a view replaces what it says about its two questions by independent even chances.
- *Blurring a question.* With some chance the answer to a question is replaced by an even chance, or it is reported more coarsely, in both views that contain it.

The third is widening in the sense of Blackwell's order: every view passes what it sees of the question through the same channel, and what it then says is a garbling of what it said before. It concerns what is shared, and so it takes both views to do it.

## 2. One question read coarsely

Let the answers have any finite number of values and let every step be one-to-one. Going once round from a question back to itself then permutes its values. Call this permutation M. The values that it carries into each other form an *orbit*. The claims close exactly when M leaves every value in place.

**Proposition 1.** Let one question be read through a channel K and all others sharply. There is a whole exactly when K(M x) = K(x) for every value x. This holds exactly when K is a garbling of the reading that tells the orbit of x and nothing else. *(Lean, `one_question`, `through_orbits`.)*

*Proof.* The other questions are answered sharply, so the answer x next to the coarse question on one side fixes the answer M x on the other. (Both are written as values of the coarse question.) One view reports it with the lottery K(x) and the other with K(M x), and in a whole both are the lottery of the same report given x. So they are equal. If they are, drawing the report from K(x) gives a whole. K is then constant on orbits, so it can be computed from the orbit. ∎

So one question is always enough, and **what has to be forgotten is exactly what changes on the way round.** What does not change can be kept. There is a sharpest reading that fits, and every other one that fits knows less.

*Example.* Four values 0, 1, 2, 3, and once round adds 2. Then "even or odd" can be kept, and which of the two even or odd values it is has to be given up. If once round adds 1, or if there are two values and the claims are a Liar, all values are in one orbit and nothing of the question is left.

## 3. Everyone a little

Now let the answers be yes or no, each claim say "the same" or "the opposite", and the number of opposites be odd. Replace question i by an even chance with probability a_i.

**Proposition 2.** There is a whole exactly when

  Σ a_i ≥ 1 + ½ Σ a_i a_{i+1}.

*(Lean, `blur_iff`, with `odd_iff` for the step that decides it. The passage from a whole to the lottery of its misses, below, is not in Lean.)*

*Proof.* Whether a claim is missed depends on the two answers it joins, and round the loop the number of misses is odd. Conversely a lottery over odd sets of misses gives a whole, by drawing the first answer evenly. The claims themselves are even in their answers, so only the chance of a miss matters. It is t_i = (1 − (1 − a_i)(1 − a_{i+1}))/2 ≤ ½ for view i. Such a lottery exists exactly when Σ t_i ≥ 1. It is necessary since an odd number is at least 1. For the converse put the largest t_i last and add the claims one by one, letting the chance of an odd number so far be the sum of the t's up to the cap 1 − t_last. Each step is possible because no t exceeds ½ or the last, and the last step brings the chance to 1. Finally Σ t_i = Σ a_i − ½ Σ a_i a_{i+1}. ∎

What follows *(Lean, `blur_total`, `blur_equal`, `blur_one`, `views_only`)*:

- **In total at least 1 has to be given up,** as with claims.
- **It need not be the same everywhere.** One question given up entirely is enough. So is any division of 1 among questions no two of which are seen together: on a loop of four, two opposite questions with ½ each.
- **Neighbours who both widen lose a little twice.** The last term counts it. If all give up the same, each gives up 1 − √(1 − 2/n), a little more than 1/n.

| questions n | 3 | 4 | 5 | 6 | 10 | 100 |
|---|---|---|---|---|---|---|
| sharpness 1 − a at which it still fits | 0.577 | 0.707 | 0.775 | 0.816 | 0.894 | 0.990 |
| given up by each | 0.423 | 0.293 | 0.225 | 0.184 | 0.106 | 0.010 |
| in total | 1.268 | 1.172 | 1.127 | 1.101 | 1.056 | 1.005 |

- **A view cannot do it alone.** If the views are blurred and not the questions, their shares have to add up to 2. Each can give at most 1, so at least two are needed. This is the statement on even chances in *How Much Has to Be Let Go*, Section 3.

## 4. From wide to sharp

Start with everything held so loosely that it fits, and sharpen all questions together. By the table a loop of three breaks first, at 0.577, then one of four at 0.707, and long loops only when nearly everything is sharp. Among loops of this kind the shortest contradictions show first, and an even and mild uncertainty is enough to live with the long ones. *(For each loop taken by itself. Several loops that share questions are not treated.)*

So here too there are levels that nobody has put in. They come from the loops, as the splits in *Agreement and Width* come from the positions.

## 5. Reading

*(Interpretation.)*

- *Agreement on what stays the same.* Proposition 1 says what a widened agreement is about. It is what does not depend on the way one came. The views do not find out who was right. They stop asserting the part that differs with the way round, and the rest was common to them already.
- *Who can widen.* A question is shared by the views that contain it. If only one of them blurs it, only that view is blurred. So letting go of a fixed view helps most where it is done together. One question that all who see it hold open frees all the others from having to give up anything.
- *No one has to be the one.* Any question of the loop will do, and nothing in the loop singles one out. Which it is, or whether all give up a little, is a further question for those who hold the views. The total is smallest where few give up much, and the largest share is smallest where all give up a little.
- *Widening and loss.* What is given up may matter. If nothing of a question is left, the agreement says nothing about it, and for a Liar this is the price at a single place.

## 6. What is not shown

- *Loops with steps that are not one-to-one,* such as the cycle "a above b, b above c, c above a". There some way round loses values, and Proposition 1 does not apply as it stands. This case is treated in [Widening the Majority Cycle](widening-the-majority-cycle.md).
- *Several questions blurred, for more than two values.* The best way to share the loss is then a question about channels and not about numbers. Mixing with an even lottery is not the best way: at a single question it works only if nothing is left, while the reading by orbits may keep something.
- *Views that do not form a loop,* and loops that share questions.
- *How people come to widen.* The note says what is enough, and not what would bring anyone to it.

## References

- Araújo, M., Quintino, M. T., Budroni, C., Terra Cunha, M. and Cabello, A. (2013). All noncontextuality inequalities for the n-cycle scenario. *Physical Review A* 88, 022118. arXiv:1206.3212. (Abstract and extracts read.)
- Blackwell, D. (1953). Equivalent comparisons of experiments. *Annals of Mathematical Statistics* 24. (Cited from memory.)
- *How Much Has to Be Let Go* (`../alignment/how-much-to-let-go.md`); *Numbers on Loops* (`numbers-on-loops.md`); *Agreement and Width* (`../consent/agreement-and-width.md`).
