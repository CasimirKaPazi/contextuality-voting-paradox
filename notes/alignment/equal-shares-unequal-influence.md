# Equal Shares under Unequal Influence

*Working note, continuing* Agency and the Should. *There everyone counts alike by default, and in a single decision this comes to an even draw, with consent above it. Here some do not act on this, or decide more than others. What is owed then, and by whom? The propositions are short and checked in Lean (`lean/Alignment/EqualShares.lean`). What carries the rest is the premise in Section 1, which is disputed (Section 4).*

## 1. Where the shares are counted

CORE (*Consensus Or Random Exclusion*, `papers/CORE.md`) makes a procedure of the draw and of consent, and it binds those who have agreed to it. Often nobody has, and some count only themselves. If I then follow every want alike whenever I decide, I draw no line, and still one want can end up with everything: where all others give some weight to one who gives none, and goals are revised in rounds, all end at the goal of that one (*Cooperation and Regard*, Proposition 4). So it matters where the shares are counted, in what I do or in what comes about.

*(Premise.)* They are counted in what comes about, whoever does it. This is what the wants are about.

## 2. What can be brought about

Let there be n participants. Participant i decides with chance p_i, its *influence*, and these chances add up to one. It then follows its own want or, out of regard, another's, as one passes on a seat in CORE (Section 13.2 there). The *share* of a want is the chance that it is followed. Let a_i ≤ p_i be the part of its influence that i keeps for its own want, whatever the others do.

**Proposition 1.** Shares that add up to one can be brought about exactly if nobody's share is smaller than what they keep. So all shares can be made equal exactly if nobody keeps more than 1/n. *(Lean, `can_be_brought_about`, `equal_shares_iff`.)*

*Proof.* The share of i's want is at least a_i. Conversely, what all have left to give is 1 − Σ a_i, and this is just what is missing in all. Let everyone give what they have left in proportion to what is missing. ∎

If someone keeps more than 1/n, equal shares are out of reach, whatever the others do. The others can still be treated alike.

**Proposition 2.** Let something be left to give, so that Σ a_i < 1. Then there is exactly one level λ such that the larger of a_i and λ, taken for every i, add up to one. These shares can be brought about, and no others make the smallest share larger. *(Lean, `level_exists`, `level_unique`, `level_can_be_brought_about`, `nothing_lifts_the_least`.)*

*Proof.* The sum grows without jumps from Σ a_i at λ = 0 to at least one at λ = 1, and strictly as soon as someone is lifted. The shares can be brought about by Proposition 1. If all shares were above λ, each would be at least the larger of a_i and λ, and more than that wherever a_i < λ. So together they would be more than one. ∎

So what is left levels the shares from below. This is the uniform rule (Sprumont 1991), with which *How Much Has to Be Let Go*, Section 4, divides a burden. If nobody keeps more than 1/n, the level is 1/n.

**Example.** Four participants have the influence 1/2, 1/4, 1/4 and 0.

| | first | second | third | fourth |
|---|---|---|---|---|
| influence | 1/2 | 1/4 | 1/4 | 0 |
| shares if nobody keeps more than 1/4 | 1/4 | 1/4 | 1/4 | 1/4 |
| shares if the first keeps 2/5 | 2/5 | 1/5 | 1/5 | 1/5 |

If nobody keeps more than 1/4, the first gives 1/4 to the fourth, and the two in the middle give nothing. If the first keeps 2/5, it gives 1/10, and the two in the middle give 1/20 each.

## 3. What is owed

*(Reading.)* What is owed depends on influence and on what is missing, and not on merit.

- *Between equals, regard is owed as far as it is returned,* in total and not necessarily by the same one (*Consent across Levels of Delegation*, Proposition 9, item 4). Whoever gives no regard has their share already. For two this is "be at least as kind to the other as they are to you" (*The Floor and the Open Question*, Section 7). Where influence is unequal, that rule asks too little.
- *Those without influence are owed their whole share,* though they can return nothing: animals, those who live later, those who are harmed far away. Whoever has more influence owes more, and whoever decides alone owes everyone the same.
- *Where one gives less, the others owe more.* In the example the two in the middle owe nothing as long as the first does its part, and 1/20 each when it does not. If they still gave nothing, the fourth would have 1/10 and would bear the whole loss. Levelled, it falls on the three alike.
- *To someone who keeps more than the level nothing is owed,* and regard does not reach what they keep. The more it is, the less is left for all the others, and at the end of this stands the takeover. What stands against that has to be something else (*When the Refusal of Takeover Is Forced*).

## 4. What is not shown

- *The premise.* Another view looks at what each one does, and holds that nobody owes more than they would owe if all did their part (Murphy 2000; Miller 2013). On this view the fourth in the example is left with 1/10. It has been argued against it that one owes more where the failure of some leaves people in great need (Stemplowska 2016). The reason here is the default of *Agency and the Should*. The fourth can ask the second why it has less. That the first did not do its part is no answer, since it says nothing about a difference between the two. *(Argument.)*
- *That it pays to keep less.* It does not. Whoever keeps more has more, and nothing here speaks to someone for whom the others do not count.
- *Influence and shares in life.* Nobody knows the p_i and a_i, and they differ from one matter to another. A rule that needs less knowledge is to give where the share is smallest. How one can tell whether regard is returned is a subject of *Cooperation and Regard* and *Reading and Watching*.
- *What the wants are.* Each participant has one want here, and all that counts is whether it is followed. What all could live well with does not come up. As in CORE, the shares are a floor, and what all consent to can take their place.

## References

Of the literature outside this repository only abstracts and extracts were read.

- Miller, D. (2013). Taking up the slack? Responsibility and justice in situations of partial compliance. In *Justice for Earthlings*, Cambridge University Press, chapter 9. (First published in 2011.)
- Murphy, L. B. (2000). *Moral Demands in Nonideal Theory*. Oxford University Press.
- Sprumont, Y. (1991). The division problem with single-peaked preferences: a characterization of the uniform allocation rule. *Econometrica* 59, 509-519.
- Stemplowska, Z. (2016). Doing more than one's fair share. *Critical Review of International Social and Political Philosophy* 19.
- In this folder: *Agency and the Should* (`agency-and-the-should.md`); *Cooperation and Regard* (`cooperation-and-regard.md`); *How Much Has to Be Let Go* (`how-much-to-let-go.md`); *Reading and Watching* (`reading-and-watching.md`); *The Floor and the Open Question* (`the-floor-and-the-open-question.md`); *When the Refusal of Takeover Is Forced* (`refusing-takeover.md`).
- The CORE paper (`../../papers/CORE.md`); *Consent across Levels of Delegation* (`../consent/consent-across-levels.md`).
