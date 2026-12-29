# Where our statements differ from the text of the paper

Page numbers are those of the PDF of 24 September 2026. Points 1 to 4 concern the three theorems themselves. The rest concerns steps of the proof: they cannot make a theorem wrong or weaker, since Lean checks the way from
them to the theorems, but a reader who compares paper and Lean should know them.

AI agents which had not written the statements compared Theorem 1.2 and Corollary 1.3 with pages 2 to 5 clause by clause, and Theorem 1.1 with pages 1 to 5. They found nothing in the three theorems which is weaker than the paper.

## The three theorems

**1. Nested CLE₄ is defined through the free field.** The paper takes the Möbius-invariant nested CLE₄ on the sphere of Kemppainen and Werner, which is made from Brownian loop soups. Our definition is
[`S43.IsWholePlaneNestedCLE4`](CriticalFK/S43Defs.lean): in a disk, the loops are the boundaries of the cells of the two-valued set of a free field with the heights −2λ and 2λ; the same is repeated inside each loop; the law on the sphere is the
limit for growing disks. This is a standard description, due to Miller and Sheffield (see also Aru, Sepúlveda and Werner), and the paper uses it too (pages 86 to 88). That such a law exists, is unique and Möbius invariant, and that its loops are simple and disjoint,
is proved and stands among the conclusions. **That it is the same law as the one from loop soups is a theorem of the literature which is not proved here.**

**2. More is stated.** Lean gives every expression some value, also an integral which does not exist. So the theorems say in addition that every object is what it should be: the conformal embedding of the finite map exists and is unique, the
readings are measurable, the circle averages are limits, the integrals in the area convention of page 3 exist ([`ST4.SubcriticalApproximationValidity`](CriticalFK/ST4Final.lean)), critical metrics exist. Theorem 1.2 holds for every deterministic
normalization of the metric, and Corollary 1.3 for every sequence `aₙ` which fits it.

**3. "Nondegenerate"** in Theorem 1.1 is read as: not a point mass. The paper does not define the word.

**4. Loops which are a single point** are left out of loop collections. An interface of a finite map is never one, and the matchings of page 4 cannot see them.

## Statements of the paper which we changed

We know of no error in the paper which touches its main theorems. These statements or steps had to be made precise.

**5. Lemma 2.8 (page 18): the field is shifted at random.** The lemma does not say whether it means the cylinder field (2.5) as it stands or after the random translation of Lemma 2.7. The field (2.5) has the maximum of its radial part exactly at time 0. Observed as it
stands, on pieces which cover the time interval [−1, 1], it has a law which is singular to that of the reference field, whose maximum has a time with a continuous law. After an independent random translation the absolute continuity holds, and in this form it is proved
([`S01.L2_8`](CriticalFK/S01StatementsLocalLaws.lean)). The marked surface does not change by a translation, so Proposition 2.9 and all that follows are as in the paper.

**6. Proof of Proposition 10.6 (page 176), the tail of the number of visits.** The displayed bound has ⌊m/L⌋ in the exponent, with L = C(k + 1). Since the first visit is counted too, we use ⌊(m − 1)/L⌋, which is right for every L ≥ 1. With a larger constant C the printed form is right as well; nothing
else changes.

**7. Proof of Lemma 11.7 (page 203), "condition on … the code".** If the code is the one which was selected by success, conditioning on it changes the law. We take it as on page 199: a deterministic code is fixed first, the estimate is made under the
original law, and the sum over all codes comes last.

**8. Proof of Lemma 7.16 (page 123): typical data.** The estimate given the discrete data is stated for data which are typical in an exact sense (`I01.FairKey`), not for all data of positive probability. All data apart from a set of vanishing probability are typical.

**9. A cited estimate for distances between two sets** (Dubédat, Falconet, Gwynne, Pfeffer and Sun, *Weak LQG metrics and Liouville first passage percolation*, Theorem 1.9 and Proposition 3.1) is used and proved for connected domains only. The printed form allows every open set, also one whose parts contain the two sets separately; then the
distance is infinite.

## Where the proof takes another way

**10. The exploration of the disk and the cut of the sphere along a loop (Sections 4.4 to 6.2)** are treated at κ = 4 directly, by cutting along level lines of a free field, and not as limits of explorations for κ < 4. For this the proof needs that the pieces determine the glued
surface at κ = 4. That is the uniqueness theorem for conformal welding of McEnteggart, Miller and Qian ([arXiv:1809.02092](https://arxiv.org/abs/1809.02092)); it is proved here for the curves in question ([`S45Defs`](CriticalFK/S45Defs.lean) and the files after it), in a version which
does not need the second of the two conditions of that paper.

**11. The limit law of Theorem 1.1** is written with three new area points from the beginning. The form of the paper, with the two ends of the cylinder and one new point, is a separate statement (`S01.P2_6_ends`), and its proof goes through Proposition A.13 of
Duplantier, Miller and Sheffield, proved here for the sphere.

**12. The common experiment of Sections 7 to 11.** The paper speaks of charts, extractions, records and readers in words. Lean needs one probability space on which everything is defined: the actual finite maps, their exploration trees, the fields, the costs. This is in the files `I01…`.
Some properties which the paper mentions in passing are clauses of these definitions:
- the three marked points are independent area points given all the rest, the exploration included (pages 95, 124, 125);
- sphere, loops, central loop and height have the exact joint law of the mixed pair, not only a law with the same null sets;
- the tree of a limit surface is the exploration of its sphere (page 110);
- the local type of a block contains the colours of its loops and the way in which its pieces are glued;
- in the comparison of maps with exactly n edges and maps of random size, the density may depend on the sphere and on the colour of the loops.

That the actual maps have all these properties at the same time is proved.

**13. "Almost surely" and measurability.** A statement about all points of a curve, or all times, is made on the probability space of the samples and not on a space of functions, where such a set need not be measurable. For some sets defined by suprema over uncountably many points we prove that they are
measurable up to a null set, which is all that is used.

**14. Proof of Proposition 8.3 (pages 145 and 146).** The densities which charge a curve by its advance are constructed for all large scales, not only along a sequence of scales, and one threshold serves all levels at the same time (`I01.U8_5_advance_actual`).
