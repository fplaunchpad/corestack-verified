# One answer, and the inside of a part

An argument on paper about conditions 1 to 9 of [the rule](rule_3.md), section 6. It is not checked by a prover. It says three things of each list of edges that meets conditions 1 to 4:

- **A.** There are parts that meet conditions 5 to 9.
- **B.** There are no others, but for the order in which they are written, and the rule fixes that order.
- **C.** The inside of each part is in one piece. More than that: when a part meets 5 to 8, its inside is in 1 + k pieces, where k is the number of independent circles in which its rings touch. So condition 9 says exactly that the inside is in one piece.

## Words and what is taken as known

G is the drawing of all edges with their corners. By condition 3 it is a plane graph: two edges meet in ends only. A *face* is a piece of the plane without G. For a list of edges K and a point p on none of them, t(K, p) is the number of edges of K that count for p and go north, less those that go south.

*Known 1, turns.* When as many edges of K begin as end at each corner, K falls apart into closed walks, and t(K, p) is the sum of their winding numbers round p. So it does not change along a way that meets no edge of K, it is 0 far away, and from the right of an edge of K to its left it grows by 1, for level edges too. (The count itself does not see a level edge. That is where condition 2 is needed.)

*Known 2, a polygon has two sides* (Jordan). A ring that passes no corner twice is, by condition 3, a simple closed polygon: it has at least three edges, as two edges with the same two ends would have more than ends in common. The rest of the plane is in two pieces, one of them bounded, and each point of the ring is a limit of both. The ring goes round each point of the bounded one 1 time when that one is to its left, and -1 times when it is to its right, and round no point of the other. For a ring L let D(L) be the piece to its **right**, taken on the sphere: the outside of an outer ring and the inside of a hole. The closure of D(L) is D(L) with L.

*Known 3* (Euler). A plane graph with V corners, E edges and c pieces has 1 + c + E - V faces.

**Step 0.** *Just left of each edge t(all edges) is 1, and just right of it 0. S is the union of the faces with 1.* By condition 1 the value is 0 or 1 at all points on no edge and on no line of the outline. Beside each edge there are such points on both sides, as there are finitely many lines. By known 1 the left value is the right one + 1. No other edge passes there, by condition 3.

## Lemma 1. Rings around one face

Let F be a face of S, and let L1, ..., Lm be simple closed rings that together have each edge with F to its left once, and no other edge. Then exactly one of them is an outer ring, and with the others as holes they are a part that meets 7 and 8 and whose points are those of F.

1. *F is to the left of the whole ring Li.* F meets no edge, so it lies on one side of Li, and that is the left one, as it lies left of the edges of Li.
2. *D(Li) and D(Lj) have no point in common, for i ≠ j.* Each point of Lj is a limit of points of F, so by 1 none is in the open set D(Li). So D(Li), which is in one piece, lies on one side of Lj. Take a point inside an edge of Li. It is not on Lj, and it is a limit of points of F, so it is on the left of Lj. Near it there are points of D(Li). So all of D(Li) is on the left of Lj.
3. *t(L1, p) + ... + t(Lm, p) is 1 for p in F, and 0 for all others.* F is bounded, as t is 0 far away, so both sides are 0 there. Both change across the edges with F to their left only, and there by the same: the point to the right is not in F, by step 0. The plane without the corners is in one piece, so they are equal everywhere.
4. *One outer ring.* By 3 there is at least one. Two would have right sides that both reach far away, against 2.
5. *7 and 8.* 7 is known 2. By 2 the insides of two holes have no point in common, and none has a point in common with the outside of the outer ring. So the sum in 3 is 1 exactly where the outer ring goes round p and no hole does.

## Lemma 2. Pieces and circles

Let L1, ..., Lm be simple closed rings with no edge twice, of which no two right sides D(Li), D(Lj) have a point in common. Let U be the sphere without all D(Li) and all Li. Draw a graph B: a node for each ring, a node for each corner that lies on two rings or more, and a link where the corner lies on the ring. Then **U has 1 + k pieces, where k is the number of independent circles of B**, that is links - nodes + pieces of B.

*Proof.* Let H be the drawing of all these rings, s the number of common corners, m(q) the number of rings at the corner q, and c the number of pieces of H, which is that of B. A ring has as many edges as corners, so E - V is the sum of m(q) - 1 over the common corners: links - s. By Euler H has 1 + c + links - s faces. Each D(Li) is one of them: it is in one piece, its border is in H, and no ring enters it, as an open set without a point of D(Lj) has none of its closure either. These are m faces, all different. The others are the pieces of U: 1 + c + links - s - m. ∎

*Condition 9 says that B has no circle.* Put the rings in the order of condition 9. Each new one is a new node with at most one link to a corner that was there, so no circle is closed. The other way round, let B have no circle. Begin with any ring, go on with rings that touch one that was taken as long as there are any, and then begin again in another piece of B. Had a new ring two corners in common with those before it, these would be in one piece of B already, and the two links would close a circle. ∎ So the order can begin with any ring, the outer one too.

**C** follows. In a part that meets 5 to 8 the insides of the holes have no point in common and lie in the outer ring, off the edges by 8, and so everywhere, as these sets are open. So the right sides are as lemma 2 asks, and U is the inside of the part.

## A. There is an answer

Around a corner the edges that begin and those that end take turns: by step 0 S is next to an edge that begins on the side against the clock, and next to one that ends on the side with the clock, and never on both sides. So each edge that ends has a next one that begins, with a wedge of S and no edge between them. Going on in this way one walks in closed ways, each edge is in one of them once, and the same face F is to the left all the way: from the left of the edge through the wedge to the left of the next edge. Cut such a way at each corner that comes back. What is cut off is a ring that passes no corner twice, and so is the rest in the end. Take all rings from all closed ways that have the same F to their left. By lemma 1 they are one part, and its points are F. So 5 to 8 hold, and no point is in two parts, as faces have no point in common.

Condition 9: let U be as in lemma 2 for this part. Off G its points are those of F. No edge passes through U: both its sides would be in F, and the right one is not in S. A corner in U would have an edge in U beside it. So U is F, which is in one piece, and by lemma 2 condition 9 holds. ∎

## B. There is no other

Take any parts that meet 5 to 9, and one part P of them.

1. *P has the points of one face.* By 7 and 8 the turns of its rings add up to 1 at its points and to 0 elsewhere. By 5 each edge is in one ring once. So by known 1 its points are on the left of each of its own edges and not on the right, and nothing changes across the edges of other parts. Let U be the inside as in lemma 2. No edge of another part Q passes through U: the points to its left are in Q, and as nothing changes for P there they are in P as well, against 8. A corner in U would have such an edge beside it. So U meets no edge and no corner, and by C it is in one piece: it lies in one face F. No edge passes through F, so the turns of P are 1 in all of it. So U is F.
2. *The edges of P are those with F to their left.* Those of P have it there. An edge with F to its left is in some part, by 5, whose points are to its left, so this part is P. So another answer has the same parts as sets of points and as sets of edges: its parts too are faces, and by 5 and step 0 each face of S has a part.
3. *The rings are the same.* Let R1, ..., Rm be the rings of P in the order of condition 9, and C a simple closed way of edges of P. If C has an edge of Rm, follow it: at the corners of Rm that no other ring has it can only go on along Rm. There is at most one other corner on Rm, and C can not leave there and come back, as it passes it once. So C is Rm. Else C is in the first m - 1 rings, and the same holds there. So each simple closed way is one of the rings. By 5 and 6 the rings of the other answer are such ways, and have the same edges once each. So they are the same rings.
4. *Which is the outer one* is said by 7: a ring goes round some point, 1 time for an outer ring and -1 times for a hole.
5. *The order is one*, as a ring has one lowest corner by 6, and two rings have different first edges by 5. ∎

## The short argument that stood beside the rule

It had four steps. (a) and the end of (c) are right as they stand. The others are right and need more:

| Step | What has to be added |
|---|---|
| (a) the "in" of a part changes across its own edges, and by condition 1 no other edge lies inside it | the second half needs 8, "no point is in two parts", and not condition 1 alone: with 1 it is the *sum* over all parts that is 1 or 0. For level edges it needs condition 2 |
| (b) by 9 and Janiszewski the inside is in one piece | Janiszewski speaks of the closed discs, and 9 of corners. That two discs meet in common corners only has to be said: their open sides have no point in common, by 8, and rings meet in corners only, by 3. It has to be used once for each ring, each time with all before it. The order need not begin with the outer ring here |
| (c) the rings hang together like a tree | right, by the count of links in lemma 2. "Tree" is a forest: rings can touch nothing |
| (d) every block of the border of a face is one simple ring | right, but it needs that no edge has the same face on both sides (step 0), and it does not say why 7, 8 and 9 hold. That is lemma 1, and lemma 2 in the other direction |

The sentence in the rule, "the order of condition 9 can be taken with the outer ring first", is right, and its reason is the forest.

## With a prover

That conditions 1 to 4 leave one list of edges is proved in Vox (`one_list_of_edges` in [native/repaired_outlines](../../../native/repaired_outlines/README.md#one-list-only)), and nothing of A, B and C is. Neither the polygon with its two sides nor Euler's formula for drawings is in the Mathlib that this repository has (searched by name, 31 December 2026). So:

- **B in full** needs known 2 in part, and only the easy half of Euler: that a new edge cuts at most one face in two, and none when it closes no circle. The turns come from condition 7. It would be a project of its own, larger than `one_list_of_edges`, which stays with points beside points and never speaks of "in one piece".
- **A, or that the walk always succeeds**, needs all of known 2, both halves of Euler, that rings lie one in the other, and then the program step by step. It is the larger of the two.
- **A smaller statement that is worth it**: step 3 of B by itself. "When two answers divide the edges among the parts in the same way, they are the same answer." It speaks of finite lists only, of no plane, and it is the part of B at which a slip would be easiest.

For the use of the polygons neither is needed: the points are the same with each answer (condition 1 with 5 to 8, which is proved), and an answer that is not found is said.
