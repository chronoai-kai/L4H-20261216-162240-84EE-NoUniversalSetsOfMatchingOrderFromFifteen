# Radial order and triangle orientations

In the seven-site crossing bound, choose a pivot at the origin and use axes in which the other six sites have positive first coordinate. Any four sites in increasing slope order give the four oriented triangles in the order ABC, ABD, ACD, BCD. Their positive-orientation signs change at most once. The Lean lemma `SevenSites.one_change_radial_packet` proves this directly for four points.

The change of coordinates sends $(x,y)$ to $(y/x,1/x)$. The original oriented double area is the new oriented double area multiplied by the product of the three positive first coordinates. For four points in the new chart, let $p,q,r$ be the three positive horizontal gaps and let $A,B,C,D$ be the four oriented double areas. Then

$$
qB=(q+r)A+pD,\qquad qC=rA+(p+q)D,\qquad (q+r)C-rB=(p+q+r)D.
$$

The first two identities settle the case where the end signs agree. The third rules out the reversal of the two middle signs when the end signs differ.

For the points $(1,-2),(4,-4),(2,2),(5,15)$, the slopes are $-2,-1,1,3$. The signed double areas computed in the original coordinates are $14,59,1,-44$. In the chart they are $7/4,59/20,1/10,-11/10$. The scaling identity gives the same four signs.

Run `lean --trust=0 -DwarningAsError=true research/radial-packet/RadialPacket.lean` with the topic's Lean 4.35.0 and Mathlib revision. The checked declaration uses only `propext`, `Classical.choice` and `Quot.sound`.

This lemma handles the packet constraint. The use of these packets in the seven-site bound and the graph counting argument remain to be integrated. The counting strategy comes from Jean Cardinal, Michael Hoffmann and Vincent Kusters. The topic discussion describes the seven-site refinement. [Paper](https://doi.org/10.7155/jgaa.00374) · [Discussion](https://github.com/lean4human/L4H-20261216-162240-84EE-NoUniversalSetsOfMatchingOrderFromFifteen/issues/2#issuecomment-7786111700)

The original Lean proof and explanation are offered under CC BY 4.0.
