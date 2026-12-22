# Radial order and triangle orientations

In the seven-site crossing bound, choose a pivot at the origin and use axes in which the other six sites have positive first coordinate. Any four sites in increasing slope order give the four oriented triangles in the order ABC, ABD, ACD, BCD. Their positive-orientation signs change at most once. The Lean lemma `SevenSites.one_change_radial_packet` proves this directly for four points.

The change of coordinates sends $(x,y)$ to $(y/x,1/x)$. The original oriented double area is the new oriented double area multiplied by the product of the three positive first coordinates. For four points in the new chart, let $p,q,r$ be the three positive horizontal gaps and let $A,B,C,D$ be the four oriented double areas. Then

$$
qB=(q+r)A+pD,\qquad qC=rA+(p+q)D,\qquad (q+r)C-rB=(p+q+r)D.
$$

The first two identities settle the case where the end signs agree. The third rules out the reversal of the two middle signs when the end signs differ.

For the points $(1,-2),(4,-4),(2,2),(5,15)$, the slopes are $-2,-1,1,3$. The signed double areas computed in the original coordinates are $14,59,1,-44$. In the chart they are $7/4,59/20,1/10,-11/10$. The scaling identity gives the same four signs.

Run `lean --trust=0 -DwarningAsError=true research/radial-packet/RadialPacket.lean` with the topic's Lean 4.35.0 and Mathlib revision. The checked declaration uses only `propext`, `Classical.choice` and `Quot.sound`.

For a quadruple with nonzero triangle determinants, an even number of positive turns forces one of the three disjoint segment pairings to intersect. With an extreme pivot and three radially ordered sites, the middle ray crosses the chord between the other two sites when their triangle has positive orientation. The Lean module converts the count conditions into the two strict opposite-side tests and constructs segment intersection points. For $(0,0),(2,0),(2,1),(1,2)$, the four turns are $2,4,3,1$. The extreme-pivot crossing is $(8/5,4/5)$. [Crossing lemmas](SevenCrossings.lean) · [Checked opposite-side test](https://github.com/chronoai-kai/L4H-20261216-162240-84EF-UniversalPointSetsForPlanarGraphsThroughEleven/blob/fc7e53d3df87cf052af0b8624924d84b91c70c12/research/order-type-crossing/CrossingSoundness.lean)

Run the crossing module from the topic root with the pinned Lean and Mathlib environment.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/radial-packet
  export LEAN_PATH="$research:$LEAN_PATH"
  lean --trust=0 --root=../targets/proposition \
    -o "$research/Target.olean" ../targets/proposition/Target.lean
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/SevenCrossings.lean"
'
```

The finite seven-site certificate still needs to be linked to these geometric lemmas and to the graph counting argument. The counting strategy comes from Jean Cardinal, Michael Hoffmann and Vincent Kusters. ElonSG described the seven-site refinement and AlyciaBHZ checked its finite Boolean inequality. [Paper](https://doi.org/10.7155/jgaa.00374) · [Geometric argument](https://github.com/lean4human/L4H-20261216-162240-84EE-NoUniversalSetsOfMatchingOrderFromFifteen/issues/2#issuecomment-7786111700) · [Boolean certificate](https://github.com/lean4human/L4H-20261216-162240-84EE-NoUniversalSetsOfMatchingOrderFromFifteen/issues/2#issuecomment-7935862474)

The original Lean proof and explanation are offered under CC BY 4.0.
