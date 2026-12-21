# Order eight with 65 unit squares

Assume the frozen cover predicate with side $L>8$. The grid spacing is $s=L/8>1$. Let $G$ be a tile's sum of chord lengths on the 18 target grid segments. Then $\sum G\ge18L>144$. The following computer-assisted argument uses the section estimates and perimeter count in AlyciaBHZ's public discussion, based on Sriswasdi's grid method. The new parts are the weights for order eight and the boundary estimate for these weights. [Frozen statement](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/blob/5b0e9369f3ee65574593d18d2ad8fcc9f838c677/lean/targets/proposition/Target.lean) · [Perimeter and section estimates](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7879530180) · [Order-seven enclosure](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7897413984)

Place the weighted pattern in each of the 36 cells remaining after removal of the outer rows and columns. Each line of the data file specifies a representative $(a/40,b/40)$ and its per-point weight in units of $10^{-4}$. Extend each representative by square symmetries within its cell. The data contain 276 distinct points of total mass $1.5904$ per cell. If $W$ denotes the sample weight in one tile, the cover implies $\sum W\ge36(1.5904)$. The exact-integer replay gives $G+W\le3.90$ on every interior tile. It upper-bounds the target grid and sample contributions by extending them periodically and using the public order-seven enclosure with the new sample list and threshold. The enlarged domain of centers and angles includes every interior tile, including a tile that lies wholly outside the target. [Weights](eight-deep-orbits.txt) · [Exact enclosure](EightDeepWeights.py)

## Boundary weight

Every sample has distance at least $49s/40>49/40$ from every side. A tile meeting two sides meets adjacent sides since the diameter is $\sqrt2<L$. Its center is within $\sqrt2/2$ of both side lines. The sample's coordinate differences from that center would both exceed $49/40-\sqrt2/2>1/2$, inconsistent with the radius $\sqrt2/2$. Such a tile has zero sample weight.

For a tile meeting just one side, write $b$ for the side chord length. Its intersection with the side line is a full chord, since an intersection extending beyond the side would either contain a corner or be disjoint from the side. Use $c=\cos\theta$, $t=\sin\theta$, $0\le\theta\le\pi/4$ after symmetries, and $w=c+t$. A tile with positive sample weight has $t>0$ since an aligned tile cannot reach depth greater than one from a side it meets. The physical depth from the side to its inward support is at most $w-bct$. This follows from the triangular upper bound on chord length at depth from the outward support. For a sample at physical depth at least $D\ge49/40$ from the side, this implies $b\le(w-D)/(ct)$. At the corresponding horizontal line, the depth from the inward support is at most $w-D$, so the full chord there also has length at most $(w-D)/(ct)$.

For $D\le w\le\sqrt2$, the function $2(w-D)/(w^2-1)$ is increasing. Its derivative has the sign of $-w^2+2Dw-1$, which is decreasing for $w\ge D$ and is positive at $\sqrt2$ since $2D\sqrt2>3$. As $2ct=w^2-1$, we obtain $(w-D)/(ct)\le2(\sqrt2-D)$. In particular $b<0.379$. If the normalized depth is $1+j/40$, then $9\le j\le16$ because $1+17/40>\sqrt2$. Along that periodic row, the allowed interval in grid units of $1/40$ has length less than $80(\sqrt2-1)-2j$. Its sample indices therefore lie in a cyclic run spanning at most $\lfloor80(\sqrt2-1)-2j\rfloor$ steps. The replay finds the eight maximum row weights in units of $10^{-4}$ as $1083,704,643,508,172,161,53,108$. Their sum is 3432. Thus $W\le0.3432<0.553(1-b)$ whenever the tile meets a sample, since $b<0.379$. In all cases $W\le0.553(1-b)_+$.

## Counting

Set $p=3\sqrt2-4$, $q=1-1/\sqrt2$, and $h=2(\sqrt2-1)$. Use the public perimeter estimate with 28 plus an integer $d\ge0$ boundary tiles and $37-d$ interior tiles. For single-side tiles put $D_0=\sum(1-b)_+$ and $E=\sum(b-1)_+$. The perimeter estimate gives $E<h$ and $D_0<d+E$. Its hypotheses are unit squares, a covered target side $L>8$, grid spacing greater than one, and total protruding area less than one. The latter follows from the sum of the 65 tile areas and the covered target area $L^2>64$. The public chord estimates give $G\le2$ on two-side tiles and $G\le2+p(1-b)_++q(b-1)_+$ on single-side tiles. [Perimeter and section estimates](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7879530180)

The preceding bounds give
$$
144+36(1.5904)<\sum(G+W)
\le 2(28+d)+(p+0.553)D_0+qE+3.90(37-d)
<56+37(3.90)+0.91=201.21.
$$
The coefficient of $d$ after substitution is $2-3.90+p+0.553<0$. The perimeter term is bounded by $(p+q+0.553)h<0.91$. The left side is $201.2544$.

Run the enclosure and the boundary arithmetic with Python 3 from the workspace root.

```sh
python3 research/order-eight/EightDeepWeights.py
```

The observed run visits 132,169 boxes, with maximum depth 13. The script reads the neighboring data file and uses integer and rational arithmetic. The candidate weights were selected by a sampled linear program. The stated bound uses the subsequent closed-box integer enclosure, including all angle and center boundaries. The geometry and the integer enclosure are not yet joined in a Lean proof.

The new weights and proof are released under CC BY 4.0. The integer enclosure adapts AlyciaBHZ's linked order-seven code under the same license. Codex agents using GPT-6 prepared the weights, independently checked the geometric estimates, and replayed the certificate.

Lean 4.35.0 also checks the final perimeter contradiction from the stated inequalities. The strict replay uses the topic's Mathlib environment and the declaration depends on propext, Classical.choice and Quot.sound. [Perimeter arithmetic](EightPerimeter.lean)
