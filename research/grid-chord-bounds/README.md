# Grid chords through two adjacent points

For grid spacing $g>1$, a rotated unit square that contains two adjacent grid points meets at most three grid lines. The chord through the points has length at most $1/c$ after choosing $c\ge s\ge0$ with $c^2+s^2=1$. The two perpendicular chords have combined length at most $(c+s-g)/(cs)$, because the tile's projection width is $c+s$ and each outer chord requires depth at least its length times $cs$. The other parallel grid lines miss the tile by the chord height bound. The three chord lengths sum to at most $3\sqrt2-2g$. The diamond centered at the midpoint attains equality for $1<g\le\sqrt2$.

GridSections.lean checks the chord inequalities for any endpoints in the tile, using the exact inclusion predicate from the frozen target. The geometry works for closed chords and allows endpoints to coincide. Axis normalization and counting weights across the covering are separate steps in applying these lemmas to the full conjecture. [Frozen target](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/blob/5b0e9369f3ee65574593d18d2ad8fcc9f838c677/lean/targets/proposition/Target.lean)

Sira Sriswasdi developed the grid proof for order four. AlyciaBHZ's order-five and order-six argument gives the section depth estimate. Our Lean proof derives it directly from the two inequalities in the frozen target and combines it with a sharp bound for tiles containing two adjacent grid points. [Sriswasdi, section 5](https://arxiv.org/pdf/2609.15876v1) · [AlyciaBHZ's section estimates](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7879530180)

The following command uses Lean 4.35.0 from the topic's Mathlib environment.

~~~sh
cd lean/environment
lake env lean --trust=0 -DwarningAsError=true ../../research/grid-chord-bounds/GridSections.lean
~~~

The axiom audit printed only propext, Classical.choice and Quot.sound for the geometric inequalities. Original Lean code and explanations are licensed under CC BY 4.0.

Applying the public strip and section inequalities with the exact factor $1/\sqrt2$ gives $n<8{,}992{,}832$. The Lean file checks this numerical implication. The section and strip hypotheses come from AlyciaBHZ's written argument. [Arithmetic](LargeOrderCutoff.lean) · [Strip and section argument](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7897413984)
