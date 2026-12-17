# Zilber's exponential-algebraic closedness conjecture in three variables

Paper: *Zilber's exponential-algebraic closedness conjecture in three variables* ([doi:10.5281/zenodo.25343315](https://doi.org/10.5281/zenodo.25343315)).

Julius Chandler, XTT. AI systems produced the results, proofs and Lean formalisation under the author’s direction at XTT.

Every irreducible closed subvariety of ℂ³ × (ℂ∗)³ that is free and rotund contains infinitely many distinct points $(z,\exp z)$, with exponentiation taken coordinatewise. The first theorem below applies to any subset of ℂ³ × ℂ³ containing such a subvariety. The second gives existence.

```lean
Eac3.eac_three_infinite : ∀ V : Set (Eac3.Pt 3), Eac3.FreeRotund V → Eac3.InfExp V
Eac3.eac_three : ∀ V : Set (Eac3.Pt 3), Eac3.FreeRotund V → ∃ z, Eac3.ExpPt V z
```

In [Defs.lean](Eac3/Defs.lean), `Pt 3` stores the additive triple first. `ExpPt V z` means $(z,\exp z)\in V$, and `InfExp V` means that the set of such $z$ is infinite.

`FreeRotund V` requires one nonempty witness $W\subseteq V$ closed in ℂ³ × (ℂ∗)³ with prime vanishing ideal (`IsClosedG`, `IsIrred`). For every nonzero integer row $m$, both $m\cdot z$ and $w^m$ must be nonconstant on $W$ (`AddFree`, `MulFree`). For every square integer matrix $A$, `Rotund` requires the closure of the image of $W$ under $(z,w)\mapsto (Az,w^A)$ to have Krull dimension at least the rank of $A$ over ℚ. The rows of $A$ give the exponents of $w^A$.

## Build

With [elan](https://github.com/leanprover/elan) installed, run these commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

The first command fetches the pinned dependencies and mathlib cache. Once these are available, the remaining commands work offline. `Axioms.lean` checks the two types above and reports the axioms of 22 results. See [VERIFY.md](VERIFY.md) for the source digest and two checks of the proof export.

<details>
<summary>Optional stages for a resource-limited build</summary>

For a staged build, run the following after `lake exe cache get`, then finish with `lake build` and `lake env lean Axioms.lean`. Lake reuses completed targets.

```sh
export LEAN_NUM_THREADS=1
lake build EAC21.RootInterface
lake build EAC21.Multi EAC21.Unary EAC21.Determinant EAC21.Geometric
lake build EAC21.Survivors
lake build EAC21.IntegerBlocks EAC21.Main
lake build Eac3.SheetBalls Eac3.LegChange
lake build Eac3.LegReduction Eac3.RationalSurface
lake build Eac3.RealSurface Eac3.Cut Eac3.QuotientSurface
```

</details>

## Results

Unless marked otherwise, names are in `Eac3` and files in [Eac3/](Eac3/). Rank means the rank of the lattice of characters algebraic over the additive function field. [Main.lean](Eac3/Main.lean) supplies the hypotheses of the rank-two lift and rank-one split.

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem 1.1, infinitely many points | `eac_three_infinite` | [Main.lean](Eac3/Main.lean) |
| One-point corollary | `eac_three` | [Main.lean](Eac3/Main.lean) |
| Lemma 2.1, cut from dimension $k$ to $k-1$ for $k\ge4$ | `lemmaR2` | [Cut.lean](Eac3/Cut.lean) |
| Lemma 2.1, iteration and return to the original set | `propR` | [ReductionR.lean](Eac3/ReductionR.lean) |
| Theorem 2.2, dominant $n$-fold, infinitely many points avoiding the zeros of a nonzero polynomial in the additive coordinates | `dense_exponential` | [DenseCone.lean](Eac3/DenseCone.lean) |
| Theorem 2.3, additively free threefold in $G_3$ over a curve, infinitely many points | `mantovaMasser` | [Curve.lean](Eac3/Curve.lean) |
| Theorem 2.4, EAC21 with $a=1$ over a curve, infinitely many points outside a proper closed subset | `Curve.infinite_off` | [CurveDensity.lean](Eac3/CurveDensity.lean) |
| Proposition 3.1, curve case of the two-pair quotient | `e2Full` | [CurveCases.lean](Eac3/CurveCases.lean) |
| Proposition 3.1, quotient surface | `quotientSurface3` | [QuotientSurface.lean](Eac3/QuotientSurface.lean) |
| Proposition 3.1, rank-two lift | `case_h1` | [ProjectionCases.lean](Eac3/ProjectionCases.lean) |
| Rank one, choice of factor | `rank_one_top_split` | [SurfaceSplit.lean](Eac3/SurfaceSplit.lean) |
| Rank one, conclusion in the original coordinates | `case_h2_split` | [SurfaceSplit.lean](Eac3/SurfaceSplit.lean) |
| Section 5, rational factor in normal coordinates | `rationalSurface` | [RationalSurface.lean](Eac3/RationalSurface.lean) |
| Section 6, real zeros not Zariski dense | `Leg.complex_case` | [LegComplex.lean](Eac3/LegComplex.lean) |
| Section 7, real direction in transverse coordinates | `realTransverseSurface` | [RealSurface.lean](Eac3/RealSurface.lean) |
| Proposition 3.2, any eligible factor at rank at most one | `nonInertFactor` | [RealSurface.lean](Eac3/RealSurface.lean) |
| Proposition 8.1, scalar sum for dependent (x, t) | `Inert.sumZeroDependent` | [DepSum.lean](Eac3/DepSum.lean) |
| Proposition 8.1, scalar sum for independent (x, t) | `Inert.sumZeroIndependent` | [InertIndependent.lean](Eac3/InertIndependent.lean) |
| Proposition 8.1, rank one in normal coordinates | `Inert.solve_plane` | [InertSum.lean](Eac3/InertSum.lean) |

<details>
<summary>Full declaration index by section</summary>

Equation numbers refer to the paper. Several rows may implement one statement.

**Theorems and reductions (§§1–3)**

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem 1.1 | `eac_three_infinite` | [Main.lean](Eac3/Main.lean) |
| One-point corollary | `eac_three` | [Main.lean](Eac3/Main.lean) |
| Lemma 2.1, dimension | `dim_eq_trdeg_fraction` | [Dimension.lean](Eac3/Dimension.lean) |
| Lemma 2.1, parameter | `Cut.exists_parameter` | [CutAvoid.lean](Eac3/CutAvoid.lean) |
| Lemma 2.1, field | `Cut.choose_field` | [CutDegree.lean](Eac3/CutDegree.lean) |
| Lemma 2.1, locus | `Cut.exists_locus_subset` | [CutConstants.lean](Eac3/CutConstants.lean) |
| Lemma 2.1, one cut | `lemmaR2` | [Cut.lean](Eac3/Cut.lean) |
| Lemma 2.1, iteration | `propR` | [ReductionR.lean](Eac3/ReductionR.lean) |
| Theorem 2.2, dominant $n$-fold, polynomial avoidance | `dense_exponential` | [DenseCone.lean](Eac3/DenseCone.lean) |
| Theorem 2.3, additively free threefold in $G_3$ over a curve | `mantovaMasser` | [Curve.lean](Eac3/Curve.lean) |
| Free curve case | `mantovaMasser_free` | [CurveCases.lean](Eac3/CurveCases.lean) |
| Infinitely many logarithmic values | `Curve.log_values` | [CurveValues.lean](Eac3/CurveValues.lean) |
| Matching outside a finite set | `Curve.match_log` | [CurveValues.lean](Eac3/CurveValues.lean) |
| Invariance for a constant character | `Curve.sweep_subset_pair` | [CurveOrbit.lean](Eac3/CurveOrbit.lean) |
| Theorem 2.3, constant character | `Curve.constant_character` | [Curve.lean](Eac3/Curve.lean) |
| Theorem 2.4, polynomial test | `Curve.test` | [CurveDensity.lean](Eac3/CurveDensity.lean) |
| Theorem 2.4, closed-set avoidance | `Curve.infinite_off` | [CurveDensity.lean](Eac3/CurveDensity.lean) |
| §2, projection cases | `projPrimeCases` | [PrimeDimension.lean](Eac3/PrimeDimension.lean) |
| §3, saturation | `MV_saturated` | [Field.lean](Eac3/Field.lean) |
| §3, rank bound | `dimNotAlg3` | [FunctionDimension.lean](Eac3/FunctionDimension.lean) |
| §3, change of variables | `infExp_of_act` | [Change.lean](Eac3/Change.lean) |
| Proposition 3.1, basis | `normalForm1` | [NormalForm.lean](Eac3/NormalForm.lean) |
| Proposition 3.1, invariance | `hInvariance3` | [FreeCoordinate.lean](Eac3/FreeCoordinate.lean) |
| Proposition 3.1, image | `quotientSurface3` | [QuotientSurface.lean](Eac3/QuotientSurface.lean) |
| Proposition 3.1, exclusion | `dimProjLe` | [PrimeDimension.lean](Eac3/PrimeDimension.lean) |
| Proposition 3.1, curve | `e2Full` | [CurveCases.lean](Eac3/CurveCases.lean) |
| Proposition 3.1, rank-two lift | `case_h1` | [ProjectionCases.lean](Eac3/ProjectionCases.lean) |
| §3, choice of factor | `rank_one_top_split` | [SurfaceSplit.lean](Eac3/SurfaceSplit.lean) |
| Proposition 3.2 | `nonInertFactor` | [RealSurface.lean](Eac3/RealSurface.lean) |

**Lifting and estimates (§4)**

| Result in the paper | Lean declaration | File |
|---|---|---|
| Lemma 4.1, simple roots | `Surface.sep_coord` | [SurfaceSeparate.lean](Eac3/SurfaceSeparate.lean) |
| Lemma 4.1, all roots | `Leg.all_roots_lift` | [LegLift.lean](Eac3/LegLift.lean) |
| Lemma 4.1, branches | `root_branches` | [ConeBranches.lean](Eac3/ConeBranches.lean) |
| Lemma 4.1, logarithms | `analytic_log_on_convex` | [ConeLog.lean](Eac3/ConeLog.lean) |
| Lemma 4.1, simultaneous lift | `surface_section` | [SurfaceSection.lean](Eac3/SurfaceSection.lean) |
| Lemma 4.1, given point | `Inert.xt_sheets` | [InertSheets.lean](Eac3/InertSheets.lean) |
| Lemma 4.2, bounds | `Sheet.combine_bounds` | [SheetBounds.lean](Eac3/SheetBounds.lean) |
| Lemma 4.2, graphs | `sheet_on_balls` | [SheetBalls.lean](Eac3/SheetBalls.lean) |
| Lemma 4.2, central rate | `Sheet.isolated_rate` | [SheetRate.lean](Eac3/SheetRate.lean) |
| Lemma 4.2, slopes | `real_sheet` | [SheetReal.lean](Eac3/SheetReal.lean) |
| Lemma 4.2, gradient | `Sheet.graph_gradient` | [SheetSlope.lean](Eac3/SheetSlope.lean) |
| Lemma 4.3, derivative bound (4M+2)/s | `fderiv_norm_le` | [ConeContraction.lean](Eac3/ConeContraction.lean) |
| Lemma 4.3 | `local_exp_fixed` | [LocalFixed.lean](Eac3/LocalFixed.lean) |

**Integral normal (§5)**

| Result in the paper | Lean declaration | File |
|---|---|---|
| §5, coordinates | `Surface.rational_normal_form` | [SurfaceNormal.lean](Eac3/SurfaceNormal.lean) |
| §5.1, monodromy | `Sheet.finite_period` | [SheetPeriod.lean](Eac3/SheetPeriod.lean) |
| §5.1, extension | `Sheet.removable_parameter` | [SheetRemovable.lean](Eac3/SheetRemovable.lean) |
| §5.1, alternatives | `RationalFactor.ramified_chart` | [SheetChart.lean](Eac3/SheetChart.lean) |
| §5.2, slices | `RationalFactor.independent_slice` | [RationalDensity.lean](Eac3/RationalDensity.lean) |
| §5.2, density | `RationalFactor.graph_ideal` | [RationalGraph.lean](Eac3/RationalGraph.lean) |
| §5.2, conclusion | `RationalFactor.bounded_sheet` | [RationalBounded.lean](Eac3/RationalBounded.lean) |
| §5.3, phase | `RationalFactor.phase_root` | [RationalPhase.lean](Eac3/RationalPhase.lean) |
| §5.3, balls | `RationalFactor.pole_balls` | [RationalPoleBalls.lean](Eac3/RationalPoleBalls.lean) |
| §5.3, dominance | `RationalFactor.pole_tests` | [RationalTests.lean](Eac3/RationalTests.lean) |
| §5, normal coordinates | `rationalSurface` | [RationalSurface.lean](Eac3/RationalSurface.lean) |

**Complex direction (§6)**

| Result in the paper | Lean declaration | File |
|---|---|---|
| Lemma 6.1, first row | `Leg.normal_character` | [LegNormal.lean](Eac3/LegNormal.lean) |
| Lemma 6.1, coordinates | `Leg.normal_change` | [LegChange.lean](Eac3/LegChange.lean) |
| (6.2), coefficients | `Leg.profiles` | [LegProfile.lean](Eac3/LegProfile.lean) |
| Lemma 6.2, root slopes | `Leg.near_slope` | [LegSlope.lean](Eac3/LegSlope.lean) |
| (6.3), upper estimate | `Leg.root_slope_upper` | [LegDominant.lean](Eac3/LegDominant.lean) |
| (6.3), lower estimate | `Leg.root_slope_lower` | [LegDominant.lean](Eac3/LegDominant.lean) |
| (6.3), an attained slope | `Leg.dominant_slope` | [LegDominant.lean](Eac3/LegDominant.lean) |
| (6.3), Viète bound | `Leg.max_root_bound` | [LegVieta.lean](Eac3/LegVieta.lean) |
| Lemma 6.2, separation | `Leg.pair_estimates` | [LegEncode.lean](Eac3/LegEncode.lean) |
| Lemma 6.2, gap | `Leg.root_gap` | [LegJoint.lean](Eac3/LegJoint.lean) |
| Lemma 6.2 | `Leg.joint_slopes` | [LegJoint.lean](Eac3/LegJoint.lean) |
| §6.2, direction | `Leg.direction` | [LegDirection.lean](Eac3/LegDirection.lean) |
| §6.2, balls | `Leg.complex_balls` | [LegComplex.lean](Eac3/LegComplex.lean) |
| §6.2, simultaneous lift | `Leg.select_pair` | [LegSelect.lean](Eac3/LegSelect.lean) |
| §6.2, fixed point | `Leg.fixed` | [LegFixed.lean](Eac3/LegFixed.lean) |
| §6, complex direction | `Leg.complex_case` | [LegComplex.lean](Eac3/LegComplex.lean) |

**Real direction (§7)**

| Result in the paper | Lean declaration | File |
|---|---|---|
| §7.1, direction | `RealCase.real_direction` | [RealDirection.lean](Eac3/RealDirection.lean) |
| (7.1) | `RealCase.approximate` | [RealApproximation.lean](Eac3/RealApproximation.lean) |
| (7.2) | `RealCase.large_patches` | [RealLarge.lean](Eac3/RealLarge.lean) |
| §7.2, two relations | `RealCase.two_balances` | [RealLines.lean](Eac3/RealLines.lean) |
| (7.3) | `RealCase.character_lines` | [RealChoice.lean](Eac3/RealChoice.lean) |
| (7.4), sector stability | `RealCase.stable_of_sector` | [RealBand.lean](Eac3/RealBand.lean) |
| (7.4), evaluation comparison | `RealCase.close_eval` | [RealProduct.lean](Eac3/RealProduct.lean) |
| (7.4), strip consequences | `RealCase.strip_tests` | [RealTests.lean](Eac3/RealTests.lean) |
| (7.5), centre bound and Lipschitz estimates | `RealCase.lifted_section` | [RealLift.lean](Eac3/RealLift.lean) |
| §7.4, crossing | `RealCase.get_crossing` | [RealMove.lean](Eac3/RealMove.lean) |
| §7.5, periods | `RealCase.choose_correction` | [RealCorrection.lean](Eac3/RealCorrection.lean) |
| §7.5, contraction | `RealCase.solve_tail` | [RealTail.lean](Eac3/RealTail.lean) |
| §7.5, zero | `tube_zero` | [TubeZero.lean](Eac3/TubeZero.lean) |
| §7, transverse coordinates | `realTransverseSurface` | [RealSurface.lean](Eac3/RealSurface.lean) |

**Pure power (§8)**

| Result in the paper | Lean declaration | File |
|---|---|---|
| §8, change of basis | `normalFormT` | [NormalForm.lean](Eac3/NormalForm.lean) |
| §8.1, fibre equation | `Inert.plane_lift` | [InertEquation.lean](Eac3/InertEquation.lean) |
| §8.1, spanning | `Inert.support_full` | [InertSupport.lean](Eac3/InertSupport.lean) |
| (8.2) | `Inert.projection_exp_test` | [DepProjection.lean](Eac3/DepProjection.lean) |
| §8.2, subsums | `Inert.avoid_subsums` | [DepSubsum.lean](Eac3/DepSubsum.lean) |
| §8.2, fibre curve | `Inert.fibre_prime` | [DepFibre.lean](Eac3/DepFibre.lean) |
| §8.2, independence | `Inert.specialize_zero` | [DepIndependence.lean](Eac3/DepIndependence.lean) |
| §8.2, zeros | `Inert.curve_germ_zeros` | [DepMass.lean](Eac3/DepMass.lean) |
| (8.1), dependent pair | `Inert.sumZeroDependent` | [DepSum.lean](Eac3/DepSum.lean) |
| §8.3, all roots | `Inert.xt_relation` | [InertRelation.lean](Eac3/InertRelation.lean) |
| §8.3, exclusions | `Inert.xt_exclude` | [InertRelation.lean](Eac3/InertRelation.lean) |
| §8.4, ratios | `Inert.ratio_avoid` | [InertRatio.lean](Eac3/InertRatio.lean) |
| (8.3), sides interchanged | `Inert.remove_term` | [InertCauchy.lean](Eac3/InertCauchy.lean) |
| (8.3), nonzero coefficients | `Inert.elimination_nonzero` | [InertEliminate.lean](Eac3/InertEliminate.lean) |
| (8.5) | `Inert.isolate_all` | [InertIsolate.lean](Eac3/InertIsolate.lean) |
| §8.5, logarithms | `Inert.log_comparison` | [InertLogBound.lean](Eac3/InertLogBound.lean) |
| §8.5, oscillation | `Inert.oscillation` | [InertOscillation.lean](Eac3/InertOscillation.lean) |
| Lemma 8.2, $6D+36C(1+\log M)$ | `Inert.disk_estimate` | [InertDisk.lean](Eac3/InertDisk.lean) |
| §8.6, finite pole | `Inert.pole_point` | [InertPolePoint.lean](Eac3/InertPolePoint.lean) |
| §8.6, growth | `Inert.xt_growth` | [InertGrowth.lean](Eac3/InertGrowth.lean) |
| §8.7, bounds | `Inert.uniform_tests` | [InertUniform.lean](Eac3/InertUniform.lean) |
| §8.7, iteration | `Inert.propagate` | [InertPropagation.lean](Eac3/InertPropagation.lean) |
| (8.1), independent pair | `Inert.sumZeroIndependent` | [InertIndependent.lean](Eac3/InertIndependent.lean) |
| §8.7, large root | `Inert.ratio_le_root` | [InertIndependent.lean](Eac3/InertIndependent.lean) |
| (8.1) | `Inert.sumZero` | [InertIndependent.lean](Eac3/InertIndependent.lean) |
| Proposition 8.1, rank one in normal coordinates | `Inert.solve_plane` | [InertSum.lean](Eac3/InertSum.lean) |
| Proposition 8.1, normal coordinates with pure leading power | `theoremT` | [InertIndependent.lean](Eac3/InertIndependent.lean) |

**Combining the cases**

| Result in the paper | Lean declaration | File |
|---|---|---|
| §3, rank one | `case_h2_split` | [SurfaceSplit.lean](Eac3/SurfaceSplit.lean) |
| Threefold case | `eac_dim3` | [ProjectionCases.lean](Eac3/ProjectionCases.lean) |

**EAC21 inputs**

Names and paths here are relative to `EAC21`. Its polynomials put the torus variables first. The first entry gives smooth transverse density for every translate $a$.

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem 2.4 | `dense_transverse_points` | [Main.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Main.lean) |
| Curve codimension | `codim_of_curve_dimension` | [Rotund.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Rotund.lean) |
| Height bound | `height_add_dimension_le` | [Dimension.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Dimension.lean) |
| Lemma 4.1, local roots | `implicit_scalar` | [Implicit.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Implicit.lean) |
| Lemmas 4.1–4.2, §5.2, evaluation | `analyticAt_eval_base` | [Reduction.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Reduction.lean) |
| Lemma 4.2, derivatives | `eval_direction` | [Jacobian.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Jacobian.lean) |
| §5.2, identities | `polynomial_zero_of_eventually` | [Parametrization.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Parametrization.lean) |
| §8.1, generic equation | `generic_equation` | [Generic.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Generic.lean) |
| §8.2, pole | `Place.at_infinity` | [CurvePole.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/CurvePole.lean) |
| §8.2, independence | `Roots.exponential_independent` | [Roots.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/Roots.lean) |
| §8.2, zero estimate | `Roots.positiveMass_expSum` | [RootsGrouping.lean](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/blob/f427906ba88a5a2e535999bd12ed0492c3d7d4d3/EAC21/RootsGrouping.lean) |

</details>

## Scope

The theorem is unconditional. It asserts neither genericity nor Zariski density in general. The new case is a threefold whose additive image has a surface as its closure. For a dominant projection with $\dim V=n$, any proper closed subset has additive image of dimension below $n$, so polynomial avoidance gives density. For threefolds over curves, Lean uses EAC21 in the free case and matches logarithms outside finite sets in the constant-character case. Both scalar results in Proposition 8.1 allow an arbitrary nonzero polynomial test on the base. The proof uses it to exclude finitely many first coordinates.

## Third-party code

- ZiconMiyonowiki’s [EAC21](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21) proves density of smooth transverse exponential points in the relative hypersurface case. We use this over curves and in the fourfold test, along with EAC21 results on exponential sums, curve germs, dimension, generic equations and analytic functions. Lake fetches EAC21 separately. The pinned revision has no licence file.
- Two files on dimension from [OpenAI's math library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/DivisorClass/Chern) are included under [ThirdParty/OAI](ThirdParty/OAI) with their Apache 2.0 licence. The file headers describe the local import path and the extract used for integral extensions.
- [mathlib](https://github.com/leanprover-community/mathlib4) supplies the general algebra, geometry and analysis.

## Versions

- Lean toolchain: `leanprover/lean4:v4.36.0`
- mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- EAC21: `f427906ba88a5a2e535999bd12ed0492c3d7d4d3`
- OpenAI math: `d8a83e95f2784780115951f4e26343f0de305676`

## Licence

[Apache 2.0](LICENSE) for the files in this repository. This licence does not extend to external dependencies.
