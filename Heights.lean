/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Heights.Absolute.Basic
import Heights.Absolute.Extension
import Heights.Absolute.Northcott
import Heights.Absolute.RootBound
import Heights.ArchimedeanAlgebraicRealization
import Heights.Certificates
import Heights.Curve.Compactness
import Heights.Curve.CondDivisor
import Heights.Curve.CondHeight
import Heights.Curve.Conductor
import Heights.Curve.DivisorHeight
import Heights.Curve.Integrality
import Heights.Curve.KummerPoint
import Heights.Curve.LinearEquiv
import Heights.Curve.ModelChange
import Heights.Curve.Pullback
import Heights.Curve.TupleHeight
import Heights.Different.Bounds
import Heights.Different.Conductor
import Heights.Different.Kummer
import Heights.Different.NumberField
import Heights.Different.Places
import Heights.Different.QuotientBasis
import Heights.Different.SerreBound
import Heights.Different.SerreCore
import Heights.Different.Unramified
import Heights.IdealFactorization
import Heights.LatticeAffinePoint
import Heights.LatticeAffinePointTopology
import Heights.LatticeCurveTopology
import Heights.LatticeEisenstein
import Heights.LatticePointMapAddition
import Heights.LatticePointMapInjectivity
import Heights.LatticePointMapNegation
import Heights.LatticePointMapTopology
import Heights.LatticeQuotientCompact
import Heights.LatticeQuotientManifold
import Heights.LatticeQuotientPoint
import Heights.LatticeQuotientTopology
import Heights.LatticeWeierstrass
import Heights.Local.Bounded
import Heights.Local.Compactness
import Heights.Local.LimitPlace
import Heights.Local.PlaceEmbedding
import Heights.ModularJ
import Heights.ModularJFibers
import Heights.PeriodPairScaling
import Heights.SilvermanHeight
import Heights.TorsionArchimedean
import Heights.VariableChangeAnalytic
import Heights.VariableChangePoint
import Heights.VeluProduct
import Heights.WeierstrassAddition
import Heights.WeierstrassAdditionDifferential
import Heights.WeierstrassCompactCharts
import Heights.WeierstrassCurveTopology
import Heights.WeierstrassDifferential
import Heights.WeierstrassFibers
import Heights.WeierstrassFiniteAnalytic
import Heights.WeierstrassFiniteManifold
import Heights.WeierstrassInfinityAnalytic
import Heights.WeierstrassPrincipalPart
import Heights.WeierstrassSurjectivity
import Heights.WeilHeight

/-!
# Heights

Formalization of the comparison between (logarithmic) Weil heights and
Silverman's formula-defined elliptic-curve height (cf. [Silv], Proposition
2.1). See `Plans/HeightsSpec.md` for the honesty boundary.

The public API contains the unconditional Weil-height and modular estimates,
constructed formula-level realization data, Silverman's formula-defined
height, and certified and all-curves forms of Proposition 2.1. The
archimedean construction uses surjectivity of modular `j` to choose a matching
fundamental-domain parameter. Same-`j` classification over `ℂ` then supplies an
actual algebraic variable change between the embedded input curve and the
explicit lattice curve, eliminating the complex twisting objection. Its
coordinate map transports the lattice quotient uniformization to the embedded
input curve as an additive equivalence. The source quotient now has an
independently constructed complex-manifold structure for which its projection
from `ℂ` is locally biholomorphic. Every nonsingular complex target has an
equation-defined compact Hausdorff topology, invariant under admissible
variable changes. The affine coordinate change and its inverse are moreover
packaged as an ambient biholomorphism of `ℂ × ℂ`. At every finite curve point,
the two equation derivatives are computed, the complex implicit-function
theorem supplies an analytic graph germ in one coordinate direction, and its
zero-fiber neighborhood gives an open topological chart. Their transition
maps are holomorphic on whole overlaps, giving the affine equation locus an
intrinsic one-dimensional complex-manifold structure. Its ambient coordinate
inclusion is analytic, and every admissible affine variable change is a
biholomorphism for these independently constructed structures. In the
projective `Y ≠ 0` chart at infinity, the homogenized equation now has an
explicit implicit-function branch chart with holomorphic inverse, and its
punctured branch is identified with the affine curve by the rational overlap
formulas. An explicit cubic properness estimate proves that the whole branch
is homeomorphic to the open compact-curve neighborhood obtained by deleting
the affine `y = 0` locus. Lifting the finite and infinity charts through their
open embeddings, and proving both rational mixed transitions holomorphic,
gives the independently topologized compact curve a one-dimensional complex-
analytic `IsManifold` structure. The project still does not prove the explicit
uniformization analytic for this intrinsic structure, formalize periods by
integration, or construct an Arakelov Faltings height.

Two consumers-facing estimates for isogenies of prime degree are also proved:
`Heights.Velu.prod_mul_sum_sub_sum` (Vélu's product formula for translated sums of
`x`-coordinates over a finite subgroup) and `Heights.exists_torsion_x_bound` (the
`x`-coordinates of `N`-torsion points of an elliptic curve over `ℂ` are `O(N²)`, with explicit
dependence on `Δ` and `j`). They are used in `lana-agents/iut` for the cyclic-subgroup bound of
[GenEll], Lemma 3.5.
-/
