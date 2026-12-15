module

public import JSPPenrose.WallExteriorGradient
public import JSPPenrose.BoundaryNormal

/-!
The canonical normal of the retained boundary is the unit gradient of
its defining scalar. Its image under inclusion is the ambient unit
gradient, pointing toward the retained positive side.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Bundle ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

theorem definingFunction_derivative_nonneg_inward :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : BoundaryPoint (Retained function))
    (vector : SpatialTangent point.val)
    (hinward : 0 ≤ mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height point) point.val vector),
    0 ≤ mvfderiv (I := 𝓡∂ 3) (function ∘ (Subtype.val : Retained function → M)) point.val vector := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point vector hinward
  let scalar := function ∘ (Subtype.val : Retained function → M)
  let coordinates := extChartAt (𝓡∂ 3) point.val
  let coordinate := coordinates point.val
  let direction : SpatialPoint := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) coordinates point.val vector
  have hsource : point.val ∈ coordinates.source := mem_extChartAt_source point.val
  have htarget : coordinate ∈ coordinates.target := coordinates.map_source hsource
  have hinverse : coordinates.symm coordinate = point.val := coordinates.left_inv hsource
  have hzero : scalar point.val = 0 :=
    (isBoundaryPoint_iff function hsmooth hinterior hregular point.val).mp point.property
  have hminimum : IsLocalMinOn (scalar ∘ coordinates.symm) (range (𝓡∂ 3)) coordinate := by
    apply Filter.Eventually.of_forall
    intro other
    change scalar (coordinates.symm coordinate) ≤ scalar (coordinates.symm other)
    rw [hinverse, hzero]
    exact (coordinates.symm other).property
  have hcone : direction ∈ posTangentConeAt (range (𝓡∂ 3)) coordinate := by
    apply mem_posTangentConeAt_of_frequently_mem
    have ht : ∀ᶠ time : ℝ in 𝓝[>] 0, 0 < time := self_mem_nhdsWithin
    apply (ht.mono ?_).frequently
    intro time htime
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ coordinate 0 + time * direction 0
    have hcoordinateZero : coordinate 0 = 0 :=
      BoundaryPoint.height_on_boundary point point (mem_chart_source (EuclideanHalfSpace 3) point.val)
    have hdirection : 0 ≤ direction 0 := by
      rwa [BoundaryPoint.height_derivative point
        (mem_chart_source (EuclideanHalfSpace 3) point.val)] at hinward
    rw [hcoordinateZero, zero_add]
    exact mul_nonneg htime.le hdirection
  have hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) scalar (coordinates.symm coordinate) := by
    rw [hinverse]
    exact (hsmooth.comp (inclusion_smooth function hsmooth hinterior hregular)).mdifferentiableAt (by simp)
  have hinverseDerivative := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) htarget
  have hcoordinateDerivative : DifferentiableWithinAt ℝ (scalar ∘ coordinates.symm)
      (range (𝓡∂ 3)) coordinate :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (hscalar.comp_mdifferentiableWithinAt coordinate hinverseDerivative)
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, SpatialPoint) (range (𝓡∂ 3)) coordinate := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact (𝓡∂ 3).uniqueDiffOn coordinate (extChartAt_target_subset_range point.val htarget)
  have hchain := mvfderiv_comp_mfderivWithin coordinate hscalar hinverseDerivative hunique
  have hvalue := congrArg (fun derivative => derivative direction) hchain
  rw [mvfderivWithin_eq_fderivWithin] at hvalue
  have hround := congrArg (fun derivative => derivative vector)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ 3) hsource)
  change mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) coordinates.symm (range (𝓡∂ 3))
    coordinate direction = vector at hround
  change fderivWithin ℝ (scalar ∘ coordinates.symm) (range (𝓡∂ 3)) coordinate direction =
    mvfderiv (I := 𝓡∂ 3) scalar (coordinates.symm coordinate)
      (mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) coordinates.symm (range (𝓡∂ 3))
        coordinate direction) at hvalue
  rw [hround, hinverse] at hvalue
  rw [← hvalue]
  exact hminimum.hasFDerivWithinAt_nonneg hcoordinateDerivative.hasFDerivWithinAt hcone

theorem boundaryUnitNormal_eq_unitGradient (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : BoundaryPoint (Retained function)),
    (restrictedData function hsmooth hinterior hregular data hcompact).boundaryUnitNormal.value point =
      (restrictedData function hsmooth hinterior hregular data hcompact).unitGradient
        (function ∘ (Subtype.val : Retained function → M)) point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let scalar := function ∘ (Subtype.val : Retained function → M)
  have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
    hsmooth.comp (inclusion_smooth function hsmooth hinterior hregular)
  have hzero : function point.val.val = 0 :=
    (isBoundaryPoint_iff function hsmooth hinterior hregular point.val).mp point.property
  have hnonzero : mvfderiv (I := 𝓡∂ 3) scalar point.val ≠ 0 :=
    scalarDerivative_pullback_nonzero function hsmooth hinterior hregular function hsmooth
      point.val (hregular point.val.val hzero)
  have hnormal := actual.unitGradient_isUnitNormalAt actual.boundarySurface.embedded point
    hscalar.contMDiffAt hnonzero (by
      apply Filter.Eventually.of_forall
      intro other
      change function other.val.val = function point.val.val
      rw [hzero]
      exact (isBoundaryPoint_iff function hsmooth hinterior hregular other.val).mp other.property)
  have hinward : 0 ≤ mvfderiv (I := 𝓡∂ 3) scalar point.val (actual.boundaryUnitNormal.value point) :=
    definingFunction_derivative_nonneg_inward function hsmooth hinterior hregular point
      (actual.boundaryUnitNormal.value point)
      (actual.boundaryUnitNormal_height_pos point point
        (mem_chart_source (EuclideanHalfSpace 3) point.val)).le
  apply actual.boundarySurface.embedded.unitNormal_eq_of_nonneg_pairing actual point
    (actual.boundaryUnitNormal.isUnitNormal point) hnormal
  change 0 ≤ actual.metric.inner point.val (actual.boundaryUnitNormal.value point)
    (actual.unitGradient scalar point.val)
  rw [actual.metric.symm point.val, actual.unitGradient_pairing]
  exact mul_nonneg (inv_nonneg.mpr (actual.tangentNorm_nonneg _ _)) hinward

theorem boundaryUnitNormal_pushforward (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : BoundaryPoint (Retained function)),
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point.val
      ((restrictedData function hsmooth hinterior hregular data hcompact).boundaryUnitNormal.value point) =
      data.unitGradient function point.val.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  rw [boundaryUnitNormal_eq_unitGradient function hsmooth hinterior hregular data hcompact point]
  exact unitGradient_pushforward function hsmooth hinterior hregular data hcompact function hsmooth point.val

end

end JSPPenrose.WallExterior
