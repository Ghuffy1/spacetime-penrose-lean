module

public import JSPPenrose.SmoothInitialDataPullback
public import JSPPenrose.CoordinateContractions
public import JSPPenrose.MomentumTraceReversal

/-!
Coordinate metric and tensor fields commute with an actual smooth pullback
when the source and target coordinate inverses agree through the map.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

theorem pullback_inverseDifferential (source : SmoothCoordinateChart N)
    (target : SmoothCoordinateChart M) (map : N → M)
    (hmap : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map)
    (point : SpatialPoint) (hsource : point ∈ source.chart.target)
    (hagreement : (map ∘ source.chart.symm) =ᶠ[𝓝 point] target.chart.symm) :
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (source.chart.symm point)).comp
        (source.inverseDifferential point) = target.inverseDifferential point := by
  have hchain := mfderiv_comp point (hmap.contMDiffAt.mdifferentiableAt (by simp))
    (source.chart_differentiable.mdifferentiableAt_symm hsource)
  have hagreeDerivative := hagreement.mfderiv_eq (I := 𝓘(ℝ, SpatialPoint)) (I' := 𝓡∂ 3)
  change mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) (map ∘ source.chart.symm) point =
    mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) target.chart.symm point at hagreeDerivative
  rw [hchain] at hagreeDerivative
  exact hagreeDerivative

theorem pullback_coordinate_fields (source : SmoothCoordinateChart N)
    (target : SmoothCoordinateChart M) (data : SmoothInitialData M) (map : N → M)
    (hmap : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (hboundary : IsCompact ((𝓡∂ 3).boundary N))
    (point : SpatialPoint) (hsource : point ∈ source.chart.target)
    (hagreement : (map ∘ source.chart.symm) =ᶠ[𝓝 point] target.chart.symm) :
    source.metricInCoordinates (data.pullback map hmap hinjective hboundary) point =
        target.metricInCoordinates data point ∧
      source.tensorInCoordinates (data.pullback map hmap hinjective hboundary) point =
        target.tensorInCoordinates data point := by
  have hvalue : map (source.chart.symm point) = target.chart.symm point := hagreement.self_of_nhds
  have hderivative := source.pullback_inverseDifferential target map hmap point hsource hagreement
  have hvector (index : SpatialIndex) :
      mfderiv (𝓡∂ 3) (𝓡∂ 3) map (source.chart.symm point)
        (source.inverseDifferential point (spatialDirection index)) =
          target.inverseDifferential point (spatialDirection index) :=
    congrArg (fun differential => differential (spatialDirection index)) hderivative
  constructor
  · ext row column
    change data.metric.inner (map (source.chart.symm point))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (source.chart.symm point)
        (source.inverseDifferential point (spatialDirection row)))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (source.chart.symm point)
        (source.inverseDifferential point (spatialDirection column))) = _
    rw [hvector row, hvector column]
    change data.metric.inner (map (source.chart.symm point))
      (target.inverseDifferential point (spatialDirection row))
      (target.inverseDifferential point (spatialDirection column)) =
        data.metric.inner (target.chart.symm point)
          (target.inverseDifferential point (spatialDirection row))
          (target.inverseDifferential point (spatialDirection column))
    rw [hvalue]
  · ext row column
    change data.secondFundamentalForm (map (source.chart.symm point))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (source.chart.symm point)
        (source.inverseDifferential point (spatialDirection row)))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (source.chart.symm point)
        (source.inverseDifferential point (spatialDirection column))) = _
    rw [hvector row, hvector column]
    change data.secondFundamentalForm (map (source.chart.symm point))
      (target.inverseDifferential point (spatialDirection row))
      (target.inverseDifferential point (spatialDirection column)) =
        data.secondFundamentalForm (target.chart.symm point)
          (target.inverseDifferential point (spatialDirection row))
          (target.inverseDifferential point (spatialDirection column))
    rw [hvalue]

theorem pullback_coordinate_momentum (source : SmoothCoordinateChart N)
    (target : SmoothCoordinateChart M) (data : SmoothInitialData M) (map : N → M)
    (hmap : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (hboundary : IsCompact ((𝓡∂ 3).boundary N))
    (point : SpatialPoint) (hsource : point ∈ source.chart.target)
    (htarget : point ∈ target.chart.target)
    (hagreement : (map ∘ source.chart.symm) =ᶠ[𝓝 point] target.chart.symm) :
    source.tensorComponents (data.pullback map hmap hinjective hboundary).traceReversedData.secondFundamentalForm point =
      target.tensorComponents data.traceReversedData.secondFundamentalForm point := by
  let pulled := data.pullback map hmap hinjective hboundary
  have hfields := source.pullback_coordinate_fields target data map hmap hinjective hboundary
    point hsource hagreement
  change source.metricInCoordinates pulled point = target.metricInCoordinates data point ∧
    source.tensorInCoordinates pulled point = target.tensorInCoordinates data point at hfields
  have htraceSource := source.intrinsicTrace_eq_coordinates pulled pulled.secondFundamentalForm hsource
  have htraceTarget := target.intrinsicTrace_eq_coordinates data data.secondFundamentalForm htarget
  have htrace : pulled.intrinsicTrace pulled.secondFundamentalForm (source.chart.symm point) =
      data.intrinsicTrace data.secondFundamentalForm (target.chart.symm point) := by
    rw [htraceSource, htraceTarget]
    simp only [tensorTrace, tensorComponents_secondFundamentalForm]
    rw [hfields.1, hfields.2]
  ext row column
  change pulled.secondFundamentalForm (source.chart.symm point)
        (source.inverseDifferential point (spatialDirection row))
        (source.inverseDifferential point (spatialDirection column)) -
      pulled.intrinsicTrace pulled.secondFundamentalForm (source.chart.symm point) *
        pulled.metric.inner (source.chart.symm point)
          (source.inverseDifferential point (spatialDirection row))
          (source.inverseDifferential point (spatialDirection column)) = _
  change source.tensorInCoordinates pulled point row column -
      pulled.intrinsicTrace pulled.secondFundamentalForm (source.chart.symm point) *
        source.metricInCoordinates pulled point row column = _
  rw [hfields.1, hfields.2, htrace]
  rfl

end

end JSPPenrose.SmoothCoordinateChart
