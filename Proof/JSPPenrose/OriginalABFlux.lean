module

public import JSPPenrose.OriginalABChart

@[expose] public section

noncomputable section

namespace JSPPenrose.SmoothCoordinateChart

open Manifold EllipticPdes.Sobolev FixedProfileJet
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem original_weighted_principal_eq_join_jet (c : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (Z F : M → ℝ) (scale : ℝ) (hs : 0 < scale)
    {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (c.chart.symm x)) (i k : SpatialIndex) :
    let g := c.metricInCoordinates data x
    let G := g⁻¹
    let j := joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x
    c.weightedPrincipal data (IntrinsicFixedProfileSecondMap.principalTensor data Z F scale hs)
      (IntrinsicFixedProfileSecondMap.conformalWeight data Z F scale hs) x i k =
      c.volumeDensity data x * tensorPairing (weightedTensor g G scale hs j)
        (fun r => G r i) (fun r => G r k) := by
  have h := c.densityPrincipal_coordinate_first_jet data Z F scale hs hx hF
  have hf : (fun r => partialDerivative r (F ∘ c.chart.symm) x) =
      WithLp.ofLp (_root_.gradient (F ∘ c.chart.symm) x) :=
    funext fun r => (gradient_coordinate_apply _ _ r).symm
  dsimp only
  rw [← h]
  unfold joinChartJet
  rw [hf]
  rfl

theorem original_weighted_drift_eq_join_jet (c : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (Z F : M → ℝ) (scale s : ℝ) (hs : 0 < scale)
    {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (c.chart.symm x)) (k : SpatialIndex) :
    let G := (c.metricInCoordinates data x)⁻¹
    let j := joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) (Z ∘ c.chart.symm) x
    c.weightedDrift data (IntrinsicFixedProfileSecondMap.vectorLoad data Z F scale hs s) x k =
      c.volumeDensity data x * vectorLoad G (c.tensorInCoordinates data x) scale hs s j k := by
  have h := c.densityDrift_coordinate_first_jet data Z F scale hs s hx hF
  have hf : (fun r => partialDerivative r (F ∘ c.chart.symm) x) =
      WithLp.ofLp (_root_.gradient (F ∘ c.chart.symm) x) :=
    funext fun r => (gradient_coordinate_apply _ _ r).symm
  dsimp only
  rw [← h]
  unfold joinChartJet
  rw [hf]
  rfl

theorem canonical_flux_eq_original_weighted_fields (c : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (Z F : M → ℝ) (scale s : ℝ) (hs : 0 < scale)
    {x : SpatialPoint} (hx : x ∈ c.chart.target)
    (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (c.chart.symm x)) (k : SpatialIndex) :
    canonicalCoordinateFlux c data scale s hs (F ∘ c.chart.symm) (Z ∘ c.chart.symm)
      (c.tensorInCoordinates data) k x =
      (∑ i, c.weightedPrincipal data (IntrinsicFixedProfileSecondMap.principalTensor data Z F scale hs)
        (IntrinsicFixedProfileSecondMap.conformalWeight data Z F scale hs) x i k *
        partialD i (Z ∘ c.chart.symm) x) +
      c.weightedDrift data (IntrinsicFixedProfileSecondMap.vectorLoad data Z F scale hs s) x k := by
  rw [canonical_flux_eq_weighted_components c data _ _ _ _ _ _ x hx k]
  simp_rw [c.original_weighted_principal_eq_join_jet data Z F scale hs hx hF,
    c.original_weighted_drift_eq_join_jet data Z F scale s hs hx hF]

end JSPPenrose.SmoothCoordinateChart
