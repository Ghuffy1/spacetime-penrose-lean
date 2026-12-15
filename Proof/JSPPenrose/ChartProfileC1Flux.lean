module

public import JSPPenrose.C1ProfileJointFlux
public import JSPPenrose.ProfileC1ChartCoefficients

/-! C1 chart fields determine the upper profile flux of the retained extension. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open NeumannReflection CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem profile_upper_flux_extension_C1
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (radius : ℝ) (htarget : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (matrix : TensorField) (density prescribedExtension : SpatialPoint → ℝ)
    (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (hagree : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
      density point = chart.volumeDensity data point ∧
      prescribedExtension point = prescribed (chart.chart.symm point))
    (scale : ℝ) (hscale : 0 < scale) :
    ContDiffOn ℝ 1
      (fun pair : SpatialPoint × SpatialPoint => metricViscousProfileFlux scale hscale
        (fun point => positiveMatrixFrame (matrix point)) density prescribedExtension 0 pair.1 pair.2)
      (openUpperHalfBall (0 : SpatialIndex) 0 radius ×ˢ (univ : Set SpatialPoint)) := by
  let region := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  have htargetRegion (point : SpatialPoint) (hp : point ∈ region) : point ∈ chart.chart.target :=
    htarget (ball_subset_closedBall hp.1)
  have hinverse : ContDiffOn ℝ ∞ (fun point => (chart.metricInCoordinates data point)⁻¹) region := by
    intro point hp
    exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htargetRegion point hp))
      (chart.metricInCoordinates_posDef data (htargetRegion point hp)).det_pos.ne').contDiffWithinAt
  have hdensity : ContDiffOn ℝ ∞ (chart.volumeDensity data) region :=
    fun point hp => (chart.volumeDensity_contDiffAt data (htargetRegion point hp)).contDiffWithinAt
  have hvalue : ContDiffOn ℝ 1 (prescribed ∘ chart.chart.symm) region :=
    fun point hp => (chart.scalar_contDiffAt_of_contMDiffAt_one prescribed
      (htargetRegion point hp) hprescribed.contMDiffAt).contDiffWithinAt
  have hactual := metricProfileFlux_contDiffOn_one scale hscale
    (fun point => (chart.metricInCoordinates data point)⁻¹) (chart.volumeDensity data)
    (prescribed ∘ chart.chart.symm) region (isOpen_openUpperHalfBall 0 0 radius)
    hinverse hdensity hvalue
    (fun point hp => (chart.metricInCoordinates_posDef data (htargetRegion point hp)).inv)
  apply hactual.congr
  intro pair hp
  obtain ⟨hmat, hden, hpre⟩ := hagree pair.1 ⟨ball_subset_closedBall hp.1.1, (show 0 < pair.1 (0 : SpatialIndex) from hp.1.2).le⟩
  simp only [metricViscousProfileFlux_eq, metricProfileFlux, profileSpatialFlux, hmat, hden, hpre, Function.comp_apply, zero_smul, add_zero]

end

end JSPPenrose.SmoothCoordinateChart
