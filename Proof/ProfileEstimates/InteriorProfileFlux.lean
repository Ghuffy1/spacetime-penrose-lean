module

public import ProfileEstimates.StationarySlopeSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp Matrix Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def chartTraceMultiplier (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  let t := c.profileHeightInChart data scale hs Z f y
  c.volumeDensity data y * Real.exp (2*t) * (profileLapse scale t)^2

def chartTensorTrace (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField) (y : SpatialPoint) : ℝ :=
  ∑ i, ∑ k, chartHeightAxial c data scale hs Z f y i k * K y i k

def chartDriftMatrix (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
    (y : SpatialPoint) (i k : SpatialIndex) : ℝ :=
  chartTraceMultiplier c data scale hs Z f y * max (1-s) 0 *
    ∑ m, chartHeightAxial c data scale hs Z f y m k * K y i m

def chartDriftFlux (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
    (k : SpatialIndex) (y : SpatialPoint) : ℝ :=
  ∑ i, chartDriftMatrix c data scale s hs Z f K y i k *
    jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) i

def chartRegularFlux (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
    (k : SpatialIndex) (y : SpatialPoint) : ℝ :=
  chartTraceMultiplier c data scale hs Z f y * (τ*f y - a*chartTensorTrace c data scale hs Z f K y) *
    jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) k +
    chartDriftFlux c data scale s hs Z f K k y

/-- The weighted projected Hessian is the first field's capillary forcing
minus the projected trace of the prepared tensor. -/
def ChartTraceEquation (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ a : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (K : TensorField) (y : SpatialPoint) : Prop :=
  let t := c.profileHeightInChart data scale hs Z f y
  let l := profileLapse scale t
  l / Real.sqrt (1 + l^2*c.profileSlopeSquareInChart data f y) * chartProjectedTrace c data scale hs Z f y =
    τ*f y - a*chartTensorTrace c data scale hs Z f K y

theorem chart_full_flux_decomposition (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hz : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    {y : SpatialPoint} (hy : y ∈ U) (heq : ChartTraceEquation c data scale τ a hs Z f K y) (k : SpatialIndex) :
    chartScalarFlux c data scale hs Z f k y + chartDriftFlux c data scale s hs Z f K k y =
      (∑ i, chartHeightPrincipal c data scale hs Z f y i k * partialDerivative i
        (c.profileHeightInChart data scale hs Z f) y) +
      (c.profileBochnerWeightInChart data scale hs Z f y * c.bochnerFluxDensity data f k y +
        chartRegularFlux c data scale s τ a hs Z f K k y) := by
  rw [tensor_free_flux_decomposition c data scale hs ho hu f Z hz hf hy k]
  unfold chartRegularFlux chartTraceMultiplier chartTraceFlux profileBochnerWeightInChart
  unfold ChartTraceEquation at heq
  dsimp only at heq ⊢
  linear_combination (c.volumeDensity data y * Real.exp (2*c.profileHeightInChart data scale hs Z f y) *
    (profileLapse scale (c.profileHeightInChart data scale hs Z f y))^2 *
    jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) k) * heq

theorem chart_raised_gradient_regular (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f : SpatialPoint → ℝ) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hf : ContDiffAt ℝ 2 f x) (i : SpatialIndex) :
    ContDiffAt ℝ 1 (fun y => jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) i) x := by
  have hi := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data hx)
    (c.metricInCoordinates_posDef data hx).det_pos.ne').of_le (m := 1) (by simp)
  apply ContDiffAt.sum
  intro k _
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp hi i) k).mul
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)

theorem chart_correction_coefficients_regular (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hz : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (hK : ∀ x ∈ U, ∀ i k, ContDiffAt ℝ 1 (fun y => K y i k) x)
    (x : SpatialPoint) (hx : x ∈ U) :
    ContDiffAt ℝ 1 (fun y => chartTraceMultiplier c data scale hs Z f y *
      (τ*f y - a*chartTensorTrace c data scale hs Z f K y)) x ∧
    ∀ i k, ContDiffAt ℝ 1 (fun y => chartDriftMatrix c data scale s hs Z f K y i k) x := by
  let t := c.profileHeightInChart data scale hs Z f
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hz hf).contDiffAt (ho.mem_nhds hx)
  have hl := ((profileLapse_contDiff scale).contDiffAt.of_le (m := 1) (by simp)).comp x ht
  have hw : ContDiffAt ℝ 1 (chartTraceMultiplier c data scale hs Z f) x :=
    (((c.volumeDensity_contDiffAt data (hu hx)).of_le (m := 1) (by simp)).mul
      (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul ht))).mul (hl.pow 2)
  have hA i k := (chart_height_coefficients_regular c data scale hs ho hu f Z hz hf x hx i k).1
  have hT : ContDiffAt ℝ 1 (chartTensorTrace c data scale hs Z f K) x :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hA i k).mul (hK x hx i k)
  refine ⟨hw.mul ((contDiffAt_const.mul ((hf.contDiffAt (ho.mem_nhds hx)).of_le (by norm_num))).sub
    (contDiffAt_const.mul hT)),?_⟩
  intro i k
  exact (hw.mul contDiffAt_const).mul (ContDiffAt.sum fun m _ => (hA m k).mul (hK x hx i m))

theorem chart_regular_flux_contDiffOn (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hz : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (hK : ∀ x ∈ U, ∀ i k, ContDiffAt ℝ 1 (fun y => K y i k) x) (k : SpatialIndex) :
    ContDiffOn ℝ 1 (chartRegularFlux c data scale s τ a hs Z f K k) U := by
  intro x hx
  obtain ⟨hT,hD⟩ := chart_correction_coefficients_regular c data scale s τ a hs ho hu f Z K hz hf hK x hx
  have hv := chart_raised_gradient_regular c data f x (hu hx) (hf.contDiffAt (ho.mem_nhds hx))
  exact ((hT.mul (hv k)).add (ContDiffAt.sum fun i _ => (hD i k).mul (hv i))).contDiffWithinAt

end JSPPenrose.FixedProfileJet
