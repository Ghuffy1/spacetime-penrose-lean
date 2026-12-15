module

public import WeakPenrose.CanonicalBochnerWeight
public import JSPPenrose.FiniteScalarCalculus

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle CoupledWarp Filter Manifold Set
open scoped BigOperators ContDiff Manifold RealInnerProductSpace Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem profileSlopeSquareInChart_eq_tangentNorm_sq
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hp : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    chart.profileSlopeSquareInChart data (function ∘ chart.chart.symm) point =
      data.tangentNorm (chart.chart.symm point) (data.gradient function (chart.chart.symm point)) ^ 2 := by
  rw [profileSlopeSquareInChart, real_inner_comm]
  exact (chart.gradientNorm_sq_eq_coordinate_inner_at data function hp hfunction).symm

theorem profileHeightInChart_eq_intrinsic_height
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale) (value function : M → ℝ)
    {point : SpatialPoint} (hp : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    chart.profileHeightInChart data scale hscale (value ∘ chart.chart.symm)
      (function ∘ chart.chart.symm) point =
      profileHeight (V := ℝ) scale hscale
        (value (chart.chart.symm point),
          data.tangentNorm (chart.chart.symm point) (data.gradient function (chart.chart.symm point))) := by
  unfold profileHeightInChart
  rw [chart.profileSlopeSquareInChart_eq_tangentNorm_sq data function hp hfunction,
    Real.sqrt_sq (data.tangentNorm_nonneg _ _)]
  rfl

private theorem gradientEnergy_first_derivative
    (data : SmoothInitialData M) (function : M → ℝ) {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (data.gradientEnergy function) point ∧
      ∀ direction : SpatialTangent point,
        mvfderiv (I := 𝓡∂ 3) (data.gradientEnergy function) point direction =
          data.hessianTensor function point direction (data.gradient function point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := (data.gradient_contMDiffAt_one hfunction).mdifferentiableAt (by norm_num)
  have hinner : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other))
      point := hgradient.inner_bundle hgradient
  refine ⟨mdifferentiableAt_const.mul hinner, ?_⟩
  intro direction
  have hmetric := data.connection_metricDerivative_zero direction hgradient hgradient
  unfold SmoothInitialData.tensorDerivativeOnFields at hmetric
  rw [data.metric.symm point (data.gradient function point)
    (data.connection (data.gradient function) point direction)] at hmetric
  unfold SmoothInitialData.gradientEnergy
  rw [mvfderiv_fun_mul mdifferentiableAt_const hinner]
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * _ = data.metric.inner point
    (data.connection (data.gradient function) point direction) (data.gradient function point)
  linarith

/-- The actual metric slope derivative is computed by the covariant Hessian
at order C2. The chart metric variation is included by metric compatibility. -/
theorem partialDerivative_profileSlopeSquareInChart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {function : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 2 function region)
    {point : SpatialPoint} (hp : point ∈ region) (column : SpatialIndex) :
    partialDerivative column (chart.profileSlopeSquareInChart data function) point =
      2 * ∑ i, jetGradient (chart.metricInCoordinates data) point (fderiv ℝ function point) i *
        jetHessian (chart.metricInCoordinates data) point (fderiv ℝ function point)
          (fderiv ℝ (fderiv ℝ function) point) column i := by
  let lift := function ∘ chart.chart
  let energy := fun original => 2 * data.gradientEnergy lift original
  have hlift (q : SpatialPoint) (hq : q ∈ region) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift (chart.chart.symm q) := by
    have htargetQ := htarget hq
    have hchart := ((chart.chart_smooth _ (chart.chart.map_target htargetQ)).contMDiffAt
      (chart.chart.open_source.mem_nhds (chart.chart.map_target htargetQ))).of_le (m := 2) (by simp)
    have hf := hfunction.contDiffAt (hregion.mem_nhds hq)
    have hfAt : ContDiffAt ℝ 2 function (chart.chart (chart.chart.symm q)) := by
      rwa [chart.chart.right_inv htargetQ]
    exact hfAt.comp_contMDiffAt hchart
  have hliftGerm (q : SpatialPoint) (hq : q ∈ chart.chart.target) :
      lift ∘ chart.chart.symm =ᶠ[𝓝 q] function := by
    filter_upwards [chart.chart.open_target.mem_nhds hq] with y hy
    exact congrArg function (chart.chart.right_inv hy)
  have henergyGerm : chart.profileSlopeSquareInChart data function =ᶠ[𝓝 point]
      energy ∘ chart.chart.symm := by
    filter_upwards [hregion.mem_nhds hp] with q hq
    have hnorm := chart.profileSlopeSquareInChart_eq_tangentNorm_sq data lift (htarget hq)
      ((hlift q hq).mdifferentiableAt (by norm_num))
    have hgradient : gradient (lift ∘ chart.chart.symm) q = gradient function q := by
      unfold gradient
      rw [(hliftGerm q (htarget hq)).fderiv_eq]
    unfold profileSlopeSquareInChart at hnorm
    rw [hgradient, data.tangentNorm_sq] at hnorm
    change _ = 2 * data.gradientEnergy lift (chart.chart.symm q)
    unfold profileSlopeSquareInChart SmoothInitialData.gradientEnergy
    rw [← hnorm]
    ring
  have he := gradientEnergy_first_derivative data lift (hlift point hp)
  have heDouble : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) energy (chart.chart.symm point) :=
    mdifferentiableAt_const.mul he.1
  have hpartial : partialDerivative column (chart.profileSlopeSquareInChart data function) point =
      partialDerivative column (energy ∘ chart.chart.symm) point := by
    unfold partialDerivative
    rw [henergyGerm.fderiv_eq]
  rw [hpartial, ← chart.coordinateVector_derivative column (htarget hp) heDouble]
  unfold energy
  rw [mvfderiv_fun_mul mdifferentiableAt_const he.1]
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul, he.2]
  congr 1
  have hliftAt := hlift point hp
  have hlocal := chart.scalar_contDiffAt_of_contMDiffAt_two lift (htarget hp) hliftAt
  have hgerm := hliftGerm point (htarget hp)
  rw [chart.gradient_eq_coordinates_at data lift (htarget hp)
    (hliftAt.mdifferentiableAt (by norm_num))]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [chart.hessianTensor_eq_coordinates_of_contMDiffAt_two data lift column i (htarget hp) hliftAt]
  unfold coordinateHessian jetHessian
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hlocal column i]
  unfold coordinateGradient jetGradient partialDerivative
  simp only [hgerm.fderiv_eq, (hgerm.fderiv (𝕜 := ℝ)).fderiv_eq]

/-- The implicit height derivative in the exact coefficient normalization
used by the second profile equation. -/
theorem canonical_height_derivative_identity
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    {value function : SpatialPoint → ℝ} (hvalue : ContDiffOn ℝ 1 value region)
    (hfunction : ContDiffOn ℝ 2 function region)
    {point : SpatialPoint} (hp : point ∈ region) (column : SpatialIndex) :
    let lapse := profileLapse scale
    let height := chart.profileHeightInChart data scale hscale value function
    let normSq := chart.profileSlopeSquareInChart data function
    let response := normSquareResponse lapse (height point) (normSq point)
    let coefficient := lapse (height point) ^ 2 / (1 + lapse (height point) ^ 2 * normSq point)
    4 * partialDerivative column value point =
      response * partialDerivative column height point +
        coefficient * ∑ i, jetGradient (chart.metricInCoordinates data) point (fderiv ℝ function point) i *
          jetHessian (chart.metricInCoordinates data) point (fderiv ℝ function point)
            (fderiv ℝ (fderiv ℝ function) point) column i := by
  dsimp only
  let height := chart.profileHeightInChart data scale hscale value function
  let normSq := chart.profileSlopeSquareInChart data function
  let lapse := profileLapse scale
  let response := normSquareResponse lapse (height point) (normSq point)
  have hn := chart.profileSlopeSquareInChart_nonneg data function (htarget hp)
  have hresponse : 0 < response := normSquareResponse_pos lapse
    (profileLapse_pos scale) (profileLapse_monotone hscale.le) _ _ hn
  have hdenominator : 0 < 1 + lapse (height point) ^ 2 * normSq point := by positivity
  have hnear : ∀ᶠ q in 𝓝 point, q ∈ region := hregion.mem_nhds hp
  have hderivative := hasFDerivAt_height_of_normSquare_equation lapse (profileLapse_contDiff scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le) height value normSq
    ((hvalue.contDiffAt (hregion.mem_nhds hp)).differentiableAt (by norm_num))
    ((chart.profileSlopeSquareInChart_contDiffAt data (htarget hp)
      (hfunction.contDiffAt (hregion.mem_nhds hp))).differentiableAt (by norm_num))
    (hnear.mono fun _ hq => chart.profileSlopeSquareInChart_nonneg data function (htarget hq))
    (hnear.mono fun _ hq => chart.profileHeightInChart_equation data scale hscale value function (htarget hq))
  have hd := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection column))
    hderivative.fderiv
  have hpartial :
      partialDerivative column height point =
        response⁻¹ * (4 * partialDerivative column value point -
          (lapse (height point) ^ 2 / (2 * (1 + lapse (height point) ^ 2 * normSq point))) *
            partialDerivative column normSq point) := by
    simpa only [partialDerivative, response, smul_apply, sub_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat] using hd
  change _ = response * partialDerivative column height point + _
  rw [hpartial, show partialDerivative column normSq point = _ from
    chart.partialDerivative_profileSlopeSquareInChart data hregion htarget hfunction hp column]
  change _ = _ + (lapse (height point) ^ 2 / (1 + lapse (height point) ^ 2 * normSq point)) * _
  field_simp [hresponse.ne', hdenominator.ne']
  ring

end

end JSPPenrose.SmoothCoordinateChart
