import GeneralLoadFields
import CanonicalScalarFields
import ProfileEstimates.FixedPointFieldEquation

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FixedProfileJet
open Bundle FiberBundle Set Filter Matrix Manifold SmoothCoordinateChart CoupledWarp ClosedFloorEstimates
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

local notation "IH" => IntrinsicFixedProfileSecondMap.height
local notation "IQ" => IntrinsicFixedProfileSecondMap.slopeNormSq
local notation "IB" => IntrinsicFixedProfileSecondMap.fluxWeight
local notation "ISlope" => IntrinsicFixedProfileSecondMap.slopeVector
local notation "ISum" => IntrinsicFixedProfileSecondMap.sumTensor
local notation "IDiff" => IntrinsicFixedProfileSecondMap.differenceTensor

private def chartVector (c : SmoothCoordinateChart M) (x : SpatialPoint) (v : CartesianPoint) : SpatialTangent (c.chart.symm x) :=
  ∑ i, v i • c.coordinateVector i (c.chart.symm x)

private theorem chartVector_smul (c : SmoothCoordinateChart M) (x : SpatialPoint) (b : ℝ) (v : CartesianPoint) :
    chartVector c x (b • v) = b • chartVector c x v := by
  simp [chartVector,Finset.smul_sum,smul_smul]

private theorem chart_pairing (c : SmoothCoordinateChart M) (T : IntrinsicTensorField M)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (u v : CartesianPoint) :
    tensorPairing (c.tensorComponents T x) u v = T (c.chart.symm x) (chartVector c x u) (chartVector c x v) := by
  simp only [chartVector,map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,
    tensorPairing,tensorComponents,c.coordinateVector_in_chart _ hx]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem chart_derivative_vector (c : SmoothCoordinateChart M) (W : M → ℝ)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (hW : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) W (c.chart.symm x))
    (v : CartesianPoint) :
    mvfderiv (I := 𝓡∂ 3) W (c.chart.symm x) (chartVector c x v) =
      (fun i => partialDerivative i (W ∘ c.chart.symm) x) ⬝ᵥ v := by
  simp only [chartVector,map_sum,map_smul,smul_eq_mul,c.coordinateVector_derivative _ hx hW,dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem chart_slope_sq (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) :
    slopeNormSq (c.metricInCoordinates data x)⁻¹ (chartFirstJet c data F Z x) = IQ data F (c.chart.symm x) := by
  have hfi := (hF.comp x ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)).of_le (by norm_num))).contDiffAt
  rw [chart_first_jet_eq_local_jet c data F Z x hfi,←chart_slope_eq_coordinate_jet c data _ _ x hx,
    c.profileSlopeSquareInChart_eq_tangentNorm_sq data F hx (hF.mdifferentiableAt (by norm_num))]
  exact data.tangentNorm_sq _ _

private theorem chart_field_values (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) :
    let y := c.chart.symm x
    let G := (c.metricInCoordinates data x)⁻¹
    let j := chartFirstJet c data F Z x
    height G scale hs j = IH data Z F scale hs y ∧
    fluxWeight G scale hs j = IB data Z F scale hs y ∧
    response G scale hs j = normSquareResponse (profileLapse scale) (IH data Z F scale hs y) (IQ data F y) ∧
    denominator G scale hs j = IntrinsicFixedProfileSecondMap.denominator data Z F scale hs y ∧
    conformalWeight G scale hs j = IntrinsicFixedProfileSecondMap.conformalWeight data Z F scale hs y := by
  intro y G j
  have hq : slopeNormSq G j = IQ data F y := chart_slope_sq c data F Z x hx hF
  have ht : height G scale hs j = IH data Z F scale hs y := by unfold height; rw [hq]; rfl
  refine ⟨ht,?_,?_,?_,?_⟩
  · unfold fluxWeight denominator
    rw [ht,hq]; rfl
  · unfold response
    rw [ht,hq]
  · unfold denominator
    rw [ht,hq]; rfl
  · unfold conformalWeight denominator
    rw [ht,hq]; rfl

private theorem chart_hessian (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) :
    c.tensorComponents (data.hessianTensor F) x = (chartFirstJet c data F Z x).2.2.2 := by
  ext i k
  change data.hessianTensor F (c.chart.symm x) _ _ = coordinateHessian _ _ x i k
  rw [← c.coordinateVector_in_chart i hx,← c.coordinateVector_in_chart k hx]
  exact c.hessianTensor_eq_coordinates_of_contMDiffAt_two data F i k hx hF

/-- Each component of the finite height covector is the genuine differential of the implicit
height in the original coordinate basis, including at vanishing function gradient. -/
theorem original_chart_height_covector (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (scale : ℝ) (hs : 0 < scale) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) (hZ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x)) :
    heightCovector (c.metricInCoordinates data x)⁻¹ scale hs (chartFirstJet c data F Z x) =
      (fun i => partialDerivative i (IH data Z F scale hs ∘ c.chart.symm) x) := by
  let y := c.chart.symm x
  let G := (c.metricInCoordinates data x)⁻¹
  let j := chartFirstJet c data F Z x
  let H := IH data Z F scale hs
  have hH := (IntrinsicFixedProfileSecondMap.height_contMDiffAt_one data Z F scale hs hZ hF).mdifferentiableAt (by norm_num)
  obtain ⟨_,hb,hr,_,_⟩ := chart_field_values c data F Z scale hs x hx hF
  have hess := chart_hessian c data F Z x hx hF
  have hv : chartVector c x (gradient G j) = data.gradient F y :=
    (c.gradient_eq_coordinates_at data F hx (hF.mdifferentiableAt (by norm_num))).symm
  funext i
  have hi := IntrinsicFixedProfileSecondMap.height_differential_of_two data Z F scale hs hZ hF (c.coordinateVector i y)
  rw [c.coordinateVector_derivative i hx hH,c.coordinateVector_derivative i hx (hZ.mdifferentiableAt (by norm_num))] at hi
  have hcorner : data.hessianTensor F y (c.coordinateVector i y) (data.gradient F y) = (j.2.2.2 *ᵥ gradient G j) i := by
    rw [←hv]
    change _ = (j.2.2.2 i) ⬝ᵥ _
    rw [←hess]
    simp only [chartVector,map_sum,map_smul,smul_eq_mul,dotProduct,tensorComponents,c.coordinateVector_in_chart _ hx]
    dsimp only [y]
    rw [c.coordinateVector_in_chart i hx]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hcorner] at hi
  change (response G scale hs j)⁻¹ * (4 * j.2.1 i - (fluxWeight G scale hs j)^2 * ((j.2.2.2 *ᵥ gradient G j) i)) = _
  rw [hb,hr]
  exact hi.symm


private theorem chart_sum_components (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale : ℝ) (hs : 0 < scale) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) :
    c.tensorComponents (ISum data Z F scale hs) x =
      sumTensor (c.metricInCoordinates data x)⁻¹ (c.tensorInCoordinates data x) scale hs (chartFirstJet c data F Z x) := by
  obtain ⟨_,hb,_,_,_⟩ := chart_field_values c data F Z scale hs x hx hF
  unfold sumTensor
  rw [←chart_hessian c data F Z x hx hF,hb]
  rfl

private theorem chart_difference_components (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale : ℝ) (hs : 0 < scale) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) (hZ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x)) :
    c.tensorComponents (IDiff data Z F scale hs) x =
      differenceTensor (c.metricInCoordinates data x)⁻¹ (c.tensorInCoordinates data x) scale hs (chartFirstJet c data F Z x) := by
  obtain ⟨ht,hb,_,_,_⟩ := chart_field_values c data F Z scale hs x hx hF
  have hH := (IntrinsicFixedProfileSecondMap.height_contMDiffAt_one data Z F scale hs hZ hF).mdifferentiableAt (by norm_num)
  have hcov := original_chart_height_covector c data F Z scale hs x hx hF hZ
  unfold differenceTensor
  rw [←chart_sum_components c data F Z scale hs x hx hF, ht, hb, hcov]
  ext i k
  simp only [tensorComponents,IntrinsicFixedProfileSecondMap.differenceTensor, _root_.add_apply,
    _root_.smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.flip_apply,
    Matrix.smul_apply,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    ←c.coordinateVector_in_chart i hx,←c.coordinateVector_in_chart k hx,
    IntrinsicFixedProfileSecondMap.slopeVector, map_smul,data.gradient_pairing,
    c.coordinateVector_derivative _ hx hH,c.coordinateVector_derivative _ hx (hF.mdifferentiableAt (by norm_num))]
  have hfjet (n : SpatialIndex) : (chartFirstJet c data F Z x).2.2.1 n = partialDerivative n (F ∘ c.chart.symm) x := rfl
  rw [hfjet i,hfjet k]
  ring

/-- The complete finite second-map quadratic in an arbitrary smooth interior chart is
the original scalar, with the differential of its own implicit height. -/
theorem original_chart_quadratic (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale : ℝ) (hs : 0 < scale) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) (hZ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x)) :
    quadratic (c.metricInCoordinates data x)⁻¹ (c.tensorInCoordinates data x) scale hs (chartFirstJet c data F Z x) =
      IntrinsicFixedProfileSecondMap.quadratic data Z F scale hs (c.chart.symm x) := by
  let y := c.chart.symm x
  let G := (c.metricInCoordinates data x)⁻¹
  let K := c.tensorInCoordinates data x
  let j := chartFirstJet c data F Z x
  let H := IH data Z F scale hs
  let w := slopeVector G scale hs j
  let u := G *ᵥ heightCovector G scale hs j
  have hf := hF.mdifferentiableAt (by norm_num)
  have hh := (IntrinsicFixedProfileSecondMap.height_contMDiffAt_one data Z F scale hs hZ hF).mdifferentiableAt (by norm_num)
  obtain ⟨ht,hb,hr,_,_⟩ := chart_field_values c data F Z scale hs x hx hF
  have hc := original_chart_height_covector c data F Z scale hs x hx hF hZ
  have hw : chartVector c x w = ISlope data Z F scale hs y := by
    unfold w slopeVector
    rw [chartVector_smul,hb]
    exact congrArg (_ • ·) (c.gradient_eq_coordinates_at data F hx hf).symm
  have hu : chartVector c x u = data.gradient H y := by
    unfold u
    rw [hc]
    exact (c.gradient_eq_coordinates_at data H hx hh).symm
  have hp : (fluxWeight G scale hs j • j.2.2.1) ⬝ᵥ u =
      data.metric.inner y (ISlope data Z F scale hs y) (data.gradient H y) := by
    rw [hb,smul_dotProduct,←hu]
    change _ = data.metric.inner y (IB data Z F scale hs y • data.gradient F y) _
    rw [map_smul,_root_.smul_apply, data.gradient_pairing, chart_derivative_vector c F x hx hf]
    rfl
  have hu2 : heightCovector G scale hs j ⬝ᵥ u = data.metric.inner y (data.gradient H y) (data.gradient H y) := by
    rw [data.gradient_pairing,←hu,chart_derivative_vector c H x hx hh,hc]
  have hDiff := chart_difference_components c data F Z scale hs x hx hF hZ
  have hSum := chart_sum_components c data F Z scale hs x hx hF
  have hdtr : tensorTrace G (differenceTensor G K scale hs j) = data.intrinsicTrace (IDiff data Z F scale hs) y := by
    rw [←hDiff]
    exact (c.intrinsicTrace_eq_coordinates data _ hx).symm
  have hdn : tensorNormSq G (differenceTensor G K scale hs j) = data.intrinsicTensorNormSq (IDiff data Z F scale hs) y := by
    rw [←hDiff]
    exact (c.intrinsicTensorNormSq_eq_coordinates data _ hx).symm
  have hdu : tensorPairing (differenceTensor G K scale hs j) w u = IDiff data Z F scale hs y (ISlope data Z F scale hs y) (data.gradient H y) := by
    rw [←hDiff,chart_pairing c _ x hx,hw,hu]
  have hss : tensorPairing (sumTensor G K scale hs j) w w = ISum data Z F scale hs y (ISlope data Z F scale hs y) (ISlope data Z F scale hs y) := by
    rw [←hSum,chart_pairing c _ x hx,hw]
  have htrace : traceValue G K scale hs j = IntrinsicFixedProfileSecondMap.traceValue data Z F scale hs y := by
    have h := finite_trace_eq_intrinsic_first_trace c data F Z 1 scale hs x hx hF
    rw [one_smul] at h
    apply h.trans
    simp only [intrinsicFirstTrace,one_mul]
    rfl
  unfold quadratic IntrinsicFixedProfileSecondMap.quadratic
  dsimp only
  rw [hdn,hdtr,hdu,hss,htrace,hp,hu2,ht,hr]

/-- Every term of the density-weighted scalar source on an arbitrary interior
chart agrees with the scalar load of the original second profile map. -/
theorem original_chart_scalar_bulk (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale s δ τ ε size : ℝ) (hs : 0 < scale) (ρ P₀ P₁ : M → ℝ)
    (penalty : ℝ → ℝ) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) (hZ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x)) :
    canonicalCoordinateBulk c data scale s δ τ ε size hs (F ∘ c.chart.symm) (Z ∘ c.chart.symm)
        (c.tensorInCoordinates data) (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty x =
      c.volumeDensity data x * IntrinsicFixedProfileSecondMap.scalarLoad data Z F scale hs s δ τ ε size ρ P₀ P₁ penalty (c.chart.symm x) := by
  have hfi := (hF.comp x ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hx)).of_le (by norm_num))).contDiffAt
  obtain ⟨ht,_,_,hd,hc⟩ := chart_field_values c data F Z scale hs x hx hF
  unfold canonicalCoordinateBulk
  rw [←chart_first_jet_eq_local_jet c data F Z x hfi]
  unfold scalarLoad IntrinsicFixedProfileSecondMap.scalarLoad
  rw [hc,hd,ht,chart_slope_sq c data F Z x hx hF,original_chart_quadratic c data F Z scale hs x hx hF hZ]
  rfl

end JSPPenrose.FixedProfileJet
