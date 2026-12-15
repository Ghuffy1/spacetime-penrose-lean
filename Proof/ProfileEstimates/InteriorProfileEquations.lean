module

public import ProfileEstimates.InteriorProfileFlux
public import ProfileEstimates.FiniteProfileJetContinuity

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Set Filter Matrix SmoothCoordinateChart CoupledWarp Manifold
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem chart_first_jet_eq_local_jet (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (y : SpatialPoint) (hf : ContDiffAt ℝ 2 (F ∘ c.chart.symm) y) :
    chartFirstJet c data F Z y = joinChartJet (c.metricInCoordinates data)
      (F ∘ c.chart.symm) (Z ∘ c.chart.symm) y := by
  let g := c.metricInCoordinates data
  let f := F ∘ c.chart.symm
  have hH : coordinateHessian g f y = jetHessian g y (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y) := by
    funext i k
    unfold coordinateHessian jetHessian
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hf i k]
    rfl
  unfold chartFirstJet joinChartJet
  dsimp only
  rw [show coordinateHessian (c.metricInCoordinates data) (F ∘ c.chart.symm) y = _ from hH]
  rfl

theorem chart_axial_eq_trace_principal (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (y : SpatialPoint) (hy : y ∈ c.chart.target) :
    let G := (c.metricInCoordinates data y)⁻¹
    let j := joinChartJet (c.metricInCoordinates data) f Z y
    (fun i k => chartHeightAxial c data scale hs Z f y i k) = tracePrincipal G scale hs j := by
  intro G j
  let t := c.profileHeightInChart data scale hs Z f y
  have hq := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : t = height G scale hs j := by unfold t profileHeightInChart height; rw [hq]; rfl
  have hb : fluxWeight G scale hs j ^ 2 = (profileLapse scale (height G scale hs j))^2 / denominator G scale hs j := by
    rw [fluxWeight,div_pow,Real.sq_sqrt (denominator_pos _ _ _ _).le]
  funext i k
  unfold chartHeightAxial tracePrincipal correction
  dsimp only
  dsimp only [t] at ht
  rw [ht,hq,hb]
  let p := (profileSlope scale (height G scale hs j)+4)/response G scale hs j *
    ((profileLapse scale (height G scale hs j))^2 / denominator G scale hs j)
  change G i k - p * gradient G j i * gradient G j k = G i k - p * (gradient G j i * gradient G j k)
  rw [mul_assoc]

theorem trace_with_prepared_tensor (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale) (j : Input) (a : ℝ) :
    traceValue G (a • K) scale hs j = traceValue G 0 scale hs j +
      a * ∑ i, ∑ k, tracePrincipal G scale hs j i k * K i k := by
  unfold traceValue sumTensor tensorTrace tensorPairing tracePrincipal
  simp only [Matrix.zero_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem chart_trace_equation_of_classical_solution (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (a scale τ : ℝ) (hs : 0 < scale) (hfirst : SolvesFirstTrace D data F Z a scale τ hs)
    (c : SmoothCoordinateChart M) (y : SpatialPoint) (hy : y ∈ c.chart.target)
    (hyD : c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) :
    ChartTraceEquation c data scale τ a hs (Z ∘ c.chart.symm) (F ∘ c.chart.symm) (c.tensorInCoordinates data) y := by
  obtain ⟨hf,heq⟩ := hfirst c y hy hyD
  unfold ChartTraceEquation chartTensorTrace
  dsimp only
  rw [chart_projected_trace_eq_first_trace c data scale hs F Z y hy hf]
  rw [trace_with_prepared_tensor] at heq
  rw [chart_first_jet_eq_local_jet c data F Z y hf] at heq ⊢
  have hax := chart_axial_eq_trace_principal c data scale hs (F ∘ c.chart.symm) (Z ∘ c.chart.symm) y hy
  have hcell (i k : SpatialIndex) := congrFun (congrFun hax i) k
  simp only [hcell,Function.comp_apply] at *
  linarith only [heq]

private theorem drift_contraction (G K : CovariantTensor) (v : CartesianPoint) (b p : ℝ)
    (hsym : ∀ i k, G i k = G k i) (k : SpatialIndex) :
    (G *ᵥ (K.transpose *ᵥ (b • v))) k - (p * tensorPairing K (b • v) v) * v k =
    b * ∑ i, (∑ m, (G m k - p*v m*v k)*K i m) * v i := by
  unfold tensorPairing
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun m i => G k m * (K i m * (b * v i)))]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro m _
  rw [hsym k m]
  ring

/-- The drift used in the local balance is exactly the coordinate vector
load in the finite-jet second map, with its Riemannian volume density. -/
theorem chart_drift_flux_eq_vector_load (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField)
    (y : SpatialPoint) (hy : y ∈ c.chart.target) (k : SpatialIndex) :
    let G := (c.metricInCoordinates data y)⁻¹
    let j := joinChartJet (c.metricInCoordinates data) f Z y
    chartDriftFlux c data scale s hs Z f K k y = c.volumeDensity data y * vectorLoad G (K y) scale hs s j k := by
  intro G j
  let v := gradient G j
  let b := fluxWeight G scale hs j
  let u := conformalWeight G scale hs j
  let p := correction G scale hs j
  let γ := max (1-s) 0
  have hg := (c.metricInCoordinates_posDef data hy).inv
  have hsym (i m : SpatialIndex) : G i m = G m i := by simpa only [star_trivial] using hg.isHermitian.apply m i
  have hq := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : c.profileHeightInChart data scale hs Z f y = height G scale hs j := by
    unfold profileHeightInChart height; rw [hq]; rfl
  have hw : chartTraceMultiplier c data scale hs Z f y = c.volumeDensity data y * (u*b) := by
    unfold chartTraceMultiplier u b conformalWeight fluxWeight
    rw [ht]
    field_simp [(Real.sqrt_pos.mpr (denominator_pos G scale hs j)).ne']
  have hax := chart_axial_eq_trace_principal c data scale hs f Z y hy
  have hcell (i m : SpatialIndex) : chartHeightAxial c data scale hs Z f y i m = G i m - p*v i*v m := by
    rw [show chartHeightAxial c data scale hs Z f y i m = _ from congrFun (congrFun hax i) m]
    change _ - p * (v i * v m) = _
    ring
  have hdrift := drift_contraction G (K y) v b p hsym k
  unfold chartDriftFlux chartDriftMatrix vectorLoad tensorDrift
  change (∑ i, (chartTraceMultiplier c data scale hs Z f y * γ * (∑ m, _ * K y i m)) * v i) =
    c.volumeDensity data y * ((γ*u) * ((G *ᵥ ((K y).transpose *ᵥ (b • v))) k - (p * tensorPairing (K y) (b • v) v) * v k))
  rw [hdrift,hw]
  simp only [hcell,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

def canonicalCoordinateFlux (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField) (k : SpatialIndex)
    (y : SpatialPoint) : ℝ :=
  let G := (c.metricInCoordinates data y)⁻¹
  let j := joinChartJet (c.metricInCoordinates data) f Z y
  c.volumeDensity data y * (conformalWeight G scale hs j *
    (∑ i, tracePrincipal G scale hs j i k * (4*partialDerivative i Z y)) + vectorLoad G (K y) scale hs s j k)

theorem canonical_coordinate_flux_eq (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField)
    (y : SpatialPoint) (hy : y ∈ c.chart.target) (k : SpatialIndex) :
    canonicalCoordinateFlux c data scale s hs f Z K k y =
      chartScalarFlux c data scale hs Z f k y + chartDriftFlux c data scale s hs Z f K k y := by
  let G := (c.metricInCoordinates data y)⁻¹
  let j := joinChartJet (c.metricInCoordinates data) f Z y
  have hq := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : c.profileHeightInChart data scale hs Z f y = height G scale hs j := by
    unfold profileHeightInChart height; rw [hq]; rfl
  have hw : chartFluxWeight c data scale hs Z f y = c.volumeDensity data y * conformalWeight G scale hs j := by
    unfold chartFluxWeight conformalWeight denominator
    rw [ht,hq]
  have hax := chart_axial_eq_trace_principal c data scale hs f Z y hy
  have hcell (i : SpatialIndex) := congrFun (congrFun hax i) k
  unfold canonicalCoordinateFlux chartScalarFlux
  dsimp only
  rw [chart_drift_flux_eq_vector_load c data scale s hs f Z K y hy k,hw]
  simp only [hcell,mul_add,mul_assoc,G,j]

def canonicalCoordinateBulk (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s δ τ ε size : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (K : TensorField)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (y : SpatialPoint) : ℝ :=
  c.volumeDensity data y * scalarLoad ((c.metricInCoordinates data y)⁻¹) (K y) scale hs s δ τ ε size
    (ρ y) (P₀ y) (P₁ y) penalty (joinChartJet (c.metricInCoordinates data) f Z y)

theorem chart_jet_continuousOn (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U) :
    ContinuousOn (joinChartJet (c.metricInCoordinates data) f Z) U := by
  intro x hx
  have hF := hf.contDiffAt (ho.mem_nhds hx)
  have hZ := hz.contDiffAt (ho.mem_nhds hx)
  have hdf := hF.fderiv_right (m := 1) (by norm_num)
  have hddf := (hdf.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hdz := (hZ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hH (i k : SpatialIndex) : ContinuousAt (fun y => jetHessian (c.metricInCoordinates data) y
      (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y) i k) x := by
    refine ((hddf.clm_apply continuousAt_const).clm_apply continuousAt_const).sub (tendsto_finsetSum Finset.univ ?_)
    intro m _
    exact (contDiffAt_coordinateChristoffel (c.metricInCoordinates_contDiffAt data (hu hx))
      (c.metricInCoordinates_posDef data (hu hx)).det_pos.ne' m i k).continuousAt.mul
      (hdf.continuousAt.clm_apply continuousAt_const)
  exact (hZ.continuousAt.prodMk ((continuousAt_pi.mpr fun _ => hdz.clm_apply continuousAt_const).prodMk
    ((continuousAt_pi.mpr fun _ => hdf.continuousAt.clm_apply continuousAt_const).prodMk
      (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => hH i k)))).continuousWithinAt

theorem canonical_coordinate_bulk_continuousOn (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s δ τ ε size : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U)
    (hK : ContinuousOn K U) (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ)
    (hρ : ContinuousOn ρ U) (h₀ : ContinuousOn P₀ U) (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty) :
    ContinuousOn (canonicalCoordinateBulk c data scale s δ τ ε size hs f Z K ρ P₀ P₁ penalty) U := by
  have hG : ContinuousOn (fun y => (c.metricInCoordinates data y)⁻¹) U := fun y hy =>
    (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hy))
      (c.metricInCoordinates_posDef data (hu hy)).det_pos.ne').continuousAt.continuousWithinAt
  have hj := chart_jet_continuousOn c data ho hu f Z hf hz
  have h := (continuous_loads (fun y : U => (c.metricInCoordinates data y)⁻¹) (fun y => K y)
    (fun y => joinChartJet (c.metricInCoordinates data) f Z y) scale hs (fun _ => s) δ τ ε size
    (fun y => ρ y) (fun y => P₀ y) (fun y => P₁ y) penalty (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (continuousOn_iff_continuous_domRestrict.mp hG)
    (continuousOn_iff_continuous_domRestrict.mp hK) (continuousOn_iff_continuous_domRestrict.mp hj) continuous_const
    (continuousOn_iff_continuous_domRestrict.mp hρ) (continuousOn_iff_continuous_domRestrict.mp h₀)
    (continuousOn_iff_continuous_domRestrict.mp h₁) hp continuous_const continuous_const continuous_const
    continuous_const continuous_const).1
  exact (show ContinuousOn (c.volumeDensity data) U from fun y hy =>
    (c.volumeDensity_contDiffAt data (hu hy)).continuousAt.continuousWithinAt).mul
    (continuousOn_iff_continuous_domRestrict.mpr h)

theorem chart_prepared_tensor_regular (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (y : SpatialPoint) (hy : y ∈ c.chart.target) (i k : SpatialIndex) :
    ContDiffAt ℝ 1 (fun z => c.tensorInCoordinates data z i k) y := by
  have hpoint := c.chart.map_target hy
  have hentry := SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
    (c.coordinateVector_smoothAt i hpoint) (c.coordinateVector_smoothAt k hpoint)
  have hinv := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)
  apply ContDiffAt.of_le (n := ∞) _ (by simp)
  apply ContMDiffAt.contDiffAt
  apply (hentry.comp y hinv).congr_of_eventuallyEq
  filter_upwards [c.chart.open_target.mem_nhds hy] with z hz'
  change c.tensorInCoordinates data z i k = data.secondFundamentalForm (c.chart.symm z)
    (c.coordinateVector i (c.chart.symm z)) (c.coordinateVector k (c.chart.symm z))
  rw [c.coordinateVector_in_chart i hz',c.coordinateVector_in_chart k hz']
  rfl

theorem chart_jet_hessian_symmetric (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f Z : SpatialPoint → ℝ) (x : SpatialPoint) (hf : ContDiffAt ℝ 2 f x) (i k : SpatialIndex) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    j.2.2.2 i k = j.2.2.2 k i := by
  change jetHessian (c.metricInCoordinates data) x _ _ i k = jetHessian (c.metricInCoordinates data) x _ _ k i
  unfold jetHessian
  rw [(hf.isSymmSndFDerivAt (by norm_num) :
    IsSymmSndFDerivAt ℝ f x).eq (spatialDirection i) (spatialDirection k)]
  simp_rw [c.coordinateChristoffel_symmetric data x _ i k]

end JSPPenrose.FixedProfileJet
