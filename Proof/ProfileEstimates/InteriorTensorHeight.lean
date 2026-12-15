module

public import ProfileEstimates.NormalFluxProduct
public import ProfileEstimates.ChartAxialDerivative
public import ProfileEstimates.NormalChartProfile
public import ProfileEstimates.TensorFreeInteriorHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Filter Set Matrix Manifold
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The regular flux from the first equation and the Bochner density together
give the full normal-frame expression, including the derivative of K. -/
theorem corrected_divergence_at_normal_contact (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U)
    (hK : ∀ y ∈ U, ∀ i k, ContDiffAt ℝ 1 (fun z => K z i k) y)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (hgn : fderiv ℝ (c.metricInCoordinates data) x = 0)
    (haxis : ∀ i ≠ (0 : SpatialIndex), partialDerivative i f x = 0)
    (hcrit : fderiv ℝ (c.profileHeightInChart data scale hs Z f) x = 0) :
    let g := c.metricInCoordinates data
    let j := joinChartJet g f Z x
    let H := sumTensor 1 0 scale hs j
    let w := slopeVector 1 scale hs j
    let d := (denominator 1 scale hs j)⁻¹
    let χ := axialWeight (profileSlope scale (height 1 scale hs j)) d
    let dK := fun k i m => partialDerivative k (fun y => K y i m) x
    traceValue 1 (a • K x) scale hs j = τ*f x →
    correctedDivergenceDensity c data scale hs Z f (chartRegularFlux c data scale s τ a hs Z f K) x =
      c.volumeDensity data x*conformalWeight 1 scale hs j*
      (criticalBochnerTensor H w (traceValue 1 0 scale hs j) +
        normalTensorError a (max (1-s) 0) (w 0) χ (K x) H dK +
        (1-d)*coordinateRicci g x 0 0 + τ*profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j)) := by
  intro g j H w d χ dK htrace
  let b := fluxWeight 1 scale hs j
  let u := conformalWeight 1 scale hs j
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have hb : 0 < b := div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (denominator_pos _ _ _ _))
  have hv := normalized_weighted_gradient_axis c data scale hs f Z x hg haxis
  have hdv := normal_weighted_raised_gradient_partial c data scale hs f Z x (hu hx) hfx hg hgn
  obtain ⟨hA,hdA⟩ := chart_height_axial_in_normal_frame c data scale hs ho hu f Z hf hz x hx hg haxis hcrit
    (normal_inverse_metric_partial c data x (hu hx) hgn) hdv
  have hR := chart_regular_flux_divergence_normal c data scale s τ a hs ho hu f Z K hf hz hK x hx b (w 0) χ u H hb
    (normalized_trace_multiplier_value c data scale hs f Z x hg)
    (normal_trace_multiplier_partial c data scale hs ho hu f Z hf hz x hx hgn hcrit) hv hdv hA hdA
  have hcap := normalized_capillary_work c data scale hs f Z x hg τ
  dsimp only at hcap hv
  simp_rw [hv] at hcap
  have hp := chart_axial_eq_trace_principal c data scale hs f Z x (hu hx)
  dsimp only at hp
  rw [hg,inv_one] at hp
  have hentry (i k : SpatialIndex) := congrFun (congrFun hp i) k
  have hT : τ*f x-a*chartTensorTrace c data scale hs Z f K x = traceValue 1 0 scale hs j := by
    rw [trace_with_prepared_tensor] at htrace
    unfold chartTensorTrace
    simp_rw [hentry]
    linarith only [htrace]
  have hB := bochner_density_at_interior_critical_point c data scale hs ho hu f Z hz hf x hx hg hcrit
    (chart_jet_hessian_symmetric c data f Z x hfx)
  have hRic : ricciAlong g x w = (1-d)*coordinateRicci g x 0 0 := by
    unfold ricciAlong
    rw [show w = ![w 0,0,0] from orthonormal_axial_slopeVector scale hs j haxis,
      ← show (w 0)^2=1-d from orthonormal_axial_slope_square scale hs j haxis]
    simp [Fin.sum_univ_three,pow_two]
  have hadd : criticalBochnerTensor H w (traceValue 1 0 scale hs j) =
      criticalBochnerTensor H w 0+traceValue 1 0 scale hs j * tensorTrace 1 H := by simp [criticalBochnerTensor]
  unfold correctedDivergenceDensity
  dsimp only at hB hR ⊢
  rw [hB,hR,hT,hadd]
  change c.volumeDensity data x*u*(criticalBochnerTensor H w 0+ricciAlong g x w) +
      c.volumeDensity data x*u*(τ*(∑ k, partialDerivative k f x*axisEntry (w 0) k) + _ + _) = _
  rw [hRic,hcap]
  dsimp only [u,j,H,w,d,χ,dK,g]
  ring

/-- All tensor and curvature terms in the weak equation are retained.
The two explicit penalty margins exclude interior contact on the first
three homotopy intervals in a slope-aligned normal chart. -/
theorem strict_height_in_normal_interior [T2Space M]
    (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (a kScale scale s δ τ ε size N : ℝ) (ha : |a| ≤ 1) (hs : 0 < scale) (hs₀ : 0 ≤ s) (hs₃ : s ≤ 3)
    (hδ : δ ≤ 1/8) (hτ : 0 ≤ τ) (hfirst : SolvesFirstTrace D data F Z (a*kScale) scale τ hs)
    (c : SmoothCoordinateChart M) (hint : ∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (hregion : ∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (hgn : fderiv ℝ (c.metricInCoordinates data) x = 0)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (hρ : ContinuousOn ρ U) (h₀ : ContinuousOn P₀ U)
    (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty) (hp₀ : penalty 0 = 1) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let K := fun y => kScale • c.tensorInCoordinates data y
    let g := c.metricInCoordinates data
    let t := c.profileHeightInChart data scale hs z f
    ContDiffOn ℝ 1 z U → (∀ i ≠ (0 : SpatialIndex), partialDerivative i f x = 0) →
    CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z K ρ P₀ P₁ penalty →
    (∀ y ∈ U, -ε ≤ t y) → (∀ k i m, |partialDerivative k (fun y => K y i m) x| ≤ N) →
    ρ x+(27+2*profileSlope scale (-ε))*tensorNormSq 1 (K x)+6*N < size*P₀ x →
    profileSlope scale (-ε)*(τ*f x)^2/8-coordinateRicci g x 0 0 ≤ size*P₁ x →
    -ε < t x := by
  intro f z K g t hz haxis hweak hfloor hN hcharge hcurv
  have hf : ContDiffOn ℝ 2 f U := fun y hy => (hfirst c y (hu hy) (hregion y hy)).1.contDiffWithinAt
  have hK (y : SpatialPoint) (hy : y ∈ U) (i k : SpatialIndex) :
      ContDiffAt ℝ 1 (fun z => K z i k) y :=
    contDiffAt_const.mul (chart_prepared_tensor_regular c data y (hu hy) i k)
  have hfirst' (y : SpatialPoint) (hy : y ∈ U) : ChartTraceEquation c data scale τ a hs z f K y := by
    have h := chart_trace_equation_of_classical_solution D data F Z (a*kScale) scale τ hs hfirst c y (hu hy) (hregion y hy)
    have hscale : chartTensorTrace c data scale hs z f K y =
        kScale*chartTensorTrace c data scale hs z f (c.tensorInCoordinates data) y := by
      simp only [K,chartTensorTrace,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    unfold ChartTraceEquation at h ⊢
    dsimp only at h ⊢
    rw [hscale,← mul_assoc]
    exact h
  apply interior_height_comparison_of_scalar_equations c data hint scale s δ τ ε size a hs ho hu f z K
    hf hz hK ρ P₀ P₁ penalty hρ h₀ h₁ hp hfirst' hweak x hx hg haxis hfloor
  intro he
  let j := joinChartJet g f z x
  let dK := fun k i m => partialDerivative k (fun y => K y i m) x
  have ht : t x = height 1 scale hs j := by unfold t profileHeightInChart height; rw [normalized_chart_slope c data f z x hg]; rfl
  have hmin : IsLocalMin t x := by filter_upwards [ho.mem_nhds hx] with y hy; exact he.le.trans (hfloor y hy)
  have hcrit := hmin.fderiv_eq_zero
  have hcv := normalized_chart_critical_covector c data scale hs ho hu f z hz hf x hx hg hcrit
  have htrace : traceValue 1 (a • K x) scale hs j = τ*f x := by
    have h := (hfirst c x (hu hx) (hregion x hx)).2
    rw [chart_first_jet_eq_local_jet c data F Z x (hf.contDiffAt (ho.mem_nhds hx)),hg,inv_one] at h
    simpa only [j,g,f,z,K,smul_smul,Function.comp_apply] using h
  have hsign := scalar_load_lt_normal_tensor_expression (K x) dK scale hs j haxis
    (fun i k => congrArg (fun v : ℝ => kScale*v) (data.tensor_symmetric _ _ _)) (chart_jet_hessian_symmetric c data f z x (hf.contDiffAt (ho.mem_nhds hx)))
    hcv a s δ τ ε size (ρ x) (P₀ x) (P₁ x) (coordinateRicci g x 0 0) N (τ*f x)
    ha hs₀ hs₃ hδ hτ penalty hp₀ (ht.symm.trans he) hN htrace hcharge hcurv
  have hd := corrected_divergence_at_normal_contact c data scale s τ a hs ho hu f z K hf hz hK x hx hg hgn haxis hcrit htrace
  dsimp only at hd hsign ⊢
  rw [hd]
  unfold canonicalCoordinateBulk
  rw [hg,inv_one,mul_assoc]
  exact mul_lt_mul_of_pos_left hsign (c.volumeDensity_pos data (hu hx))

end JSPPenrose.FixedProfileJet
