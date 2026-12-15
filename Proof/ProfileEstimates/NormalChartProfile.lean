module

public import ProfileEstimates.InteriorCapillaryDivergence
public import ProfileEstimates.InteriorTensorError

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Matrix Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem normal_metric_partial {g : TensorField} {x : SpatialPoint}
    (hg : DifferentiableAt ℝ g x) (hnormal : fderiv ℝ g x = 0) (k i m : SpatialIndex) :
    partialDerivative k (fun y => g y i m) x = 0 := by
  have h : tensorPartialDerivative k g x = 0 := by
    rw [tensorPartialDerivative_eq_fderiv hg,hnormal]; rfl
  exact congrFun (congrFun h i) m

/-- Every first inverse-metric derivative vanishes at a normal-coordinate origin. -/
theorem normal_inverse_metric_partial (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (x : SpatialPoint) (hx : x ∈ c.chart.target) (hnormal : fderiv ℝ (c.metricInCoordinates data) x = 0)
    (k i m : SpatialIndex) :
    partialDerivative k (fun y => (c.metricInCoordinates data y)⁻¹ i m) x = 0 := by
  have hs := c.metricInCoordinates_contDiffAt data hx
  have h := tensorPartialDerivative_inverse hs (c.metricInCoordinates_posDef data hx).det_pos.ne' k
  rw [tensorPartialDerivative_eq_fderiv (hs.differentiableAt (by simp)),hnormal] at h
  simp only [_root_.zero_apply,mul_zero,zero_mul,neg_zero] at h
  exact congrFun (congrFun h i) m

/-- In normal coordinates the full raised-gradient derivative is the covariant
Hessian. The equality holds at every slope. -/
theorem normal_weighted_raised_gradient_partial (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (x : SpatialPoint) (hx : x ∈ c.chart.target)
    (hfx : ContDiffAt ℝ 2 f x) (hg : c.metricInCoordinates data x = 1)
    (hnormal : fderiv ℝ (c.metricInCoordinates data) x = 0) (k i : SpatialIndex) :
    let g := c.metricInCoordinates data
    let j := joinChartJet g f Z x
    fluxWeight 1 scale hs j * partialDerivative k (fun y => jetGradient g y (fderiv ℝ f y) i) x =
      sumTensor 1 0 scale hs j k i := by
  intro g j
  have hmetric := c.metricInCoordinates_contDiffAt data hx
  have hinv := (contDiffAt_tensor_inverse hmetric (c.metricInCoordinates_posDef data hx).det_pos.ne').differentiableAt (by simp)
  have hcell (m : SpatialIndex) : DifferentiableAt ℝ (fun y => (g y)⁻¹ i m) x :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hinv i) m
  have hpart (m : SpatialIndex) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (spatialDirection m)) x :=
    ((hfx.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  have hterm (m : SpatialIndex) := partialDerivative_mul (hcell m) (hpart m) k
  have hChrist (m : SpatialIndex) : coordinateChristoffel g x m k i = 0 := by
    unfold coordinateChristoffel
    simp [normal_metric_partial (hmetric.differentiableAt (by simp)) hnormal,g]
  have hd : partialDerivative k (fun y => jetGradient g y (fderiv ℝ f y) i) x = j.2.2.2 k i := by
    change partialDerivative k (fun y => ∑ m, (g y)⁻¹ i m * fderiv ℝ f y (spatialDirection m)) x = _
    rw [partialDerivative_sum Finset.univ (f := fun m y => (g y)⁻¹ i m * fderiv ℝ f y (spatialDirection m))
      (fun m _ => (hcell m).mul (hpart m)) k]
    simp only [hterm,g,normal_inverse_metric_partial c data x hx hnormal,zero_mul,zero_add,hg,inv_one,
      Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    change partialDerivative k (partialDerivative i f) x = jetHessian g x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) k i
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hfx k i]
    simp only [jetHessian,hChrist,zero_mul,Finset.sum_const_zero,sub_zero]
  rw [hd]
  simp [sumTensor]

/-- At a critical height in normal coordinates the volume and height weights
both have vanishing first derivative. -/
theorem normal_trace_multiplier_partial (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U)
    (x : SpatialPoint) (hx : x ∈ U) (hnormal : fderiv ℝ (c.metricInCoordinates data) x = 0)
    (hcrit : fderiv ℝ (c.profileHeightInChart data scale hs Z f) x = 0) (k : SpatialIndex) :
    partialDerivative k (chartTraceMultiplier c data scale hs Z f) x = 0 := by
  let t := c.profileHeightInChart data scale hs Z f
  let B := fun r : ℝ => Real.exp (2*r)*(profileLapse scale r)^2
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hz hf).contDiffAt (ho.mem_nhds hx)
  have hB : DifferentiableAt ℝ B (t x) :=
    (((differentiableAt_id.const_mul 2).exp).mul (((profileLapse_contDiff scale).contDiffAt.differentiableAt (by simp)).pow 2))
  have hB₀ : partialDerivative k (B ∘ t) x = 0 := by
    unfold partialDerivative
    rw [fderiv_comp x hB ht.differentiableAt_one,hcrit]
    simp
  have hmetric := c.metricInCoordinates_contDiffAt data (hu hx)
  have hden : partialDerivative k (c.volumeDensity data) x = 0 := by
    unfold volumeDensity
    rw [partialDerivative_sqrt_metricDet hmetric (c.metricInCoordinates_posDef data (hu hx)).det_pos]
    simp [normal_metric_partial (hmetric.differentiableAt (by simp)) hnormal]
  have he : chartTraceMultiplier c data scale hs Z f = fun y => c.volumeDensity data y * (B ∘ t) y := by
    funext y
    simp only [chartTraceMultiplier,B,t,Function.comp_apply,mul_assoc]
  rw [he,partialDerivative_mul ((c.volumeDensity_contDiffAt data (hu hx)).differentiableAt (by simp))
    (hB.comp x ht.differentiableAt_one) k,hden,hB₀]
  ring

theorem normalized_weighted_gradient_axis (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (x : SpatialPoint)
    (hg : c.metricInCoordinates data x = 1) (haxis : ∀ i ≠ (0 : SpatialIndex), partialDerivative i f x = 0)
    (i : SpatialIndex) :
    let g := c.metricInCoordinates data
    let j := joinChartJet g f Z x
    fluxWeight 1 scale hs j * jetGradient g x (fderiv ℝ f x) i = axisEntry (slopeVector 1 scale hs j 0) i := by
  intro g j
  have hv (m : SpatialIndex) : jetGradient g x (fderiv ℝ f x) m = partialDerivative m f x := by
    simp [jetGradient,g,hg,partialDerivative,Matrix.one_apply]
  by_cases hi : i = 0
  · subst i
    simp [axisEntry,hv,slopeVector,gradient,j,joinChartJet]
  · simp only [axisEntry,ite_eq_right hi,hv,haxis i hi,mul_zero]

theorem normalized_trace_multiplier_value (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (x : SpatialPoint)
    (hg : c.metricInCoordinates data x = 1) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    chartTraceMultiplier c data scale hs Z f x =
      c.volumeDensity data x * conformalWeight 1 scale hs j * fluxWeight 1 scale hs j := by
  intro j
  have ht : c.profileHeightInChart data scale hs Z f x = height 1 scale hs j := by
    unfold profileHeightInChart height
    rw [normalized_chart_slope c data f Z x hg]
    rfl
  unfold chartTraceMultiplier conformalWeight fluxWeight
  dsimp only
  rw [ht]
  field_simp [(Real.sqrt_pos.mpr (denominator_pos 1 scale hs j)).ne']

theorem normalized_capillary_work (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (f Z : SpatialPoint → ℝ) (x : SpatialPoint) (hg : c.metricInCoordinates data x = 1)
    (τ : ℝ) :
    let g := c.metricInCoordinates data
    let j := joinChartJet g f Z x
    τ*(∑ i, partialDerivative i f x*(fluxWeight 1 scale hs j * jetGradient g x (fderiv ℝ f x) i)) =
      τ*profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j) := by
  intro g j
  have hv (i : SpatialIndex) : jetGradient g x (fderiv ℝ f x) i = partialDerivative i f x := by
    simp [jetGradient,g,hg,partialDerivative,Matrix.one_apply]
  have hq : slopeNormSq 1 j = ∑ i, partialDerivative i f x*partialDerivative i f x := by
    have hnon := Finset.sum_nonneg (s := Finset.univ) (fun (i : SpatialIndex) _ => mul_self_nonneg (partialDerivative i f x))
    simp only [slopeNormSq,Matrix.one_mulVec,j,joinChartJet,dotProduct,max_eq_right hnon]
  rw [show (∑ i, partialDerivative i f x*(fluxWeight 1 scale hs j * jetGradient g x (fderiv ℝ f x) i)) =
    fluxWeight 1 scale hs j * slopeNormSq 1 j by
      rw [hq,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hv]; ring]
  unfold profileCapillarySlope fluxWeight profileRootDenominator
  unfold denominator
  ring

end JSPPenrose.FixedProfileJet
