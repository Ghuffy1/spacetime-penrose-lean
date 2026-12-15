module

public import ProfileEstimates.InteriorHeightComparison
public import JSPPenrose.LaplacianDivergence

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Filter Set Matrix Manifold
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

/-- The coordinate divergence formula with the two derivatives supplied by
the classical first equation. This is the finite-regularity version of
`JSPPenrose.spatialDivergence_laplacianFlux`. -/
theorem laplacian_flux_divergence_of_two_derivatives {metric : TensorField} {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ 2 function point) (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ x i j, metric x i j = metric x j i) :
    (∑ i, partialDerivative i (fun y => laplacianFluxVector metric function y i) point) =
      Real.sqrt (metric point).det * coordinateLaplacian metric function point := by
  have hweighted := weightedInverseMetric_contDiffAt hmetric hdet
  have hcoefficient (i j : SpatialIndex) :
      DifferentiableAt ℝ (fun x => weightedInverseMetric metric x i j) point :=
    ((tensorEntryMap i j).contDiff.contDiffAt.comp point hweighted).differentiableAt (by simp)
  have hpartial (j : SpatialIndex) : DifferentiableAt ℝ (partialDerivative j function) point :=
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  have hderivative (i : SpatialIndex) :
      partialDerivative i (fun x => laplacianFluxVector metric function x i) point =
        ∑ j, (partialDerivative i (fun x => weightedInverseMetric metric x i j) point *
            partialDerivative j function point +
          weightedInverseMetric metric point i j * partialDerivative i (partialDerivative j function) point) := by
    unfold laplacianFluxVector
    rw [partialDerivative_sum (f := fun j x =>
      weightedInverseMetric metric x i j * partialDerivative j function x) Finset.univ
        (fun j _ => (hcoefficient i j).mul (hpartial j)) i]
    apply Finset.sum_congr rfl
    intro j _
    exact partialDerivative_mul (hcoefficient i j) (hpartial j) i
  have hfirst :
      (∑ i, ∑ j, partialDerivative i (fun x => weightedInverseMetric metric x i j) point *
          partialDerivative j function point) =
        -Real.sqrt (metric point).det *
          (∑ a, ∑ b, (metric point)⁻¹ a b *
            (∑ j, coordinateChristoffel metric point j a b * partialDerivative j function point)) := by
    calc
      _ = ∑ j, (∑ i, partialDerivative i (fun x => weightedInverseMetric metric x i j) point) *
          partialDerivative j function point := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = -Real.sqrt (metric point).det *
          (∑ j, ∑ a, ∑ b, (metric point)⁻¹ a b *
            (coordinateChristoffel metric point j a b * partialDerivative j function point)) := by
        simp_rw [weightedInverseMetric_divergence hmetric hdet hsymmetric]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = _ := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        simp only [Finset.mul_sum]
  have hsecond :
      (∑ i, ∑ j, weightedInverseMetric metric point i j *
          partialDerivative i (partialDerivative j function) point) =
        Real.sqrt (metric point).det *
          (∑ i, ∑ j, (metric point)⁻¹ i j * partialDerivative i (partialDerivative j function) point) := by
    simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp_rw [hderivative]
  simp only [Finset.sum_add_distrib]
  rw [hfirst, hsecond]
  simp only [coordinateLaplacian, JSPPenrose.tensorTrace, coordinateHessian, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- On a tensor-free neighborhood the remaining flux at a critical height
contributes both the positive capillary slope and the capillary trace term.
The ambient curvature is unrestricted. -/
theorem capillary_divergence_at_critical_height (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s τ a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (hcrit : fderiv ℝ (c.profileHeightInChart data scale hs Z f) x = 0) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    let h := sumTensor 1 0 scale hs j
    (∑ i, partialDerivative i (chartRegularFlux c data scale s τ a hs Z f (fun _ => 0) i) x) =
      c.volumeDensity data x * conformalWeight 1 scale hs j *
        (τ*profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j) + τ*f x*tensorTrace 1 h) := by
  intro j h
  let g := c.metricInCoordinates data
  let t := c.profileHeightInChart data scale hs Z f
  let v := fun y => jetGradient g y (fderiv ℝ f y)
  let B := fun y => Real.exp (2*t y) * (profileLapse scale (t y))^2
  let L := laplacianFluxVector g f
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hz hf).contDiffAt (ho.mem_nhds hx)
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have hgeom : DifferentiableAt ℝ (fun u : ℝ => Real.exp (2*u)*(profileLapse scale u)^2) (t x) :=
    (((differentiableAt_id.const_mul 2).exp).mul (((profileLapse_contDiff scale).contDiffAt.differentiableAt (by simp)).pow 2))
  have hB : DifferentiableAt ℝ B x := hgeom.comp x ht.differentiableAt_one
  have hBp (i : SpatialIndex) : partialDerivative i B x = 0 := by
    unfold partialDerivative
    change fderiv ℝ ((fun u : ℝ => Real.exp (2*u)*(profileLapse scale u)^2) ∘ t) x _ = 0
    rw [fderiv_comp x hgeom ht.differentiableAt_one,hcrit]
    simp
  have hL (y : SpatialPoint) (i : SpatialIndex) : L y i = c.volumeDensity data y * v y i := by
    simp only [L,laplacianFluxVector,weightedInverseMetric,Matrix.smul_apply,smul_eq_mul,
      v,jetGradient,partialDerivative,volumeDensity,g,Finset.mul_sum,mul_assoc]
  have hLc (i : SpatialIndex) : DifferentiableAt ℝ (fun y => L y i) x := by
    simp_rw [hL]
    exact ((c.volumeDensity_contDiffAt data (hu hx)).differentiableAt (by simp)).mul
      ((chart_raised_gradient_regular c data f x (hu hx) hfx i).differentiableAt_one)
  have hflux (i : SpatialIndex) : chartRegularFlux c data scale s τ a hs Z f (fun _ => 0) i =
      fun y => B y * (τ*f y) * L y i := by
    funext y
    simp only [chartRegularFlux,chartTensorTrace,chartDriftFlux,chartDriftMatrix,Matrix.zero_apply,mul_zero,
      Finset.sum_const_zero,zero_mul,sub_zero,add_zero,hL,chartTraceMultiplier,B,t,v]
    ring
  have hder (i : SpatialIndex) : partialDerivative i (chartRegularFlux c data scale s τ a hs Z f (fun _ => 0) i) x =
      B x*τ*(partialDerivative i f x*L x i) + B x*(τ*f x)*partialDerivative i (fun y => L y i) x := by
    have hfc : DifferentiableAt ℝ f x := hfx.differentiableAt (by norm_num)
    have hτf : DifferentiableAt ℝ (fun y => τ*f y) x := hfc.const_mul τ
    rw [hflux,partialDerivative_mul (f := fun y => B y*(τ*f y)) (hB.mul hτf) (hLc i) i,
      partialDerivative_mul hB hτf i,hBp,zero_mul,zero_add,partialDerivative_mul (f := fun _ => τ) (differentiableAt_const _) hfc i]
    simp [partialDerivative]
    ring
  have hdiv := laplacian_flux_divergence_of_two_derivatives (c.metricInCoordinates_contDiffAt data (hu hx))
    hfx (c.metricInCoordinates_posDef data (hu hx)).det_pos (c.metricInCoordinates_symmetric data)
  have hH : coordinateHessian g f x = j.2.2.2 := by
    funext i k
    unfold coordinateHessian
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hfx i k]
    rfl
  have hLap : coordinateLaplacian g f x = tensorTrace 1 j.2.2.2 := by
    simp only [coordinateLaplacian,JSPPenrose.tensorTrace,tensorTrace,hH,g,hg,inv_one]
  change (∑ i, partialDerivative i (fun y => L y i) x) = c.volumeDensity data x * coordinateLaplacian g f x at hdiv
  have hv i : v x i = partialDerivative i f x := by simp [v,jetGradient,g,hg,partialDerivative,Matrix.one_apply]
  have hq : (∑ i, partialDerivative i f x * L x i) = c.volumeDensity data x * slopeNormSq 1 j := by
    have hnon : 0 ≤ ∑ i, partialDerivative i f x * partialDerivative i f x := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    simp only [hL,hv,slopeNormSq,Matrix.one_mulVec,dotProduct]
    change _ = c.volumeDensity data x * max 0 (∑ i, partialDerivative i f x * partialDerivative i f x)
    rw [max_eq_right hnon,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have htj : t x = height 1 scale hs j := by
    unfold t profileHeightInChart height; rw [normalized_chart_slope c data f Z x hg]; rfl
  have htrace : tensorTrace 1 h = fluxWeight 1 scale hs j * tensorTrace 1 j.2.2.2 := by
    simp [h,sumTensor,tensorTrace_one,Finset.mul_sum]
  simp_rw [hder]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hq,hdiv,hLap,htrace]
  dsimp only [B]
  rw [htj]
  unfold conformalWeight profileCapillarySlope profileRootDenominator fluxWeight
  change _ = _ * (Real.exp _ * _ * Real.sqrt (denominator 1 scale hs j)) *
    (τ * (_ / Real.sqrt (denominator 1 scale hs j)) + τ*f x*(_ / Real.sqrt (denominator 1 scale hs j) * _))
  field_simp [(Real.sqrt_pos.mpr (denominator_pos 1 scale hs j)).ne']

end JSPPenrose.FixedProfileJet
