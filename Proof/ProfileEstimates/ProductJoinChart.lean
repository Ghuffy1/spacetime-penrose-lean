module

public import ProfileEstimates.ReflectedJoinBochner

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set Matrix SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Manifold
open scoped Topology Manifold RealInnerProductSpace ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem chart_gradient_coordinate (f : SpatialPoint → ℝ) (x : SpatialPoint) (i : SpatialIndex) :
    _root_.gradient f x i = partialDerivative i f x := by
  rw [partialDerivative, ← inner_gradient_left]
  simpa only [EuclideanSpace.basisFun_apply, spatialDirection] using
    (EuclideanSpace.inner_basisFun_real SpatialIndex (_root_.gradient f x) i).symm

theorem normalized_chart_slope (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f Z : SpatialPoint → ℝ) (x : SpatialPoint) (hg : c.metricInCoordinates data x = 1) :
    c.profileSlopeSquareInChart data f x = slopeNormSq 1 (joinChartJet (c.metricInCoordinates data) f Z x) := by
  let v := fun i => partialDerivative i f x
  have hv : WithLp.ofLp (_root_.gradient f x) = v := funext (chart_gradient_coordinate f x)
  have hq : 0 ≤ v ⬝ᵥ v := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  unfold profileSlopeSquareInChart Elliptic.matrixCLM slopeNormSq
  rw [hg, inv_one, Matrix.inner_toEuclideanCLM, Matrix.one_mulVec]
  simp only [hv, Matrix.one_mulVec, joinChartJet, v, max_eq_right hq]

/-- At a critical point of the actual chart height the finite covector used
in the canonical quadratic vanishes, including at zero first slope. -/
theorem normalized_chart_critical_covector (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (hcrit : fderiv ℝ (c.profileHeightInChart data scale hs Z f) x = 0) :
    heightCovector 1 scale hs (joinChartJet (c.metricInCoordinates data) f Z x) = 0 := by
  let j := joinChartJet (c.metricInCoordinates data) f Z x
  have hq := normalized_chart_slope c data f Z x hg
  have ht : c.profileHeightInChart data scale hs Z f x = height 1 scale hs j := by
    unfold profileHeightInChart height
    rw [hq]
    rfl
  have hgrad (i : SpatialIndex) : jetGradient (c.metricInCoordinates data) x (fderiv ℝ f x) i = j.2.2.1 i := by
    simp [jetGradient,hg,Matrix.one_apply,j,joinChartJet,partialDerivative]
  have hsq : (fluxWeight 1 scale hs j)^2 = (profileLapse scale (height 1 scale hs j))^2 / denominator 1 scale hs j := by
    rw [fluxWeight,div_pow,Real.sq_sqrt (denominator_pos _ _ _ _).le]
  ext i
  have h := c.canonical_height_derivative_identity data scale hs ho hu hZ hf hx i
  have hdt : partialDerivative i (c.profileHeightInChart data scale hs Z f) x = 0 := by
    simp [partialDerivative,hcrit]
  dsimp only at h
  simp only [ht,hdt,mul_zero,zero_add,hq,hgrad] at h
  unfold heightCovector
  simp only [gradient,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply]
  change (response 1 scale hs j)⁻¹ * (4 * partialDerivative i Z x -
    (fluxWeight 1 scale hs j)^2 * (j.2.2.2 *ᵥ j.2.2.1) i) = 0
  rw [hsq]
  have heq : 4 * partialDerivative i Z x = (profileLapse scale (height 1 scale hs j))^2 /
      denominator 1 scale hs j * (j.2.2.2 *ᵥ j.2.2.1) i := by
    change 4 * partialDerivative i Z x = _ * ∑ k, j.2.2.2 i k * j.2.2.1 k
    calc
      _ = (profileLapse scale (height 1 scale hs j))^2 / denominator 1 scale hs j *
          ∑ k, j.2.2.1 k * j.2.2.2 i k := h
      _ = _ := congrArg (_ * ·) (Finset.sum_congr rfl (fun k _ => mul_comm _ _))
  rw [heq,sub_self,mul_zero]

/-- Exact Ricci and Hessian contributions to the weak Bochner density at an interior height extremum. -/
theorem bochner_density_at_interior_critical_point (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (htcrit : fderiv ℝ (c.profileHeightInChart data scale hs Z f) x = 0) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    let W := c.profileBochnerWeightInChart data scale hs Z f
    (∀ i k, j.2.2.2 i k = j.2.2.2 k i) →
    W x * c.bochnerDivergenceDensity data f x +
      (∑ i, c.bochnerFluxDensity data f i x * partialDerivative i W x) =
      c.volumeDensity data x * conformalWeight 1 scale hs j *
        (criticalBochnerTensor (sumTensor 1 0 scale hs j) (slopeVector 1 scale hs j) 0 +
          ricciAlong (c.metricInCoordinates data) x (slopeVector 1 scale hs j)) := by
  intro j W hsym
  let g := c.metricInCoordinates data
  let b := fluxWeight 1 scale hs j
  let u := conformalWeight 1 scale hs j
  have hq := normalized_chart_slope c data f Z x hg
  have ht : c.profileHeightInChart data scale hs Z f x = height 1 scale hs j := by
    unfold profileHeightInChart height; rw [hq]; rfl
  have hb : b^2 = (profileLapse scale (height 1 scale hs j))^2 / denominator 1 scale hs j := by
    dsimp only [b,fluxWeight]
    rw [div_pow,Real.sq_sqrt (denominator_pos _ _ _ _).le]
  have hw : W x = u * b^2 := by
    unfold W profileBochnerWeightInChart
    rw [ht,hq,hb]
    change Real.exp _ * _^3 / Real.sqrt (denominator 1 scale hs j) = Real.exp _ * _ * Real.sqrt _ * (_^2 / _)
    have hd := Real.sq_sqrt (denominator_pos 1 scale hs j).le
    have hroot := Real.sqrt_pos.mpr (denominator_pos 1 scale hs j)
    rw [← hd,Real.sqrt_sq hroot.le]
    field_simp [hroot.ne']
  have hgrad : jetGradient g x (fderiv ℝ f x) = gradient 1 j := by
    ext i
    simp [jetGradient,g,hg,gradient,j,joinChartJet,Matrix.one_apply,partialDerivative]
  have H := normalized_interior_bochner_contraction g f x hg (c.volumeDensity data x) u b hsym
  have h := c.canonical_bochner_divergence_at_critical data scale hs ho hu hZ hf hx htcrit
  dsimp only at h
  rw [show W x * _ + _ = _ from h, show c.profileBochnerWeightInChart data scale hs Z f x = _ from hw, ht, hq]
  change (u*b^2) * (c.bochnerDivergenceDensity data f x -
    ((profileLapse scale (height 1 scale hs j))^2 / denominator 1 scale hs j) * _) = _
  rw [← hb]
  unfold sumTensor slopeVector
  rw [zero_add]
  rw [← hgrad]
  exact H

/-- The actual weak Bochner density at a critical point on a product join. -/
theorem bochner_density_at_product_join (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (hp : ProductCollarAt (c.metricInCoordinates data) x)
    (htcrit : fderiv ℝ (c.profileHeightInChart data scale hs Z f) x = 0) :
    let j := joinChartJet (c.metricInCoordinates data) f Z x
    let W := c.profileBochnerWeightInChart data scale hs Z f
    OddJoinJet j → (∀ i k, j.2.2.2 i k = j.2.2.2 k i) →
    W x * c.bochnerDivergenceDensity data f x +
      (∑ i, c.bochnerFluxDensity data f i x * partialDerivative i W x) =
      c.volumeDensity data x * conformalWeight 1 scale hs j *
        criticalBochnerTensor (sumTensor 1 0 scale hs j) (slopeVector 1 scale hs j)
          (traceValue 1 0 scale hs j) := by
  intro j W hodd hsym
  have hw := orthonormal_axial_slopeVector scale hs j (oddJoin_jet_components j hodd).1
  have hr : ricciAlong (c.metricInCoordinates data) x (slopeVector 1 scale hs j) = 0 := by
    unfold ricciAlong
    rw [hw]
    simp [Fin.sum_univ_three,product_ricci_normal _ x hp]
  have h := bochner_density_at_interior_critical_point c data scale hs ho hu f Z hZ hf x hx hg htcrit hsym
  rw [traceValue_zero_at_odd_join scale hs j hodd]
  dsimp only [j] at hr
  simpa only [hr,add_zero] using h

end JSPPenrose.FixedProfileJet
