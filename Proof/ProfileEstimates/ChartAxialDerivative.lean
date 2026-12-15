module

public import ProfileEstimates.InteriorTensorError
public import ProfileEstimates.InteriorProfileEquations

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set Matrix SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private def offset (scale t : ℝ) : ℝ :=
  4/((profileSlope scale t+4)*(profileLapse scale t)^2)

private theorem offset_pos (scale : ℝ) (hs : 0 < scale) (t : ℝ) : 0 < offset scale t := by
  have hp := (profileSlope_bounds hs.le t).1
  have hl := profileLapse_pos scale t
  unfold offset
  positivity

private theorem offset_differentiable (scale : ℝ) (hs : 0 < scale) (t : ℝ) :
    DifferentiableAt ℝ (offset scale) t := by
  have hp := (profileSlope_bounds hs.le t).1
  have hl := profileLapse_pos scale t
  exact (differentiableAt_const (4:ℝ)).div
    ((((profileSlope_contDiff scale).differentiable (by simp) t).add_const 4).mul
      (((profileLapse_contDiff scale).differentiable (by simp) t).pow 2)) (by positivity)

private theorem inv_offset_add (scale : ℝ) (hs : 0 < scale) (t q : ℝ) (hq : 0 ≤ q) :
    (profileSlope scale t+4)/normSquareResponse (profileLapse scale) t q *
      ((profileLapse scale t)^2/(1+(profileLapse scale t)^2*q)) = (offset scale t+q)⁻¹ := by
  have hp := (profileSlope_bounds hs.le t).1
  have hl := profileLapse_pos scale t
  have h₁ : 1+(profileLapse scale t)^2*q ≠ 0 := by positivity
  have h₂ : normSquareResponse (profileLapse scale) t q ≠ 0 :=
    (normSquareResponse_pos _ (profileLapse_pos _) (profileLapse_monotone hs.le) _ _ hq).ne'
  have h₃ : offset scale t+q ≠ 0 := (add_pos_of_pos_of_nonneg (offset_pos scale hs t) hq).ne'
  have h₄ : (profileSlope scale t+4)*(profileLapse scale t)^2 ≠ 0 := by positivity
  rw [← one_div (offset scale t+q),eq_div_iff h₃]
  field_simp [h₂,h₁]
  unfold offset normSquareResponse
  rw [logarithmicSlope_profileLapse]
  field_simp [h₁,h₄]
  ring

/-- The actual chart principal and its slope-weighted derivatives at a
critical height in normalized first-order coordinates. The covariant
Hessian determines the full rank-one correction, for arbitrary first slope. -/
theorem chart_height_axial_in_normal_frame (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (haxis : ∀ i ≠ (0 : SpatialIndex), partialDerivative i f x = 0)
    (hcrit : fderiv ℝ (c.profileHeightInChart data scale hs Z f) x = 0) :
    let g := c.metricInCoordinates data
    let j := joinChartJet g f Z x
    let b := fluxWeight 1 scale hs j
    let w := slopeVector 1 scale hs j
    let H := sumTensor 1 0 scale hs j
    let χ := axialWeight (profileSlope scale (height 1 scale hs j)) (denominator 1 scale hs j)⁻¹
    let v := fun y => jetGradient g y (fderiv ℝ f y)
    (∀ k i m, partialDerivative k (fun y => (g y)⁻¹ i m) x = 0) →
    (∀ k i, b * partialDerivative k (fun y => v y i) x = H k i) →
    (∀ i m, chartHeightAxial c data scale hs Z f x i m =
      if i=m then (if i=0 then χ else 1) else 0) ∧
    (∀ k i m, w 0 * partialDerivative k (fun y => chartHeightAxial c data scale hs Z f y i m) x =
      scaledProjectionDerivative χ H k i m) := by
  intro g j b w H χ v hG hV
  let t := c.profileHeightInChart data scale hs Z f
  let q := c.profileSlopeSquareInChart data f
  let S := fun y => offset scale (t y)+q y
  let J := fun y => (S y)⁻¹
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hz hf).contDiffAt (ho.mem_nhds hx)
  have hq := c.profileSlopeSquareInChart_contDiffAt data (hu hx) hfx
  have hoff := (offset_differentiable scale hs (t x)).comp x ht.differentiableAt_one
  have hS : DifferentiableAt ℝ S x := hoff.add hq.differentiableAt_one
  have hSpos (y : SpatialPoint) (hy : y ∈ U) : 0 < S y :=
    add_pos_of_pos_of_nonneg (offset_pos scale hs _) (c.profileSlopeSquareInChart_nonneg data f (hu hy))
  have hJ : DifferentiableAt ℝ J x := hS.inv (hSpos x hx).ne'
  have hinv := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hx))
    (c.metricInCoordinates_posDef data (hu hx)).det_pos.ne').differentiableAt (by simp)
  have hcell (i m : SpatialIndex) : DifferentiableAt ℝ (fun y => (g y)⁻¹ i m) x :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hinv i) m
  have hv (i : SpatialIndex) : DifferentiableAt ℝ (fun y => v y i) x :=
    (chart_raised_gradient_regular c data f x (hu hx) hfx i).differentiableAt_one
  have hSJ : S x * J x = 1 := mul_inv_cancel₀ (hSpos x hx).ne'
  have hpartial (k : SpatialIndex) : partialDerivative k J x = -(J x)^2*partialDerivative k q x := by
    have hS' : partialDerivative k S x = partialDerivative k q x := by
      unfold partialDerivative
      change fderiv ℝ (fun y => (offset scale ∘ t) y + q y) x _ = _
      rw [fderiv_fun_add hoff hq.differentiableAt_one,fderiv_comp x (offset_differentiable scale hs _) ht.differentiableAt_one,hcrit]
      simp [q]
    have he : (fun y => S y*J y) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact mul_inv_cancel₀ (hSpos y hy).ne'
    have hd := partialDerivative_mul hS hJ k
    rw [show partialDerivative k (fun y => S y*J y) x = 0 from
      by rw [partialDerivative,he.fderiv_eq,fderiv_const_apply]; rfl,hS'] at hd
    linear_combination - J x * hd - partialDerivative k J x * (hSJ)
  have hvx (i : SpatialIndex) : v x i = j.2.2.1 i := by
    simp [v,g,hg,jetGradient,Matrix.one_apply,j,joinChartJet,partialDerivative]
  have hvz (i : SpatialIndex) (hi : i≠0) : v x i = 0 := (hvx i).trans (haxis i hi)
  have hb : 0 < b := div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (denominator_pos _ _ _ _))
  have hw : w 0 = b*v x 0 := by simp [w,slopeVector,b,gradient,hvx]
  have hqj := normalized_chart_slope c data f Z x hg
  have htj : t x = height 1 scale hs j := by unfold t profileHeightInChart height; rw [hqj]; rfl
  have hcoll : J x * (v x 0)^2 = 1-χ := by
    have hc := orthonormal_axial_projection scale hs j haxis
    change (profileSlope scale (height 1 scale hs j)+4)/response 1 scale hs j*(w 0)^2 = 1-χ at hc
    rw [hw,mul_pow] at hc
    change (offset scale (t x) + q x)⁻¹ * _ = _
    rw [← inv_offset_add scale hs _ _ (c.profileSlopeSquareInChart_nonneg data f (hu hx)),htj,
      hqj]
    have hb₂ : b^2 = (profileLapse scale (height 1 scale hs j))^2/denominator 1 scale hs j := by
      rw [show b = fluxWeight 1 scale hs j from rfl,fluxWeight,div_pow,Real.sq_sqrt (denominator_pos _ _ _ _).le]
    rw [hb₂] at hc
    exact (mul_assoc _ _ _).trans hc
  have hraw (i m : SpatialIndex) :
      (fun y => chartHeightAxial c data scale hs Z f y i m) =ᶠ[𝓝 x]
        (fun y => (g y)⁻¹ i m-J y*v y i*v y m) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    unfold chartHeightAxial
    dsimp only
    rw [inv_offset_add scale hs _ _ (c.profileSlopeSquareInChart_nonneg data f (hu hy))]
  have hgradq (k : SpatialIndex) :
      partialDerivative k q x = 2*v x 0*partialDerivative k (fun y => v y 0) x := by
    have h := c.partialDerivative_profileSlopeSquareInChart data ho hu hf hx k
    change partialDerivative k q x = 2*∑ m, v x m*j.2.2.2 k m at h
    have hH : j.2.2.2 k 0 = partialDerivative k (fun y => v y 0) x := by
      have hme : H k 0 = b*j.2.2.2 k 0 := by simp [H,sumTensor,b]
      exact (mul_left_cancel₀ hb.ne' ((hV k 0).trans hme)).symm
    rw [h,Fin.sum_univ_three,hvz 1 (by decide),hvz 2 (by decide),hH]
    ring
  have hA (i m : SpatialIndex) := (hraw i m).eq_of_nhds
  have hA' (k i m : SpatialIndex) : partialDerivative k (fun y => chartHeightAxial c data scale hs Z f y i m) x =
      (J x)^2 * (2*v x 0*partialDerivative k (fun y => v y 0) x) * v x i * v x m -
      J x*(partialDerivative k (fun y => v y i) x*v x m + v x i*partialDerivative k (fun y => v y m) x) := by
    have hdiff : DifferentiableAt ℝ (fun y => J y*v y i*v y m) x := (hJ.mul (hv i)).mul (hv m)
    unfold partialDerivative
    rw [(hraw i m).fderiv_eq,fderiv_fun_sub (hcell i m) hdiff]
    change partialDerivative k (fun y => (g y)⁻¹ i m) x -
      partialDerivative k (fun y => J y*v y i*v y m) x = _
    rw [hG,partialDerivative_mul (f := fun y => J y*v y i) (hJ.mul (hv i)) (hv m) k,partialDerivative_mul hJ (hv i) k,hpartial,hgradq]
    unfold partialDerivative
    ring
  constructor
  · intro i m
    rw [hA]
    dsimp only [g]
    rw [hg,inv_one]
    by_cases hi : i=0 <;> by_cases hm : m=0
    · subst i; subst m
      simp
      nlinarith only [hcoll]
    · subst i; simp [Ne.symm hm,hvz _ hm]
    · subst m; simp [hi,hvz _ hi]
    · simp [Matrix.one_apply,hvz _ hi,hvz _ hm,hi]
  · intro k i m
    rw [hA',hw]
    simp only [← hV,scaledProjectionDerivative]
    by_cases hi : i=0 <;> by_cases hm : m=0
    · subst i; subst m
      simp only [ite_true]
      rw [show χ = 1 - J x*(v x 0)^2 by linarith only [hcoll]]
      ring
    · subst i
      simp [hm,hvz _ hm]
      linear_combination -(b * partialDerivative k (fun y => v y m) x)*hcoll
    · subst m
      simp [hi,hvz _ hi]
      linear_combination -(b * partialDerivative k (fun y => v y i) x)*hcoll
    · simp [hi,hm,hvz _ hi,hvz _ hm]

end JSPPenrose.FixedProfileJet
