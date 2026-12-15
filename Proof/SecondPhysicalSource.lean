module
public import SecondSourceGrowth
public import JSPPenrose.CoordinateCovariantHessian
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Bundle MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart CompactFlatHessian
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem partials_sup_le_gradient (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    ‖(fun i => partialDerivative i f x : CartesianPoint)‖ ≤ ‖_root_.gradient f x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [←gradient_coordinate_apply]
  exact PiLp.norm_apply_le _ _ 

theorem join_jet_hessian_norm_sq_le (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (F : M → ℝ) (Z : SpatialPoint → ℝ) {x : SpatialPoint} (hx : x∈c.chart.target)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) {G : ℝ} (hG : 0≤G)
    (hdiag : ∀ i, c.metricInCoordinates data x i i≤G) :
    ‖(joinChartJet (c.metricInCoordinates data) (F ∘ c.chart.symm) Z x).2.2.2‖^2 ≤
      G^2*data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm x) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let y := c.chart.symm x
  let v := fun i => c.coordinateVector i y
  let t := data.hessianTensor F y
  let h := data.intrinsicTensorNormSq (data.hessianTensor F) y
  let f := F ∘ c.chart.symm
  let g := c.metricInCoordinates data
  have hnn : 0≤h := data.intrinsicTensorNormSq_nonneg _ _
  have hv (i) : ‖v i‖^2≤G := by
    rw [←data.tangentNorm_eq_bundle_norm,show data.tangentNorm y (v i)^2 = c.metricInCoordinates data x i i from
      c.coordinate_vector_norm_sq_eq_diagonal data hx i]
    exact hdiag i
  have heq (i j : SpatialIndex) :
      (joinChartJet g f Z x).2.2.2 i j=t (v i) (v j) := by
    have hf' := c.scalar_contDiffAt_of_contMDiffAt_two F hx hf
    have ht := c.hessianTensor_eq_coordinates_of_contMDiffAt_two data F i j hx hf
    change _ = (data.hessianTensor F (c.chart.symm x)) (c.coordinateVector i (c.chart.symm x))
      (c.coordinateVector j (c.chart.symm x))
    rw [ht]
    simp only [joinChartJet,jetHessian,coordinateHessian,Elliptic.secondPartial_eq_fderiv_fderiv hf']
    rfl
  have hcell (i j : SpatialIndex) : ((joinChartJet g f Z x).2.2.2 i j)^2≤G^2*h := by
    rw [heq]
    have hh := MetricContraction.apply_sq_le_normSq_mul_norm_sq t (v i) (v j)
    change _ ≤ h*‖v i‖^2*‖v j‖^2 at hh
    apply hh.trans
    calc _ ≤ (h*G)*G := mul_le_mul (mul_le_mul_of_nonneg_left (hv i) hnn) (hv j) (sq_nonneg _) (mul_nonneg hnn hG)
         _ = _ := by ring
  have hh : ‖(joinChartJet g f Z x).2.2.2‖≤Real.sqrt (G^2*h) := by
    apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).2
    intro i j
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    simpa only [sq_abs] using hcell i j
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt (mul_nonneg (sq_nonneg _) hnn))

/-- The original second equation in chart coordinates has the natural-growth
bound with precisely the density-weighted intrinsic Hessian measure of the first equation. -/
theorem uniform_original_coordinate_bulk (scale δ τ ε size B : ℝ) (hs : 0<scale) (hB : 0≤B)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) :
    ∃ C ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (F : M → ℝ) (Z : SpatialPoint → ℝ) (K : TensorField) (s : ℝ) (ρ P₀ P₁ : SpatialPoint → ℝ)
      (x : SpatialPoint), x∈c.chart.target → ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x) →
      let f := F ∘ c.chart.symm
      let g := c.metricInCoordinates data
      ‖(g x)⁻¹‖≤B → (∀ i, g x i i≤B) → c.volumeDensity data x≤B → ‖K x‖≤B →
      |Z x|≤B → ‖_root_.gradient f x‖≤B → |s|≤B → |ρ x|≤B → |P₀ x|≤B → |P₁ x|≤B →
      |canonicalCoordinateBulk c data scale s δ τ ε size hs f Z K ρ P₀ P₁ penalty x| ≤
        C*(1+‖_root_.gradient Z x‖^2)+C*(c.volumeDensity data x*
          data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm x)) := by
  obtain ⟨A,hA,h⟩ := uniform_actual_scalar_growth scale δ τ ε size B hs hB penalty hp
  let C := A*(B+B^2)
  have hC : 0≤C := mul_nonneg hA (by positivity)
  refine ⟨C,hC,?_⟩
  intro c data F Z K s ρ P₀ P₁ x hx hF f g hi hd hv hK hz hf hS hρ h₀ h₁
  let j := joinChartJet g f Z x
  let H := data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm x)
  let v := c.volumeDensity data x
  have hV : 0≤v := (c.volumeDensity_pos data hx).le
  have hH : 0≤H := data.intrinsicTensorNormSq_nonneg _ _
  have hq := h ((g x)⁻¹) (K x) j s (ρ x) (P₀ x) (P₁ x) hi hK hz
    ((partials_sup_le_gradient f x).trans hf) hS hρ h₀ h₁
  have hdZ := pow_le_pow_left₀ (norm_nonneg _) (partials_sup_le_gradient Z x) 2
  have hHj := join_jet_hessian_norm_sq_le c data F Z hx hF hB hd
  change ‖j.2.1‖^2≤‖_root_.gradient Z x‖^2 at hdZ
  change ‖j.2.2.2‖^2≤B^2*H at hHj
  rw [canonicalCoordinateBulk,abs_mul,abs_of_pos (c.volumeDensity_pos data hx)]
  apply (mul_le_mul_of_nonneg_left hq hV).trans
  have hC₁ : v*A≤C := by dsimp [C]; nlinarith only [mul_le_mul_of_nonneg_right hv hA,mul_nonneg hA (sq_nonneg B)]
  have hC₂ : A*B^2≤C := by dsimp [C]; nlinarith only [mul_nonneg hA hB]
  change v*(A*(1+‖j.2.1‖^2+‖j.2.2.2‖^2)) ≤ C*(1+‖_root_.gradient Z x‖^2)+C*(v*H)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hdZ hHj) (mul_nonneg hV hA),
    mul_le_mul_of_nonneg_right hC₁ (show 0≤1+‖_root_.gradient Z x‖^2 by positivity),
    mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hV hH)]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.uniform_original_coordinate_bulk
