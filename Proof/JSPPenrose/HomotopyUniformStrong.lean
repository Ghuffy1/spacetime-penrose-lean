module
public import UniformStrongSecond
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric Manifold Matrix SmoothCoordinateChart CompactFlatHessian CoupledWarp
open EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private abbrev FluxSpace := CovariantTensor × CartesianPoint
private def factorDrift (b : ℝ) : FluxSpace →L[ℝ] FluxSpace :=
  (ContinuousLinearMap.fst ℝ CovariantTensor CartesianPoint).prod
    (b • ContinuousLinearMap.snd ℝ CovariantTensor CartesianPoint)

private theorem factorDrift_contracts (b : ℝ) (hb : |b|≤1) : ‖factorDrift b‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  rintro ⟨A,v⟩
  change max ‖A‖ ‖b • v‖ ≤ 1*max ‖A‖ ‖v‖
  rw [one_mul,norm_smul,Real.norm_eq_abs]
  exact max_le_max le_rfl ((mul_le_mul_of_nonneg_right hb (norm_nonneg v)).trans_eq (one_mul _))

private theorem tensorSum_smul (A K : CovariantTensor) (v : CartesianPoint) (k:SpatialIndex) (w b:ℝ) :
    (∑ i, (w*(∑ m, A m k*(b*K i m)))*v i)= b*(∑ i, (w*(∑ m, A m k*K i m))*v i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [show ∀ m, A m k*(b*K i m)=b*(A m k*K i m) by intro m;ring,←Finset.mul_sum]
  ring

/-- The homotopy multiplies only the drift coordinates of the smooth flux state map. -/
theorem second_flux_state_dataAt (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0<scale) (u : SecondFluxState) :
    secondFluxStateMaps c (ProfileHomotopy.dataAt data s) scale hs u =
      ((secondFluxStateMaps c data scale hs u).1,ProfileHomotopy.tensorFactor s • (secondFluxStateMaps c data scale hs u).2) := by
  apply Prod.ext
  · rfl
  · ext k
    simp only [secondFluxStateMaps,coordinate_tensor_of_homotopy,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
    exact tensorSum_smul _ _ _ k _ _

/-- The derivative of the full coordinate flux has one budget for every scaled tensor. -/
theorem uniform_dataAt_flux_derivative (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0<scale) (V : Set SpatialPoint) (hV : IsCompact V) (ht : V⊆c.chart.target)
    (B : ℝ) : ∃ L≥(0:ℝ), ∀ s, ∀ (f z : SpatialPoint → ℝ) (y : SpatialPoint), y∈V →
      |z y|≤B → ‖_root_.gradient f y‖≤B → ContDiffAt ℝ 2 f y → DifferentiableAt ℝ z y →
      ‖fderiv ℝ (secondFluxStateMaps c (ProfileHomotopy.dataAt data s) scale hs ∘ fieldFluxState f z) y‖ ≤
        L*(1+‖_root_.gradient z y‖+‖iteratedFDeriv ℝ 2 f y‖) := by
  obtain ⟨L,hL,bound⟩ := uniform_original_flux_derivative c data scale hs V hV ht B
  refine ⟨L,hL,?_⟩
  intro s f z y hy hzB hfB hfy hzy
  let P := secondFluxStateMaps c data scale hs ∘ fieldFluxState f z
  let b := ProfileHomotopy.tensorFactor s
  have hp := (second_flux_state_smooth c data scale hs (fieldFluxState f z y) (ht hy)).differentiableAt one_ne_zero
  have hP : DifferentiableAt ℝ P y := hp.comp y (differentiableAt_id.prodMk (hzy.prodMk
    ((hfy.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)))
  have he : secondFluxStateMaps c (ProfileHomotopy.dataAt data s) scale hs ∘ fieldFluxState f z =
      factorDrift b ∘ P := funext fun x => second_flux_state_dataAt c data scale s hs _
  rw [he,fderiv_comp y (factorDrift b).differentiableAt hP,(factorDrift b).fderiv]
  have hb : |b|≤1 := by rw [abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg s)]; exact ProfileHomotopy.tensorFactor_le_one s
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right
    (factorDrift_contracts b hb) (norm_nonneg _)).trans_eq (one_mul _))).trans (bound f z y hy hzB hfB hfy hzy)

/-- One growth constant controls the genuine strong scalar equation along the entire tensor homotopy. -/
theorem uniform_dataAt_second_trace_growth (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale δ τ ε size floor ν B : ℝ) (hs : 0 < scale) (hν : 0 < ν) (hB : 0 ≤ B)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hc : IsCompact V) (htV : V ⊆ c.chart.target) :
    ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (s : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let data := ProfileHomotopy.dataAt data tensorParameter; let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
      let A : TensorField := fun x i k => chartHeightAxial c data scale hs z f x i k
      c.chart.source ⊆ (𝓡∂ 3).interior M → IsOpen U → U ⊆ c.chart.target →
      (∀ x ∈ U, c.chart.symm x ∈ interior D ∩ (𝓡∂ 3).interior M) →
      (∀ x ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) → ContDiffOn ℝ 2 z U →
      ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U → ContinuousOn (P₁ ∘ c.chart.symm) U →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty → 0 ≤ s → |s| ≤ B →
      ∀ y ∈ U, y ∈ V → let g := c.metricInCoordinates data y
      ‖g⁻¹‖ ≤ B → (∀ i, g i i ≤ B) → ν ≤ c.volumeDensity data y → c.volumeDensity data y ≤ B →
      ‖c.tensorInCoordinates data y‖ ≤ B → floor ≤ c.profileHeightInChart data scale hs z f y →
      |z y| ≤ B → ‖_root_.gradient f y‖ ≤ B → |ρ (c.chart.symm y)| ≤ B →
      |P₀ (c.chart.symm y)| ≤ B → |P₁ (c.chart.symm y)| ≤ B →
      |principalValue A z y| ≤ C*(1+‖_root_.gradient z y‖^2+‖iteratedFDeriv ℝ 2 f y‖^2) := by
  obtain ⟨L,hL,hflux⟩ := uniform_dataAt_flux_derivative c data scale hs V hc htV B
  obtain ⟨I,hI,hintr⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hc htV
  obtain ⟨C,hC,est⟩ := uniform_original_second_trace_growth_of_family_budgets c (ProfileHomotopy.dataAt data)
    scale δ τ ε size floor ν B hs hν hB penalty hp V L I hL hI hflux (fun _ => hintr)
  exact ⟨C,hC,fun tensorParameter D F Z s U ρ P₀ P₁ => est tensorParameter D F Z s U ρ P₀ P₁⟩

/-- A bound on the original tensor supplies the required input on the entire homotopy. -/
theorem norm_coordinate_tensor_dataAt_le (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (s : ℝ) (y:SpatialPoint) :
    ‖c.tensorInCoordinates (ProfileHomotopy.dataAt data s) y‖ ≤ ‖c.tensorInCoordinates data y‖ := by
  rw [coordinate_tensor_of_homotopy,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg s)]
  exact (mul_le_mul_of_nonneg_right (ProfileHomotopy.tensorFactor_le_one s) (norm_nonneg _)).trans_eq (one_mul _)

end JSPPenrose.FixedProfileJet
