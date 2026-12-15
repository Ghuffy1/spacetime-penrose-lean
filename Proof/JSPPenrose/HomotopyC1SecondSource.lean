module
public import JSPPenrose.HomotopyUniformStrong
import all UniformStrongSecond
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric Manifold Matrix SmoothCoordinateChart CompactFlatHessian CoupledWarp
open EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The pre-division source in the weak scalar equation has one quadratic growth
bound along the tensor homotopy. It needs only differentiability of z at the point. -/
theorem uniform_dataAt_second_distributional_source_growth
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale δ τ ε size B : ℝ) (hs : 0<scale) (hB : 0≤B)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint) (hc:IsCompact V) (ht:V⊆c.chart.target) :
    ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (F : M→ℝ) (z : SpatialPoint → ℝ) (s:ℝ)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (y:SpatialPoint),
      let active := ProfileHomotopy.dataAt data tensorParameter
      let f := F ∘ c.chart.symm
      let g := c.metricInCoordinates active y
      let K := c.tensorInCoordinates active
      let P := secondFluxStateMaps c active scale hs ∘ fieldFluxState f z
      let S := canonicalCoordinateBulk c active scale s δ τ ε size hs f z K ρ P₀ P₁ penalty
      y∈V → ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y) → DifferentiableAt ℝ z y →
      ‖g⁻¹‖≤B → (∀ i,g i i≤B) → c.volumeDensity active y≤B → ‖K y‖≤B →
      |z y|≤B → ‖_root_.gradient f y‖≤B → 0≤s → |s|≤B → |ρ y|≤B → |P₀ y|≤B → |P₁ y|≤B →
      |S y - ∑ k, ((∑ i, partialDerivative k (fun x => (P x).1 i k) y*partialDerivative i z y)+
        max (1-s) 0 * partialDerivative k (fun x => (P x).2 k) y)| ≤
        C*(1+‖_root_.gradient z y‖^2+‖iteratedFDeriv ℝ 2 f y‖^2) := by
  obtain ⟨L,hL,hflux⟩ := uniform_dataAt_flux_derivative c data scale hs V hc ht B
  obtain ⟨I,hI,hintr⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hc ht
  obtain ⟨Q,hQ,hbulk⟩ := uniform_original_coordinate_bulk (M:=M) scale δ τ ε size B hs hB penalty hp
  let G := Q+Q*(B*I*(9+B^2))
  have hG : 0≤G := by dsimp [G]; positivity
  refine ⟨G+30*L,by positivity,?_⟩
  intro t F z s ρ P₀ P₁ y active f g K P S hy hF hz hg hdiag hBy hK hzB hfB hs₀ hsb hρ h₀ h₁
  have hfy : ContDiffAt ℝ 2 f y := c.scalar_contDiffAt_of_contMDiffAt_two F (ht hy) hF
  let d := ‖_root_.gradient z y‖
  let h := ‖iteratedFDeriv ℝ 2 f y‖
  let E := 1+d^2+h^2
  have he1 : 1≤E := by dsimp [E]; linarith only [sq_nonneg d,sq_nonneg h]
  have heh : h^2≤E := by dsimp [E]; linarith only [sq_nonneg d]
  have hed : 1+d^2≤E := by dsimp [E]; linarith only [sq_nonneg h]
  have hi : active.intrinsicTensorNormSq (active.hessianTensor F) (c.chart.symm y) ≤ I*((9+B^2)*E) := by
    apply (hintr F y hy hF).trans
    apply mul_le_mul_of_nonneg_left _ hI.le
    have ha := (hessianSquare_le_nine f y hfy).trans (mul_le_mul_of_nonneg_left heh (by norm_num : (0:ℝ)≤9))
    have hb := (pow_le_pow_left₀ (norm_nonneg _) hfB 2).trans ((mul_one (B^2)).symm.le.trans
      (mul_le_mul_of_nonneg_left he1 (sq_nonneg _)))
    exact (add_le_add ha hb).trans_eq (add_mul _ _ _).symm
  have hload : |S y|≤G*E := by
    apply (hbulk c active F z K s ρ P₀ P₁ y (ht hy) hF hg hdiag hBy hK hzB hfB hsb hρ h₀ h₁).trans
    have hw := mul_le_mul hBy hi (active.intrinsicTensorNormSq_nonneg _ _) hB
    exact (add_le_add (mul_le_mul_of_nonneg_left hed hQ) (mul_le_mul_of_nonneg_left hw hQ)).trans_eq (by dsimp [G]; ring)
  have hpu := (second_flux_state_smooth c active scale hs (fieldFluxState f z y) (ht hy)).differentiableAt one_ne_zero
  have hP : DifferentiableAt ℝ P y := hpu.comp y (differentiableAt_id.prodMk (hz.prodMk
    ((hfy.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)))
  have hb : |max (1-s) 0|≤1 := by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) zero_le_one
  have hProd := second_flux_product_growth (P:=P) f z y (max (1-s) 0) L hb hL hP
    (hflux t f z y hy hzB hfB hfy hz)
  exact (abs_sub _ _).trans ((add_le_add hload hProd).trans_eq (add_mul _ _ _).symm)

end JSPPenrose.FixedProfileJet
