module
public import JSPPenrose.HomotopyUniformStrong
public import TensorPathTrace
public import PhysicalSecondGradientInputs
import all UniformStrongSecond
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric Manifold Matrix SmoothCoordinateChart CompactFlatHessian CoupledWarp
open EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
private theorem local_tensor_path_second_trace_growth (c : SmoothCoordinateChart M) (baseData : SmoothInitialData M)
    (scale δ τ ε size floor ν B : ℝ) (hs : 0 < scale) (hν : 0 < ν) (hB : 0 ≤ B)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hc : IsCompact V) (htV : V ⊆ c.chart.target) :
    ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (s : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let data := ProfileHomotopy.dataAt baseData tensorParameter; let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
      let A : TensorField := fun x i k => chartHeightAxial c data scale hs z f x i k
      IsOpen U → U ⊆ c.chart.target →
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
  obtain ⟨L,hL,hflux⟩ := uniform_dataAt_flux_derivative c baseData scale hs V hc htV B
  obtain ⟨I,hI,hintr⟩ := c.exists_compact_intrinsicHessianNormSq_bound baseData V hc htV
  obtain ⟨Q,hQ,hbulk⟩ := uniform_original_coordinate_bulk (M:=M) scale δ τ ε size B hs hB penalty hp
  let w₀ := 4*(ν*(Real.exp (2*floor)*profileLapse scale floor))
  have hw₀ : 0 < w₀ := by dsimp [w₀]; exact mul_pos (by norm_num) (mul_pos hν (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)))
  let G := Q+Q*(B*I*(9+B^2))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨(30*L+G)/w₀,div_nonneg (by positivity) hw₀.le,?_⟩
  intro tensorParameter D F Z s U ρ P₀ P₁ data f z A ho ht hD hF hz hρ h₀ h₁ hsecond hs₀ hsB y hy hv g hg hdiag hνy hBy hK hfloor hzB hfB hρB h₀B h₁B
  have hf : ContDiffOn ℝ 2 f U := fun x hx => (c.scalar_contDiffAt_of_contMDiffAt_two F (ht hx) (hF x hx)).contDiffWithinAt
  have hfy := hf.contDiffAt (ho.mem_nhds hy)
  have hzy := hz.contDiffAt (ho.mem_nhds hy)
  let P := secondFluxStateMaps c data scale hs ∘ fieldFluxState f z
  let b := max (1-s) 0
  let w := 4*chartFluxWeight c data scale hs z f y
  let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z (c.tensorInCoordinates data)
    (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty y
  let d := ‖_root_.gradient z y‖
  let h := ‖iteratedFDeriv ℝ 2 f y‖
  let E := 1+d^2+h^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hE₁ : 1 ≤ E := by dsimp [E]; linarith only [sq_nonneg d,sq_nonneg h]
  have hE₂ : h^2 ≤ E := by dsimp [E]; linarith only [sq_nonneg d]
  have hEd : 1+d^2 ≤ E := by dsimp [E]; linarith only [sq_nonneg h]
  have hww : w₀ ≤ w := original_flux_weight_lower c data scale ν floor hs z f y (ht hy) hνy hfloor
  let W := (𝓡∂ 3).interior M
  have hW : IsOpen W := (𝓡∂ 3).isOpen_interior (M:=M) (n:=∞) (by simp)
  let c' : SmoothCoordinateChart M := {
    chart := c.chart.restrOpen W hW
    chart_smooth := c.chart_smooth.mono inter_subset_left
    inverse_smooth := c.inverse_smooth.mono inter_subset_left }
  have hint (x : M) (hx : x∈c'.chart.source) : (𝓡∂ 3).IsInteriorPoint x := hx.2
  have ht' : U⊆c'.chart.target := fun y hy => ⟨ht hy,(hD y hy).2⟩
  have hweak := hsecond c' hint U ho ht' hD
  have he := original_classical_second_equation c data scale s δ τ ε size hs ho ht f z hf hz
    (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty hρ h₀ h₁ hp hweak y hy
  have hbn : |b| ≤ 1 := by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) zero_le_one
  have hPu := (second_flux_state_smooth c data scale hs (fieldFluxState f z y) (ht hy)).differentiableAt one_ne_zero
  have hPy : DifferentiableAt ℝ P y := hPu.comp y (differentiableAt_id.prodMk ((hzy.differentiableAt (by norm_num)).prodMk
    ((hfy.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)))
  have hfbound := second_flux_product_growth (P:=P) f z y b L hbn hL hPy
    (hflux tensorParameter f z y hv hzB hfB hfy (hzy.differentiableAt (by norm_num)))
  let H := data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
  have hiH : H ≤ I*((9+B^2)*E) := by
    apply (hintr F y hv (hF y hy)).trans
    apply mul_le_mul_of_nonneg_left _ hI.le
    have hsq := (hessianSquare_le_nine f y hfy).trans (mul_le_mul_of_nonneg_left hE₂ (by norm_num : (0:ℝ)≤9))
    have hfv := (pow_le_pow_left₀ (norm_nonneg _) hfB 2).trans ((mul_one (B^2)).symm.le.trans
      (mul_le_mul_of_nonneg_left hE₁ (sq_nonneg _)))
    exact (add_le_add hsq hfv).trans_eq (add_mul _ _ _).symm
  have hs0 := hbulk c data F z (c.tensorInCoordinates data) s (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm)
    (P₁ ∘ c.chart.symm) y (ht hy) (hF y hy) hg hdiag hBy hK hzB hfB hsB hρB h₀B h₁B
  have hsource : |S| ≤ G*E := by
    apply hs0.trans
    have hweight := mul_le_mul hBy hiH (data.intrinsicTensorNormSq_nonneg _ _) hB
    exact (add_le_add (mul_le_mul_of_nonneg_left hEd hQ) (mul_le_mul_of_nonneg_left hweight hQ)).trans_eq (by dsimp [G]; ring)
  have hfinal : w₀*|principalValue A z y| ≤ (30*L+G)*E := by
    apply (mul_le_mul_of_nonneg_right hww (abs_nonneg _)).trans
    rw [←abs_of_pos (hw₀.trans_le hww),←abs_mul]
    apply (congrArg abs he).le.trans
    exact (abs_sub _ _).trans ((add_le_add hfbound hsource).trans_eq (add_mul _ _ _).symm)
  calc |principalValue A z y| ≤ ((30*L+G)*E)/w₀ := (le_div_iff₀ hw₀).mpr (by simpa only [mul_comm _ w₀] using hfinal)
       _ = ((30*L+G)/w₀)*E := by ring


end JSPPenrose.FixedProfileJet
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian NeumannReflection
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The physical strong source bound holds on the positive side even when the compact set used to fix the constant contains the boundary face. -/
theorem tensor_path_outer_second_quadratic_load (c : SmoothCoordinateChart M) (baseData : SmoothInitialData M)
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hcV : IsCompact V) (htV : V⊆c.chart.target) :
    ∃ Q ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (s e : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let data := ProfileHomotopy.dataAt baseData tensorParameter; let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
      let A : TensorField := fun x i j => chartHeightAxial c data scale hs z f x i j
      let O := U ∩ upperHalfSpace 0
      e≤1/2 → IsOpen U → U⊆c.chart.target →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) → ContDiffOn ℝ 2 z U →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
      ContinuousOn (P₁ ∘ c.chart.symm) U →
      (∀ y∈O, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈O, interiorTraceBoundsAt c baseData scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      ∀ y∈O, y∈V → |LocalLpFreezing.classicalPrincipal A z y| ≤
        Q*(1+‖iteratedFDeriv ℝ 2 f y‖^2) + Q*(∑ i : Fin 3, (partialD i z y)^2) := by
  obtain ⟨F₀,hF₀,hfirstBound⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  let B := 4+|floor|+|ceiling|+G+Vmax+h+W+F₀
  have hb : 0≤B := by dsimp [B]; positivity
  have hbg : G≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hV,hh,hW,hF₀]
  have hbV : Vmax≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hh,hW,hF₀]
  have hbh : h≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hW,hF₀]
  have hbW : W≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hF₀]
  have hbF : F₀≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW]
  have hb4 : 4≤B := by dsimp [B]; linarith only [abs_nonneg floor,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
  obtain ⟨Q,hQ,hsrc⟩ := local_tensor_path_second_trace_growth c baseData scale δ τ ε size floor ν B hs hν hb penalty hp V hcV htV
  refine ⟨Q,hQ,?_⟩
  intro tensorParameter D F Z s e U ρ P₀ P₁ data f z A O he hU ht hD hF hz hsecond hsRange hρ h₀ h₁ hweights hgeom y hy hyV
  have hsU : O⊆U := inter_subset_left
  have hO : IsOpen O := hU.inter (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)
  let K := c.tensorInCoordinates data
  have pathGeometry := trace_bounds_on_tensor_path c baseData tensorParameter scale floor ceiling M₀
    G ν Vmax h e τ hs z f y (hgeom y hy)
  obtain ⟨hm,_,hdiag,hden,hden',hflo,hceil,hK,_,_,_⟩ := pathGeometry
  have hnear := hm.trans (show e≤1/2 from he)
  have hi := (matrix_elementwise_norm_of_near hnear).trans (show (2:ℝ)≤B by linarith only [hb4])
  have hk : ‖K y‖≤B := (Matrix.norm_le_iff hb).2 (fun i j => (hK i j).trans hbh)
  have hbelow := hflo.trans (chart_height_le_second_value c data scale hs f z y (ht (hsU hy)))
  have hzB : |z y|≤B := by
    apply abs_le.mpr
    dsimp only [B]
    constructor
    · linarith only [neg_abs_le floor,hbelow,abs_nonneg ceiling,hG,hV,hh,hW,hF₀]
    · linarith only [le_abs_self ceiling,hceil,abs_nonneg floor,hG,hV,hh,hW,hF₀]
  have hfB := (hfirstBound c data z f y (ht (hsU hy)) hnear hflo hceil).trans hbF
  have hsB : |s|≤B := by rw [abs_of_nonneg hsRange.1]; exact hsRange.2.trans hb4
  obtain ⟨hρ',h₀',h₁'⟩ := hweights y hy
  have h := hsrc tensorParameter D F Z s O ρ P₀ P₁ hO (hsU.trans ht) hD hF (hz.mono hsU) (hρ.mono hsU) (h₀.mono hsU) (h₁.mono hsU) hsecond hsRange.1 hsB y hy hyV
    hi (fun i => (hdiag i).trans hbg) hden (hden'.trans hbV) hk hflo hzB hfB (hρ'.trans hbW) (h₀'.trans hbW) (h₁'.trans hbW)
  rw [LocalLpFreezing.classicalPrincipal_eq_partial A (hz.contDiffAt (hU.mem_nhds (hsU hy)))]
  rw [principalValue,abs_neg,gradient_norm_sq_eq_sum] at h
  exact h.trans_eq (by ring)


end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_outer_second_quadratic_load
