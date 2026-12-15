module

public import PhysicalStrongSecond
public import SecondPhysicalSource
public import ProfileEstimates.HomotopyInteriorHeight
public import IntrinsicCoordinateHessianBound
public import JSPPenrose.ConnectionDerivativeBounds

/-! The strong second equation has a family-uniform
quadratic source estimate on compact chart sets. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Set Filter Metric Manifold Matrix SmoothCoordinateChart CompactFlatHessian CoupledWarp
open EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

private theorem hessianSquare_le_nine (f : SpatialPoint → ℝ) (y : SpatialPoint) (hf : ContDiffAt ℝ 2 f y) :
    hessianSquare f y ≤ 9*‖iteratedFDeriv ℝ 2 f y‖^2 := by
  have he : ‖fderiv ℝ (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ 2 f y‖ := by
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
  have hcell (i j : SpatialIndex) : (partialD i (partialD j f) y)^2 ≤ ‖iteratedFDeriv ℝ 2 f y‖^2 := by
    have h := (fderiv ℝ (partialD j f) y).le_opNorm (spatialDirection i)
    have h' := norm_fderiv_partialDerivative_le hf j
    rw [←partialD_eq_partialDerivative,he] at h'
    have h'' : |partialD i (partialD j f) y| ≤ ‖iteratedFDeriv ℝ 2 f y‖ := by
      apply le_trans _ h'
      simpa [partialD,spatialDirection] using h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h'' 2
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hcell i j))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem original_flux_weight_lower (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale ν floor : ℝ) (hs : 0 < scale) (z f : SpatialPoint → ℝ)
    (y : SpatialPoint) (hy : y ∈ c.chart.target) (hden : ν ≤ c.volumeDensity data y)
    (ht : floor ≤ c.profileHeightInChart data scale hs z f y) :
    4*(ν*(Real.exp (2*floor)*profileLapse scale floor)) ≤ 4*chartFluxWeight c data scale hs z f y := by
  let t := c.profileHeightInChart data scale hs z f y
  let q := c.profileSlopeSquareInChart data f y
  have hq : 0 ≤ q := c.profileSlopeSquareInChart_nonneg data f hy
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2))
  have hl := profileLapse_monotone hs.le ht
  have hr : 1 ≤ Real.sqrt (1+(profileLapse scale t)^2*q) := by
    rw [Real.one_le_sqrt]
    linarith only [mul_nonneg (sq_nonneg (profileLapse scale t)) hq]
  have hprod := mul_le_mul he hl (profileLapse_pos _ _).le (Real.exp_pos _).le
  have hsqrt := mul_le_mul hprod hr (by norm_num : (0:ℝ)≤1) (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)).le
  rw [mul_one] at hsqrt
  exact mul_le_mul_of_nonneg_left (mul_le_mul hden hsqrt
    (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)).le ((c.volumeDensity_pos data hy).le)) (by norm_num)

/-- A common compact bound on the flux derivative and on the metric Hessian
comparison gives one strong-equation growth constant for a family of tensors. -/
theorem uniform_original_second_trace_growth_of_family_budgets {ι : Type*}
    (c : SmoothCoordinateChart M) (family : ι → SmoothInitialData M)
    (scale δ τ ε size floor ν B : ℝ) (hs : 0 < scale) (hν : 0 < ν) (hB : 0 ≤ B)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (L I : ℝ) (hL : 0≤L) (hI : 0<I)
    (hflux : ∀ index, ∀ (f z : SpatialPoint → ℝ) (y : SpatialPoint), y∈V →
      |z y|≤B → ‖_root_.gradient f y‖≤B → ContDiffAt ℝ 2 f y → DifferentiableAt ℝ z y →
      ‖fderiv ℝ (secondFluxStateMaps c (family index) scale hs ∘ fieldFluxState f z) y‖ ≤
        L*(1+‖_root_.gradient z y‖+‖iteratedFDeriv ℝ 2 f y‖))
    (hintr : ∀ index, ∀ F : M → ℝ, ∀ y∈V, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y) →
      (family index).intrinsicTensorNormSq ((family index).hessianTensor F) (c.chart.symm y) ≤
        I*(hessianSquare (F ∘ c.chart.symm) y+‖_root_.gradient (F ∘ c.chart.symm) y‖^2)) :
    ∃ C ≥ (0:ℝ), ∀ index, let data := family index; ∀ (D : Set M) (F Z : M → ℝ) (s : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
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
  obtain ⟨Q,hQ,hbulk⟩ := uniform_original_coordinate_bulk (M:=M) scale δ τ ε size B hs hB penalty hp
  let w₀ := 4*(ν*(Real.exp (2*floor)*profileLapse scale floor))
  have hw₀ : 0 < w₀ := by dsimp [w₀]; exact mul_pos (by norm_num) (mul_pos hν (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)))
  let G := Q+Q*(B*I*(9+B^2))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨(30*L+G)/w₀,div_nonneg (by positivity) hw₀.le,?_⟩
  intro index data D F Z s U ρ P₀ P₁ f z A hint ho ht hD hF hz hρ h₀ h₁ hsecond hs₀ hsB y hy hv g hg hdiag hνy hBy hK hfloor hzB hfB hρB h₀B h₁B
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
  have hweak := hsecond c hint U ho ht hD
  have he := original_classical_second_equation c data scale s δ τ ε size hs ho ht f z hf hz
    (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty hρ h₀ h₁ hp hweak y hy
  have hbn : |b| ≤ 1 := by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) zero_le_one
  have hPu := (second_flux_state_smooth c data scale hs (fieldFluxState f z y) (ht hy)).differentiableAt one_ne_zero
  have hPy : DifferentiableAt ℝ P y := hPu.comp y (differentiableAt_id.prodMk ((hzy.differentiableAt (by norm_num)).prodMk
    ((hfy.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)))
  have hfbound := second_flux_product_growth (P:=P) f z y b L hbn hL hPy
    (hflux index f z y hv hzB hfB hfy (hzy.differentiableAt (by norm_num)))
  let H := data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
  have hiH : H ≤ I*((9+B^2)*E) := by
    apply (hintr index F y hv (hF y hy)).trans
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

/-- On a compact interior patch, the actual weak scalar balance implies a strong
trace bound with growth quadratic in Dz and the ordinary second derivative of f.
The constant is fixed before the region, fields, and homotopy parameter. -/
theorem uniform_original_second_trace_growth (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale δ τ ε size floor ν B : ℝ) (hs : 0 < scale) (hν : 0 < ν) (hB : 0 ≤ B)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hc : IsCompact V) (htV : V ⊆ c.chart.target) :
    ∃ C ≥ (0:ℝ), ∀ (D : Set M) (F Z : M → ℝ) (s : ℝ) (U : Set SpatialPoint)
      (ρ P₀ P₁ : M → ℝ), let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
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
  obtain ⟨L,hL,hflux⟩ := uniform_original_flux_derivative c data scale hs V hc htV B
  obtain ⟨I,hI,hintr⟩ := c.exists_compact_intrinsicHessianNormSq_bound data V hc htV
  obtain ⟨C,hC,est⟩ := uniform_original_second_trace_growth_of_family_budgets c (fun _ : Unit => data)
    scale δ τ ε size floor ν B hs hν hB penalty hp V L I hL hI (fun _ => hflux) (fun _ => hintr)
  exact ⟨C,hC,est ()⟩

end JSPPenrose.FixedProfileJet
