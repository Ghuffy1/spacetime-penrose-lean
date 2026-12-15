module

public import ProfileEstimates.ReflectedJoinEquation
public import ProfileEstimates.FirstProfileCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Set Filter Matrix SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Manifold
open MeasureTheory
open scoped Topology Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- On the whole coordinate target the metric slope in the local balance is
the finite-jet slope for the inverse coordinate metric. -/
theorem chart_slope_eq_coordinate_jet (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (f Z : SpatialPoint → ℝ) (y : SpatialPoint) (hy : y ∈ c.chart.target) :
    c.profileSlopeSquareInChart data f y =
      slopeNormSq ((c.metricInCoordinates data y)⁻¹) (joinChartJet (c.metricInCoordinates data) f Z y) := by
  let v := fun i => partialDerivative i f y
  have hgrad : WithLp.ofLp (_root_.gradient f y) = v := by
    funext i
    unfold v partialDerivative
    rw [← inner_gradient_left]
    simpa only [EuclideanSpace.basisFun_apply,spatialDirection] using
      (EuclideanSpace.inner_basisFun_real SpatialIndex (_root_.gradient f y) i).symm
  have hq := c.profileSlopeSquareInChart_nonneg data f hy
  unfold profileSlopeSquareInChart Elliptic.matrixCLM at hq ⊢
  rw [Matrix.inner_toEuclideanCLM] at hq ⊢
  simp only [hgrad] at hq ⊢
  change _ = max 0 (v ⬝ᵥ (((c.metricInCoordinates data y)⁻¹) *ᵥ v))
  exact (max_eq_right hq).symm

theorem chart_projected_trace_eq_first_trace (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (F Z : M → ℝ) (y : SpatialPoint) (hy : y ∈ c.chart.target)
    (hf : ContDiffAt ℝ 2 (F ∘ c.chart.symm) y) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let t := c.profileHeightInChart data scale hs z f y
    let l := profileLapse scale t
    l / Real.sqrt (1+l^2*c.profileSlopeSquareInChart data f y) *
      chartProjectedTrace c data scale hs z f y =
      traceValue ((c.metricInCoordinates data y)⁻¹) 0 scale hs (chartFirstJet c data F Z y) := by
  intro f z t l
  let g := c.metricInCoordinates data
  let j := joinChartJet g f z y
  let G := (g y)⁻¹
  have hH : coordinateHessian g f y = j.2.2.2 := by
    funext i k
    change coordinateHessian g f y i k = jetHessian g y (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y) i k
    unfold coordinateHessian jetHessian
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hf i k]
    rfl
  have hj : chartFirstJet c data F Z y = j := by
    change (z y,_,_,coordinateHessian g f y) = _
    rw [hH]; rfl
  have hq : c.profileSlopeSquareInChart data f y = slopeNormSq G j := chart_slope_eq_coordinate_jet c data f z y hy
  have ht : t = height G scale hs j := by unfold t profileHeightInChart height; rw [hq]; rfl
  have hv : jetGradient g y (fderiv ℝ f y) = gradient G j := rfl
  have hb : (fluxWeight G scale hs j)^2 = (profileLapse scale (height G scale hs j))^2 / denominator G scale hs j := by
    rw [fluxWeight,div_pow,Real.sq_sqrt (denominator_pos _ _ _ _).le]
  rw [hj,traceValue_zeroTensor_contraction]
  unfold chartProjectedTrace
  dsimp only
  dsimp only [l,t] at ht ⊢
  rw [ht,hq]
  change fluxWeight G scale hs j *
    ((∑ i, ∑ k, G i k * j.2.2.2 i k) -
      ((profileSlope scale (height G scale hs j)+4)/response G scale hs j *
       ((profileLapse scale (height G scale hs j))^2 / denominator G scale hs j)) *
      ∑ i, ∑ k, jetGradient g y (fderiv ℝ f y) i * jetGradient g y (fderiv ℝ f y) k * j.2.2.2 i k) = _
  rw [hv,← hb]
  apply congrArg (fluxWeight G scale hs j * ·)
  unfold tracePrincipal correction
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- The classical first equation on the truncation supplies the trace germ
used at the join as soon as the prepared tensor vanishes in its neighborhood. -/
theorem tensorFreeTraceNear_of_classical_solution (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (a scale τ : ℝ) (hs : 0 < scale)
    (hfirst : SolvesFirstTrace D data F Z a scale τ hs)
    (c : SmoothCoordinateChart M) (x : SpatialPoint)
    (hloc : ∀ᶠ y in 𝓝 x, y ∈ c.chart.target ∧ c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M ∧
      data.secondFundamentalForm (c.chart.symm y) = 0) :
    TensorFreeTraceNear c data scale hs τ (Z ∘ c.chart.symm) (F ∘ c.chart.symm) x := by
  filter_upwards [hloc] with y hy
  obtain ⟨hf,heq⟩ := hfirst c y hy.1 hy.2.1
  have hK : c.tensorInCoordinates data y = 0 := by
    ext i k
    simp [SmoothCoordinateChart.tensorInCoordinates,hy.2.2]
  exact (chart_projected_trace_eq_first_trace c data scale hs F Z y hy.1 hf).trans
    (by simpa only [Function.comp_apply,hK,smul_zero] using heq)

/-- On the reflected double the classical first equation and the canonical
weak second equation exclude closed-floor contact in an odd product collar. -/
theorem strict_join_height_of_classical_first_and_weak_second [T2Space M]
    (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (a scale τ δ ε size s : ℝ) (hs : 0 < scale) (hτ : 0 ≤ τ) (hδ : δ ≤ 1) (hpath : s < 4)
    (hfirst : SolvesFirstTrace D data F Z a scale τ hs)
    (c : SmoothCoordinateChart M) (hint : ∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (hregion : ∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M)
    (x : SpatialPoint) (hx : x ∈ U) (hjoin : x 0 = 0)
    (hg : c.metricInCoordinates data x = 1) (hp : ProductCollarAt (c.metricInCoordinates data) x)
    (hK : ∀ᶠ y in 𝓝 x, data.secondFundamentalForm (c.chart.symm y) = 0)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (hpen : penalty 0 = 1) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let g := c.metricInCoordinates data
    let j := joinChartJet g f z
    let t := c.profileHeightInChart data scale hs z f
    let bulk := fun y => c.volumeDensity data y *
      scalarLoad ((g y)⁻¹) (a • c.tensorInCoordinates data y) scale hs s δ τ ε size
        (ρ y) (P₀ y) (P₁ y) penalty (j y)
    ContDiffOn ℝ 1 z U → ContinuousOn bulk U →
    ((fun y => f (NeumannReflection.reflection 0 y)) =ᶠ[𝓝 x] (fun y => -f y)) →
    (∀ y ∈ U, -ε ≤ t y) →
    ρ x < size * (P₀ x + (1-(denominator 1 scale hs (j x))⁻¹)*P₁ x) →
    (∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ U →
      (∑ i, ∫ y in U, chartScalarFlux c data scale hs z f i y * partialDerivative i test y) =
      ∫ y in U, -bulk y * test y) →
    -ε < t x := by
  intro f z g j t bulk hz hbulk hodd hfloor hcharge hweak
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (hfirst c y (hu hy) (hregion y hy)).1.contDiffWithinAt
  have htrace := tensorFreeTraceNear_of_classical_solution D data F Z a scale τ hs hfirst c x (by
    filter_upwards [ho.mem_nhds hx,hK] with y hy hk
    exact ⟨hu hy,hregion y hy,hk⟩)
  have hKx : c.tensorInCoordinates data x = 0 := by
    ext i k
    simp [SmoothCoordinateChart.tensorInCoordinates,hK.self_of_nhds]
  apply strict_join_height_of_scalar_equations c data hint scale τ δ ε size s hs hτ hδ hpath
    ho hu f z bulk hf hz hbulk x hx hjoin hg hp hodd htrace (ρ x) (P₀ x) (P₁ x) penalty hpen
    hfloor hcharge _ hweak
  simp only [bulk,g,hg,inv_one,hKx,smul_zero,j]

end JSPPenrose.FixedProfileJet
