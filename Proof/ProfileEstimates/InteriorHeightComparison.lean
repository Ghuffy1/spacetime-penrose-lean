module

public import ProfileEstimates.StationarySlopeDifferential
public import ProfileEstimates.InteriorProfileEquations
public import JSPPenrose.CoordinateDecay

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Filter Set Matrix Metric MeasureTheory Manifold
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The original scalar weak balance, with the actual tensor drift, volume
density, and finite-jet source, tested against compactly supported functions. -/
def CanonicalWeakBalanceOn (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s δ τ ε size : ℝ) (hs : 0 < scale) (U : Set SpatialPoint)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) : Prop :=
  ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ U →
    (∑ i, ∫ y in U, canonicalCoordinateFlux c data scale s hs f Z K i y * partialDerivative i test y) =
      ∫ y in U, -canonicalCoordinateBulk c data scale s δ τ ε size hs f Z K ρ P₀ P₁ penalty y * test y

/-- Convert both field equations to a local minimum comparison, including
the tensor terms throughout the neighborhood of the point. -/
theorem interior_height_comparison_of_scalar_equations [T2Space M] (c : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (hint : ∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y)
    (scale s δ τ ε size a : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 Z U)
    (hK : ∀ y ∈ U, ∀ i k, ContDiffAt ℝ 1 (fun z => K z i k) y)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (hρ : ContinuousOn ρ U)
    (h₀ : ContinuousOn P₀ U) (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty)
    (hfirst : ∀ y ∈ U, ChartTraceEquation c data scale τ a hs Z f K y)
    (hweak : CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f Z K ρ P₀ P₁ penalty)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (haxis : ∀ i ≠ (0 : SpatialIndex), partialDerivative i f x = 0) :
    let t := c.profileHeightInChart data scale hs Z f
    let R := chartRegularFlux c data scale s τ a hs Z f K
    let bulk := canonicalCoordinateBulk c data scale s δ τ ε size hs f Z K ρ P₀ P₁ penalty
    (∀ y ∈ U, -ε ≤ t y) →
    (t x = -ε → bulk x < correctedDivergenceDensity c data scale hs Z f R x) → -ε < t x := by
  intro t R bulk hfloor hsign
  by_contra h
  have he := le_antisymm (le_of_not_gt h) (hfloor x hx)
  have hKc : ContinuousOn K U := fun y hy =>
    (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => (hK y hy i k).continuousAt).continuousWithinAt
  have hbulk := canonical_coordinate_bulk_continuousOn c data scale s δ τ ε size hs ho hu f Z K hf hz
    hKc ρ P₀ P₁ penalty hρ h₀ h₁ hp
  have hR := chart_regular_flux_contDiffOn c data scale s τ a hs ho hu f Z K hz hf hK
  have hsource := (corrected_divergence_continuousOn c data scale hs ho hu f Z hz hf R hR).sub hbulk
  obtain ⟨lam,hlam,hell⟩ := chart_height_principal_at_join c data scale hs f Z x (hu hx) hg haxis
  obtain ⟨L,hL,hb,hc,hmatch⟩ := local_height_operator_of_coercive_matrix
    (chartHeightPrincipal c data scale hs Z f) x (chart_height_principal_regular c data scale hs ho hu f Z hz hf x hx)
    lam hlam hell
  obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and (ho.mem_nhds hx) hmatch)
  let V := ball x r
  have hxV : x ∈ V := mem_ball_self hr
  have hVU : V ⊆ U := fun y hy => (hV hy).1
  apply h
  apply strict_height_at_interior_of_positive_weak_source (isOpen_ball.mem_nhds hxV)
    ((c.profileHeightInChart_contDiffOn data scale hs ho hu hz hf).continuousOn.mono hVU)
    (fun y hy => hfloor y (hVU hy)) (hsource.continuousAt (ho.mem_nhds hx)) (sub_pos.mpr (hsign he))
  intro d _ hd
  have hDU : ball x d ⊆ U := (ball_subset_closedBall.trans hd).trans hVU
  refine ⟨L,hL,hc,?_⟩
  refine weak_height_from_regular_flux_decomposition c data hint scale hs ho hu f Z bulk hz hf hbulk
    (canonicalCoordinateFlux c data scale s hs f Z K) R hR ?_ (hd.trans hVU) L hL hb hc
    (fun y hy => (hV (hd hy)).2) ?_
  · intro y hy k
    rw [canonical_coordinate_flux_eq c data scale s hs f Z K y (hu hy) k]
    exact chart_full_flux_decomposition c data scale s τ a hs ho hu f Z K hz hf hy (hfirst y hy) k
  · intro test htest hcompact hts
    have htotal := hweak test htest hcompact (hts.trans hDU)
    have hgrad (i : SpatialIndex) :
        (∫ y in U, canonicalCoordinateFlux c data scale s hs f Z K i y * partialDerivative i test y) =
        ∫ y in ball x d, canonicalCoordinateFlux c data scale s hs f Z K i y * partialDerivative i test y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hDU
      intro y hy
      simp [partialDerivative, fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport test from fun h => hy.2 (hts h))]
    have hload : (∫ y in U, -bulk y * test y) = ∫ y in ball x d, -bulk y * test y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hDU
      intro y hy
      simp [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hts h))]
    change (∑ i, _) = ∫ y in U, -bulk y * test y at htotal
    simpa only [hgrad,hload] using htotal

/-- Pointwise stationary comparison for smooth first profiles on an interior chart. -/
theorem strict_height_at_stationary_coordinate_fields [T2Space M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y)
    (a scale s δ τ ε size : ℝ) (hs : 0 < scale) (hs₀ : 0 ≤ s) (hs₄ : s < 4) (hδ : δ ≤ 1/8)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f z : SpatialPoint → ℝ) (K : TensorField) (hf : ContDiffOn ℝ 2 f U) (hz : ContDiffOn ℝ 1 z U)
    (hK : ∀ y ∈ U, ∀ i k, ContDiffAt ℝ 1 (fun v => K v i k) y)
    (htrace : ∀ y ∈ U, ChartTraceEquation c data scale τ a hs z f K y)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (hdf : fderiv ℝ f x = 0) (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ)
    (hρ : ContinuousOn ρ U) (h₀ : ContinuousOn P₀ U) (h₁ : ContinuousOn P₁ U)
    (hp : Continuous penalty) (hp₀ : penalty 0 = 1)
    (hweak : CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z K ρ P₀ P₁ penalty)
    (hfloor : ∀ y ∈ U, -ε ≤ c.profileHeightInChart data scale hs z f y)
    (hmargin : ρ x + tensorNormSq 1 (K x) < size*P₀ x) :
    -ε < c.profileHeightInChart data scale hs z f x := by
  let t := c.profileHeightInChart data scale hs z f
  apply interior_height_comparison_of_scalar_equations c data hint scale s δ τ ε size a hs ho hu f z K
    hf hz hK ρ P₀ P₁ penalty hρ h₀ h₁ hp htrace hweak x hx hg
    (fun i _ => by simp [partialDerivative,hdf]) hfloor
  intro he
  let j := joinChartJet (c.metricInCoordinates data) f z x
  have hj : j.2.2.1 = 0 := by ext i; simp [j,joinChartJet,partialDerivative,hdf]
  have ht : t x = height 1 scale hs j := by
    unfold t profileHeightInChart height
    rw [normalized_chart_slope c data f z x hg]; rfl
  have hmin : IsLocalMin t x := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he.le.trans (hfloor y hy)
  have hcov := normalized_chart_critical_covector c data scale hs ho hu f z hz hf x hx hg hmin.fderiv_eq_zero
  have hbound := stationary_slope_load_lt_hessian_and_drift scale hs j (K x) hj hcov s δ τ ε size
    (ρ x) (P₀ x) (P₁ x) hs₀ hs₄ hδ penalty hp₀ (ht.symm.trans he) hmargin
  have heval := corrected_divergence_at_stationary_slope c data scale s τ a hs ho hu f z K hz hf hK
    x hx hg hdf (htrace x hx)
  dsimp only at heval ⊢
  rw [heval]
  unfold canonicalCoordinateBulk
  rw [hg,inv_one,mul_assoc]
  exact mul_lt_mul_of_pos_left hbound (c.volumeDensity_pos data (hu hx))

/-- At every stationary point of the first field in the interior a strict
penalty margin excludes floor contact. No estimates on the Hessian, tensor
derivatives, or curvature enter the margin. -/
theorem strict_height_at_stationary_first_profile [T2Space M]
    (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (a scale s δ τ ε size : ℝ) (hs : 0 < scale) (hs₀ : 0 ≤ s) (hs₄ : s < 4) (hδ : δ ≤ 1/8)
    (hfirst : SolvesFirstTrace D data F Z a scale τ hs)
    (c : SmoothCoordinateChart M) (hint : ∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (hregion : ∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (hρ : ContinuousOn ρ U) (h₀ : ContinuousOn P₀ U)
    (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty) (hp₀ : penalty 0 = 1) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let K := c.tensorInCoordinates data
    let t := c.profileHeightInChart data scale hs z f
    ContDiffOn ℝ 1 z U → fderiv ℝ f x = 0 →
    CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z K ρ P₀ P₁ penalty →
    (∀ y ∈ U, -ε ≤ t y) → ρ x + tensorNormSq 1 (K x) < size*P₀ x → -ε < t x := by
  intro f z K t hz hdf hweak hfloor hmargin
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (hfirst c y (hu hy) (hregion y hy)).1.contDiffWithinAt
  have hK (y : SpatialPoint) (hy : y ∈ U) := chart_prepared_tensor_regular c data y (hu hy)
  have htrace (y : SpatialPoint) (hy : y ∈ U) := chart_trace_equation_of_classical_solution D data F Z
    a scale τ hs hfirst c y (hu hy) (hregion y hy)
  exact strict_height_at_stationary_coordinate_fields c data hint a scale s δ τ ε size hs hs₀ hs₄ hδ ho hu
    f z K hf hz hK htrace x hx hg hdf ρ P₀ P₁ penalty hρ h₀ h₁ hp hp₀ hweak hfloor hmargin

end JSPPenrose.FixedProfileJet
