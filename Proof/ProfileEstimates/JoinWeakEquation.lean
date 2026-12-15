module

public import ProfileEstimates.ReflectedJoinFloor
public import WeakPenrose.CanonicalWeakHeightEquation
public import WeakPenrose.CanonicalHeightFluxDecomposition
public import JSPPenrose.CoordinateWeakSourceH1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set Matrix SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Manifold MeasureTheory Metric
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def chartHeightAxial (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (y : SpatialPoint) (i k : SpatialIndex) : ℝ :=
  let g := c.metricInCoordinates data
  let t := c.profileHeightInChart data scale hs Z f y
  let q := c.profileSlopeSquareInChart data f y
  let l := profileLapse scale t
  let v := jetGradient g y (fderiv ℝ f y)
  let projection := (profileSlope scale t + 4) / normSquareResponse (profileLapse scale) t q * (l^2 / (1+l^2*q))
  (g y)⁻¹ i k - projection * v i * v k

def chartFluxWeight (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  let t := c.profileHeightInChart data scale hs Z f y
  let l := profileLapse scale t
  c.volumeDensity data y * (Real.exp (2*t) * l * Real.sqrt (1+l^2*c.profileSlopeSquareInChart data f y))

def chartHeightPrincipal (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (y : SpatialPoint) (i k : SpatialIndex) : ℝ :=
  let t := c.profileHeightInChart data scale hs Z f y
  let q := c.profileSlopeSquareInChart data f y
  chartFluxWeight c data scale hs Z f y * normSquareResponse (profileLapse scale) t q *
    chartHeightAxial c data scale hs Z f y i k

def chartScalarFlux (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ) (k : SpatialIndex) (y : SpatialPoint) : ℝ :=
  chartFluxWeight c data scale hs Z f y * ∑ i, chartHeightAxial c data scale hs Z f y i k *
    (4 * partialDerivative i Z y)

theorem tensor_free_flux_decomposition (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    {y : SpatialPoint} (hy : y ∈ U) (k : SpatialIndex) :
    chartScalarFlux c data scale hs Z f k y =
      (∑ i, chartHeightPrincipal c data scale hs Z f y i k * partialDerivative i (c.profileHeightInChart data scale hs Z f) y) +
      (c.profileBochnerWeightInChart data scale hs Z f y * c.bochnerFluxDensity data f k y +
        chartTraceFlux c data scale hs Z f k y) := by
  have h := c.canonical_height_flux_decomposition_in_chart data scale hs ho hu hZ hf hy (fun _ => 0) 0 k
  simpa only [chartScalarFlux,chartHeightPrincipal,chartFluxWeight,chartHeightAxial,chartTraceFlux,
    chartProjectedTrace,zero_mul,mul_zero,add_zero] using h

private theorem partial_continuous (U : Set SpatialPoint) (ho : IsOpen U) (f : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ 1 f U) (i : SpatialIndex) : ContinuousOn (partialDerivative i f) U := by
  intro x hx
  have h := (hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m := 0) (by norm_num)
  exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt

theorem chart_trace_flux_regular (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (hfirst : ∀ y ∈ U, TensorFreeTraceNear c data scale hs τ Z f y) (k : SpatialIndex) :
    ContDiffOn ℝ 1 (chartTraceFlux c data scale hs Z f k) U := by
  let g := c.metricInCoordinates data
  let t := c.profileHeightInChart data scale hs Z f
  intro x hx
  have hfx := hf.contDiffAt (ho.mem_nhds hx)
  have ht := (c.profileHeightInChart_contDiffOn data scale hs ho hu hZ hf).contDiffAt (ho.mem_nhds hx)
  have hl := ((profileLapse_contDiff scale).contDiffAt.of_le (m := 1) (by simp)).comp x ht
  have hd := (c.volumeDensity_contDiffAt data (hu hx)).of_le (m := 1) (by simp)
  have hinv := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (hu hx))
    (c.metricInCoordinates_posDef data (hu hx)).det_pos.ne').of_le (m := 1) (by simp)
  have hfd := hfx.fderiv_right (m := 1) (by norm_num)
  have hv : ContDiffAt ℝ 1 (fun y => jetGradient g y (fderiv ℝ f y) k) x := by
    apply ContDiffAt.sum
    intro i _
    have hc : ContDiffAt ℝ 1 (fun y => (g y)⁻¹ k i) x := contDiffAt_pi.mp (contDiffAt_pi.mp hinv k) i
    exact hc.mul (hfd.clm_apply contDiffAt_const)
  have hregular : ContDiffAt ℝ 1 (fun y => c.volumeDensity data y * Real.exp (2*t y) *
      (profileLapse scale (t y))^2 * (τ*f y) * jetGradient g y (fderiv ℝ f y) k) x :=
    (((hd.mul (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul ht))).mul (hl.pow 2)).mul
      (contDiffAt_const.mul (hfx.of_le (by norm_num)))).mul hv
  apply (hregular.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hfirst x hx] with y hy
  unfold chartTraceFlux profileBochnerWeightInChart
  dsimp only [t,g] at *
  linear_combination (c.volumeDensity data y * Real.exp (2*c.profileHeightInChart data scale hs Z f y) *
    (profileLapse scale (c.profileHeightInChart data scale hs Z f y))^2 *
    jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y) k) * hy

private theorem bochner_correction_continuous (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U) :
    let W := c.profileBochnerWeightInChart data scale hs Z f
    ContinuousOn (fun y => W y * c.bochnerDivergenceDensity data f y +
      ∑ i, c.bochnerFluxDensity data f i y * partialDerivative i W y) U := by
  intro W
  have hw := c.profileBochnerWeightInChart_contDiffOn data scale hs ho hu hZ hf
  apply (hw.continuousOn.mul (c.bochnerDivergenceDensity_continuousOn data ho hu hf)).add
  exact continuousOn_finsetSum _ fun i _ =>
    (c.bochnerFluxDensity_continuousOn data ho hu hf i).mul (partial_continuous U ho W hw i)

theorem join_divergence_continuousOn (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale τ : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (hfirst : ∀ y ∈ U, TensorFreeTraceNear c data scale hs τ Z f y) :
    ContinuousOn (joinDivergenceDensity c data scale hs Z f) U := by
  apply (bochner_correction_continuous c data scale hs ho hu f Z hZ hf).add
  exact continuousOn_finsetSum _ fun i _ => partial_continuous U ho _
    (chart_trace_flux_regular c data scale τ hs ho hu f Z hZ hf hfirst i) i

/-- Weak divergence after restoring the Bochner term and the remaining regular flux. -/
def correctedDivergenceDensity (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) (Z f : SpatialPoint → ℝ)
    (R : SpatialIndex → SpatialPoint → ℝ) (y : SpatialPoint) : ℝ :=
  let W := c.profileBochnerWeightInChart data scale hs Z f
  W y * c.bochnerDivergenceDensity data f y +
    (∑ i, c.bochnerFluxDensity data f i y * partialDerivative i W y) +
    ∑ i, partialDerivative i (R i) y

theorem corrected_divergence_continuousOn (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (R : SpatialIndex → SpatialPoint → ℝ) (hR : ∀ k, ContDiffOn ℝ 1 (R k) U) :
    ContinuousOn (correctedDivergenceDensity c data scale hs Z f R) U :=
  (bochner_correction_continuous c data scale hs ho hu f Z hZ hf).add
    (continuousOn_finsetSum _ fun k _ => partial_continuous U ho _ (hR k) k)

/-- Convert the tested scalar equation to the weak height equation on each
closed interior ball, retaining an arbitrary regular trace and drift flux. -/
theorem weak_height_from_regular_flux_decomposition {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ z ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint z)
    (scale : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z bulk : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (hbulk : ContinuousOn bulk U) (flux R : SpatialIndex → SpatialPoint → ℝ)
    (hR : ∀ k, ContDiffOn ℝ 1 (R k) U)
    (hdecomp : ∀ y ∈ U, ∀ k, flux k y =
      (∑ i, chartHeightPrincipal c data scale hs Z f y i k *
        partialDerivative i (c.profileHeightInChart data scale hs Z f) y) +
      (c.profileBochnerWeightInChart data scale hs Z f y * c.bochnerFluxDensity data f k y + R k y))
    {x : SpatialPoint} {r : ℝ} (hr : closedBall x r ⊆ U)
    (L : FullEllipticOp 3) (hL : IsLipCoeff L.toEllipticCoeff)
    (hb : L.b = fun _ _ => 0) (hc : L.c = fun _ => 0)
    (hA : ∀ y ∈ closedBall x r, ∀ i k, L.a y i k = chartHeightPrincipal c data scale hs Z f y i k)
    (hscalar : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ ball x r →
      (∑ i, ∫ y in ball x r, flux i y * partialDerivative i test y) =
        ∫ y in ball x r, -bulk y * test y) :
    ∃ (v : H1amb (ball x r)) (S : L2D (ball x r)),
      IsLocalWeakSolution L (ball x r) v S ∧
      (v 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball x r)] c.profileHeightInChart data scale hs Z f ∧
      S =ᵐ[volume.restrict (ball x r)] fun y => correctedDivergenceDensity c data scale hs Z f R y - bulk y := by
  let V := ball x r
  let D := closedBall x r
  let t := c.profileHeightInChart data scale hs Z f
  let W := c.profileBochnerWeightInChart data scale hs Z f
  have hVU : V ⊆ U := ball_subset_closedBall.trans hr
  have hLp {a : SpatialPoint → ℝ} (ha : ContinuousOn a D) : MemLp a 2 (volume.restrict V) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall x r) ball_subset_closedBall ha 2
  have ht := c.profileHeightInChart_contDiffOn data scale hs ho hu hZ hf
  have hW := c.profileBochnerWeightInChart_contDiffOn data scale hs ho hu hZ hf
  have hD (i : SpatialIndex) := partial_continuous U ho t ht i
  have hB (k : SpatialIndex) := hW.continuousOn.mul (c.bochnerFluxDensity_continuousOn data ho hu hf k)
  have hLA (i k : SpatialIndex) : Continuous (fun y => L.a y i k) := by
    apply LipschitzWith.continuous (K := ⟨hL.A1,hL.A1_nonneg⟩)
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,dist_eq_norm]
    change |L.a y i k - L.a z i k| ≤ hL.A1 * ‖y-z‖
    exact hL.lip i k y z
  have hdec (y : SpatialPoint) (hy : y ∈ D) (k : SpatialIndex) : flux k y =
      (∑ i, L.a y i k * partialDerivative i t y) +
      (W y * c.bochnerFluxDensity data f k y + R k y) := by
    simp only [hA y hy]
    exact hdecomp y (hr hy) k
  have hflux (k : SpatialIndex) : ContinuousOn (flux k) D := by
    apply ContinuousOn.congr _ (fun y hy => hdec y hy k)
    exact (continuousOn_finsetSum _ fun i _ => (hLA i k).continuousOn.mul ((hD i).mono hr)).add
      (((hB k).mono hr).add ((hR k).continuousOn.mono hr))
  have hsolve := c.exists_weak_height_solution_of_canonical_flux data hint scale hs isOpen_ball
    (hVU.trans hu) L hb hc (hZ.mono hVU) (hf.mono hVU) flux R (fun k => (hR k).mono hVU)
    (hLp (hbulk.neg.mono hr)) (fun k => hLp (hflux k)) (fun k => hLp ((hR k).continuousOn.mono hr))
    (fun k => hLp ((partial_continuous U ho (R k) (hR k) k).mono hr))
    (hLp (ht.continuousOn.mono hr)) (fun k => hLp ((hD k).mono hr)) (fun k => hLp ((hB k).mono hr))
    (hLp ((bochner_correction_continuous c data scale hs ho hu f Z hZ hf).mono hr))
    (fun k => (ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy => hdec y (ball_subset_closedBall hy) k)
    hscalar
  obtain ⟨v,S,hv,hS,heq⟩ := hsolve
  refine ⟨v,S,heq,hv,?_⟩
  filter_upwards [hS] with y hy
  change S y = _ at hy ⊢
  rw [hy]
  rw [sub_eq_add_neg,add_comm _ (-bulk y)]
  rfl

/-- The original divergence equation implies the height equation on the ball
after the canonical Bochner and first-trace fluxes are subtracted. -/
theorem weak_height_from_join_scalar_balance {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ z ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint z)
    (scale τ : ℝ) (hs : 0 < scale) {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (f Z bulk : SpatialPoint → ℝ) (hZ : ContDiffOn ℝ 1 Z U) (hf : ContDiffOn ℝ 2 f U)
    (hbulk : ContinuousOn bulk U) (hfirst : ∀ y ∈ U, TensorFreeTraceNear c data scale hs τ Z f y)
    {x : SpatialPoint} {r : ℝ} (hr : closedBall x r ⊆ U)
    (L : FullEllipticOp 3) (hL : IsLipCoeff L.toEllipticCoeff)
    (hb : L.b = fun _ _ => 0) (hc : L.c = fun _ => 0)
    (hA : ∀ y ∈ closedBall x r, ∀ i k, L.a y i k = chartHeightPrincipal c data scale hs Z f y i k)
    (hscalar : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ ball x r →
      (∑ i, ∫ y in ball x r, chartScalarFlux c data scale hs Z f i y * partialDerivative i test y) =
        ∫ y in ball x r, -bulk y * test y) :
    ∃ (v : H1amb (ball x r)) (S : L2D (ball x r)),
      IsLocalWeakSolution L (ball x r) v S ∧
      (v 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball x r)] c.profileHeightInChart data scale hs Z f ∧
      S =ᵐ[volume.restrict (ball x r)] fun y => joinDivergenceDensity c data scale hs Z f y - bulk y := by
  exact weak_height_from_regular_flux_decomposition c data hint scale hs ho hu f Z bulk hZ hf hbulk
    (chartScalarFlux c data scale hs Z f) (chartTraceFlux c data scale hs Z f)
    (chart_trace_flux_regular c data scale τ hs ho hu f Z hZ hf hfirst)
    (fun _ hy k => tensor_free_flux_decomposition c data scale hs ho hu f Z hZ hf hy k)
    hr L hL hb hc hA hscalar

end JSPPenrose.FixedProfileJet
