module
public import WeakGradientPhysical
public import TraceCoefficientModulus

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open EllipticPdes.Sobolev
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- An actual normalized patch with common radius and gradient bound throughout tensor scaling. -/
theorem normalized_weak_tensor_path_gradient_patch
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty)
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (O : Set SpatialPoint) (center : SpatialPoint)
    (hO : IsOpen O) (ht : O⊆c.chart.target) (hc : center∈O)
    (hn : Elliptic.matrixCLM (c.metricInCoordinates data center)⁻¹=1) :
    ∃ r > (0:ℝ), closedBall center r⊆O ∧ ∃ C ≥ (0:ℝ),
    ∀ (tensorParameter : ℝ) (D : Set M) (F Z : M → ℝ) (a s : ℝ) (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z O → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D (ProfileHomotopy.dataAt data tensorParameter) F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) O → ContinuousOn (P₀ ∘ c.chart.symm) O →
      ContinuousOn (P₁ ∘ c.chart.symm) O →
      (∀ y∈O, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈O, ∃ tol, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h tol τ hs z f y) →
      ∀ y∈closedBall center r, ‖_root_.gradient z y‖≤C := by
  obtain ⟨e,he,r₀,hr₀,hmain⟩ := tensor_path_weak_second_gradient (M:=M) scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hM hG hν hV hh hW penalty hp
  have hcon : ContinuousAt (fun y => Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹) center :=
    RegularizedNorm.matrixOperatorMap.continuous.continuousAt.comp
      (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (ht hc))
        (c.metricInCoordinates_posDef data (ht hc)).det_pos.ne').continuousAt
  have hclose : ∀ᶠ y in 𝓝 center, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖<e := by
    have hevent := hcon.tendsto.eventually (ball_mem_nhds (Elliptic.matrixCLM (c.metricInCoordinates data center)⁻¹) he)
    simpa only [mem_ball,dist_eq_norm,hn] using hevent
  obtain ⟨q,hq,hqsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hO.mem_nhds hc) hclose)
  let R := min r₀ (q/4)
  have hR : 0<R := lt_min hr₀ (by positivity)
  let U := ball center (3*R)
  let V := closedBall center (2*R)
  have houter : U ⊆ ball center q := ball_subset_ball (by linarith only [show R≤q/4 from min_le_right _ _,hq])
  have hUO : U⊆O := (houter.trans hqsub).trans inter_subset_left
  have hVU : V⊆U := closedBall_subset_ball (by linarith only [hR])
  obtain ⟨r,hr,hrR,C,hC,htest⟩ := hmain R hR (min_le_left _ _) c data V (isCompact_closedBall _ _) ((hVU.trans hUO).trans ht)
  have hin : closedBall center (r/2)⊆V := closedBall_subset_closedBall (by linarith only [hrR,hR])
  refine ⟨r/2,half_pos hr,(hin.trans hVU).trans hUO,C,hC,?_⟩
  intro tensorParameter D F Z a s ρ P₀ P₁ f z hint hD hF hz ha hfirst hsecond hsRange hρ h₀ h₁ hweights hgeom
  apply htest tensorParameter D F Z a s U center ρ P₀ P₁ hint isOpen_ball (hUO.trans ht)
    (fun y hy => hD y (hUO hy)) (fun y hy => hF y (hUO hy)) (hz.mono hUO) ha hfirst hsecond hsRange
    (hρ.mono hUO) (h₀.mono hUO) (h₁.mono hUO) (fun y hy => hweights y (hUO hy)) _ hVU (Subset.rfl)
  intro y hy
  obtain ⟨tol,hrel⟩ := hgeom y (hUO hy)
  exact ⟨(hqsub (houter hy)).2.le,hrel.2⟩

/-- In a chart normalized at the given point, a sufficiently small patch meets
the actual metric tolerance. Its radius and gradient bound are uniform in the
profiles. No metric closeness over a prescribed patch is required. -/
theorem normalized_weak_interior_gradient_patch
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hM : 0≤M₀) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty)
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (O : Set SpatialPoint) (center : SpatialPoint)
    (hO : IsOpen O) (ht : O⊆c.chart.target) (hc : center∈O)
    (hn : Elliptic.matrixCLM (c.metricInCoordinates data center)⁻¹=1) :
    ∃ r > (0:ℝ), closedBall center r⊆O ∧ ∃ C ≥ (0:ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a s : ℝ) (ρ P₀ P₁ : M → ℝ),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
      (∀ y∈O, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z O → |a|≤1 → SolvesFirstTrace D data F Z a scale τ hs →
      InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) O → ContinuousOn (P₀ ∘ c.chart.symm) O →
      ContinuousOn (P₁ ∘ c.chart.symm) O →
      (∀ y∈O, |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W) →
      (∀ y∈O, ∃ tol, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h tol τ hs z f y) →
      ∀ y∈closedBall center r, ‖_root_.gradient z y‖≤C := by
  obtain ⟨r,hr,hrO,C,hC,heval⟩ := normalized_weak_tensor_path_gradient_patch scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hM hG hν hV hh hW penalty hp c data O center hO ht hc hn
  refine ⟨r,hr,hrO,C,hC,?_⟩
  simpa only [tensor_path_zero] using heval 0

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.normalized_weak_tensor_path_gradient_patch
#print axioms JSPPenrose.FixedAxisFreezing.normalized_weak_interior_gradient_patch



