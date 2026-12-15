module
public import CenteredOddChartData
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section
namespace JSPPenrose.OuterFace
open Set Filter Metric MeasureTheory Manifold SmoothCoordinateChart NeumannReflection FixedProfileJet FixedAxisFreezing
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The original interior flux balance and zero outer Dirichlet trace furnish all
analytic inputs of the odd mollifier for the actual chart and a C¹ second field. -/
theorem physical_centered_odd_chart_data (R : ℝ) (hR : 0<R)
    (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (D : Set M) (F Z : M → ℝ)
    (scale s δ τ ε size : ℝ) (hs : 0<scale) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    {U : Set SpatialPoint} (ho : IsOpen U) (ht : U⊆c.chart.target) (hsub : closedBall (0:SpatialPoint) (8*R)⊆U)
    (hD : ∀ y∈ball (0:SpatialPoint) (4*R) ∩ upperHalfSpace 0, c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M)
    (hbal : InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty) :
    let f := F ∘ c.chart.symm; let z := Z ∘ c.chart.symm
    let P := secondFluxStateMaps c data scale hs ∘ fieldFluxState f z
    let a : CoefficientEntries := fun i k x => (P x).1 i k
    let b : FluxEntries := fun k x => max (1-s) 0*(P x).2 k
    let S := canonicalCoordinateBulk c data scale s δ τ ε size hs f z (c.tensorInCoordinates data)
      (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty
    ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 z U → ContinuousOn (ρ ∘ c.chart.symm) U →
    ContinuousOn (P₀ ∘ c.chart.symm) U → ContinuousOn (P₁ ∘ c.chart.symm) U → Continuous penalty →
    (∀ x∈U, x 0=0 → ∀ i k,a i k x=entrySign i k*a i k x) → (∀ x∈U,x 0=0 → z x=0) →
    ∃ A D : CoefficientEntries, ∃ Z : SpatialPoint → ℝ, ∃ N≥(0:ℝ),
      centeredWeakTraceOn A D Z (signedExtension 0 (-1) (weakSecondLoad a b z S)) (ball 0 (4*R)) ∧
      (∀ i k, ContinuousOn (A i k) (closedBall 0 (2*R))) ∧
      (∀ i k, AEStronglyMeasurable (D i k) volume) ∧ ContDiff ℝ 1 Z ∧
      (∀ x, Z (reflection 0 x)=(-1)*Z x) ∧
      (∀ x∈closedBall (0:SpatialPoint) (2*R), ∀ y∈closedBall (0:SpatialPoint) (2*R),
        ∀ i k, |A i k x-A i k y|≤N*dist x y) ∧
      (∀ i k, ∀ᵐ y ∂volume, y∈closedBall (0:SpatialPoint) (2*R) → |D i k y|≤N) ∧
      (∀ x∈closedBall (0:SpatialPoint) (2*R), 0≤x 0 →
        Z x=z x ∧ (∀ i,partialD i Z x=partialD i z x) ∧ ∀ i k, A i k x=a i k x) := by
  intro f z P a b S hf hz hρ h₀ h₁ hp hface hzero
  have hP (x) (hx : x∈U) : ContDiffAt ℝ 1 P x :=
    (second_flux_state_smooth c data scale hs (fieldFluxState f z x) (ht hx)).comp x
      (contDiffAt_id.prodMk ((hz.contDiffAt (ho.mem_nhds hx)).prodMk
        ((hf.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num))))
  have ha (i k) : ContDiffOn ℝ 1 (a i k) U := fun x hx =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (hP x hx).fst i) k).contDiffWithinAt
  have hb (k) : ContDiffOn ℝ 1 (b k) U := fun x hx =>
    (contDiffAt_const.mul (contDiffAt_pi.mp (hP x hx).snd k)).contDiffWithinAt
  have hmatch (x) (hx : x∈U) (k) : (∑ i, a i k x*partialD i z x)+b k x =
      canonicalCoordinateFlux c data scale s hs f z (c.tensorInCoordinates data) k x := by
    rw [canonical_coordinate_flux_eq c data scale s hs f z (c.tensorInCoordinates data) x (ht hx) k]
    obtain ⟨hentry,hd⟩ := second_flux_state_matches c data scale s hs f z x k
    apply congrArg₂ (·+·) _ hd
    unfold chartScalarFlux
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (secondFluxStateMaps c data scale hs (fieldFluxState f z x)).1 i k * _ = _
    rw [hentry,partialD_eq_partialDerivative]; ring
  have hK : ContinuousOn (c.tensorInCoordinates data) U := fun x hx =>
    (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
      (chart_prepared_tensor_regular c data x (ht hx) i k).continuousAt).continuousWithinAt
  have hS := canonical_coordinate_bulk_continuousOn c data scale s δ τ ε size hs ho ht f z
    (c.tensorInCoordinates data) hf hz hK (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty hρ h₀ h₁ hp

  apply exists_centered_odd_chart_data R hR ho hsub a b z S ha hb hz hS hface hzero
  have hsmall : closedBall (0:SpatialPoint) (4*R)⊆U := (closedBall_subset_closedBall (by linarith only [hR])).trans hsub
  have weak := original_second_weak_on_outer_halfball D c data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty
    hbal ho ht (4*R) hsmall hD hf hz
  have hcoord (x : SpatialPoint) (hx : x∈U) : coordinateFluxVector a b z x =
      originalSecondCoefficient c data scale hs f z x (_root_.gradient z x)+
        originalSecondDrift c data scale s hs f z (c.tensorInCoordinates data) x := by
    ext k
    exact (hmatch x hx k).trans (original_second_flux_component c data scale s hs f z (c.tensorInCoordinates data) x (ht hx) k).symm
  intro t ht'
  exact (setIntegral_congr_fun (measurableSet_ball.inter (measurableSet_upperHalfSpace 0)) (fun x hx =>
    congrArg (fun v : SpatialPoint => inner ℝ v (_root_.gradient t x)) (hcoord x (hsmall (ball_subset_closedBall hx.1))))).trans (weak t ht')

end JSPPenrose.OuterFace
#print axioms JSPPenrose.OuterFace.physical_centered_odd_chart_data
