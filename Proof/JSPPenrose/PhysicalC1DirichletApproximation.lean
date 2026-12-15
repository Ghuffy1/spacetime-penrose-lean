module
public import JSPPenrose.PhysicalFaceCoefficient
public import PhysicalCenteredOddData

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace JSPPenrose.FixedAxisFreezing
open Metric MeasureTheory Set Filter Manifold Matrix SmoothCoordinateChart NeumannReflection OuterFace FixedProfileJet FlatDirichlet CompactFlatHessian CoupledWarp
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Actual weak physical equation on the positive side supplies coercive smooth
Dirichlet approximants. The negative side is constructed by reflection. -/
theorem tensor_path_outer_physical_c1_approximants (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling M₀ G ν Vmax h W δ τ ε size : ℝ)
    (hs : 0<scale) (hG : 0≤G) (hν : 0<ν) (hV : 0≤Vmax) (hh : 0<h) (hW : 0≤W)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (V : Set SpatialPoint)
    (hcV : IsCompact V) (htV : V⊆c.chart.target) :
    ∃ Q≥(0:ℝ), ∀ (t : ℝ) (D : Set M) (F Z : M → ℝ) (s e : ℝ) (U : Set SpatialPoint) (ρ P₀ P₁ : M → ℝ),
    let active := ProfileHomotopy.dataAt data t
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let O := U ∩ upperHalfSpace 0
    let A := chartHeightAxial c data scale hs z f
    e≤1/2 → IsOpen U → U⊆c.chart.target →
    (∀ x∈O, c.chart.symm x∈interior D ∩ (𝓡∂ 3).interior M) →
    (∀ x∈O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x)) →
    ContDiffOn ℝ 2 f U → ContDiffOn ℝ 1 z U →
    (∀ x∈U, x 0=0 → f x=0 ∧ z x=0) →
    (∀ x∈U, x 0=0 → ∀ i k : SpatialIndex, ¬(i=0 ↔ k=0) → (c.metricInCoordinates data x)⁻¹ i k=0) →
    InteriorScalarBalance D active F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
    s∈Icc 0 4 → ContinuousOn (ρ ∘ c.chart.symm) U → ContinuousOn (P₀ ∘ c.chart.symm) U →
    ContinuousOn (P₁ ∘ c.chart.symm) U →
    (∀ x∈O, |ρ (c.chart.symm x)|≤W ∧ |P₀ (c.chart.symm x)|≤W ∧ |P₁ (c.chart.symm x)|≤W) →
    (∀ x∈O, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f x) →
    ∀ r>(0:ℝ), closedBall (0:SpatialPoint) (8*r)⊆U → closedBall (0:SpatialPoint) (2*r)⊆V →
    ∀ η>(0:ℝ), ∃ u : SpatialPoint → ℝ, ContDiff ℝ (⊤:ℕ∞) u ∧ (∀ x : SpatialPoint, x 0=0 → u x=0) ∧
      (∀ x∈upperClosedBall r, |u x-z x|≤η ∧ ∀ i, |partialD i u x-partialD i z x|≤η) ∧
      ∀ x∈upperClosedBall r, 0<x 0 → |LocalLpFreezing.classicalPrincipal A u x|≤
        Q*(1+‖iteratedFDeriv ℝ 2 f x‖^2)+Q*∑ i : Fin 3, (partialD i u x)^2 := by
  obtain ⟨C,hC,w₀,hw₀,hload⟩ := tensor_path_outer_weak_load_and_weight c data scale floor ceiling M₀ G ν Vmax h W δ τ ε size
    hs hG hν hV hh hW penalty hp V hcV htV
  obtain ⟨Q,hQ,hsmooth⟩ := smooth_odd_approximation_with_quadratic_load C w₀ hC hw₀
  refine ⟨Q,hQ,?_⟩
  intro t D F Z s e U ρ P₀ P₁ active f z O A he ho ht hD hF hf hz hface hmix hsecond hsrange hρ h₀ h₁ hweights hgeom r hr hsub hVsub η hη
  have mixed := physical_coefficient_face_parity c active scale hs f z U ho hf (fun x hx h => (hface x hx h).1) hmix
  have sub4 : ball (0:SpatialPoint) (4*r)⊆U := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub
  obtain ⟨a,da,v,N,hN,hw,ha,hda,hv,odd,lip,bound,jets⟩ := physical_centered_odd_chart_data r hr c active D F Z scale s δ τ ε size hs
    ρ P₀ P₁ penalty ho ht hsub (fun x hx => hD x ⟨sub4 hx.1,hx.2⟩) hsecond hf hz hρ h₀ h₁ hp mixed (fun x hx h => (hface x hx h).2)
  let w := fun x => 4*chartFluxWeight c active scale hs z f x
  have sub2 : closedBall (0:SpatialPoint) (2*r)⊆U := (closedBall_subset_closedBall (by linarith)).trans hsub
  have raw (x) (hx : x∈closedBall (0:SpatialPoint) (2*r)) (hyp : 0<x 0) := hload t F Z s e ρ P₀ P₁ x he (ht (sub2 hx)) (hVsub hx)
    (hF x ⟨sub2 hx,hyp⟩) (hz.contDiffAt (ho.mem_nhds (sub2 hx))) hsrange (hweights x ⟨sub2 hx,hyp⟩) (hgeom x ⟨sub2 hx,hyp⟩)
  have grow (x) (hx : x∈upperClosedBall (2*r)) (hyp : 0<x 0) := (raw x hx.1 hyp).2
  have gradEq (x) (hx : x∈upperClosedBall (2*r)) : _root_.gradient z x=_root_.gradient v x := by
    ext i
    rw [gradient_coordinate_apply,gradient_coordinate_apply]
    exact ((jets x hx.1 hx.2).2.1 i).symm
  have subR : closedBall (0:SpatialPoint) r⊆closedBall 0 (2*r) := closedBall_subset_closedBall (by linarith)
  have hH : ContinuousOn (iteratedFDeriv ℝ 2 f) (upperClosedBall (2*r)) := fun x hx =>
    ((hf.contDiffAt (ho.mem_nhds (sub2 hx.1))).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨u,hu,huf,huj,hus⟩ := hsmooth r hr a da v _ w A f (ball 0 (4*r)) (closedBall_subset_ball (by linarith)) hw
    ha hda hv odd N hN lip bound hH (fun x hx hyp => by simpa only [←gradEq x hx] using grow x hx hyp)
    (fun x hx hyp => (raw x (subR hx.1) hyp).1) (fun u hu x hx hyp => weighted_trace_of_chart_entries c active scale s hs f z u x a
      (hu.contDiffAt.of_le (by simp)) (jets x (subR hx.1) hx.2).2.2) η hη
  refine ⟨u,hu,huf,?_,hus⟩
  intro x hx
  obtain ⟨hval,hj,_⟩ := jets x (subR hx.1) hx.2
  change v x=z x at hval
  change ∀ i, partialD i v x=partialD i z x at hj
  exact ⟨by simpa only [hval] using (huj x hx).1, fun i => by simpa only [hj i] using (huj x hx).2 i⟩

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.tensor_path_outer_physical_c1_approximants

