import JSPPenrose.ExteriorScaledConnection
import JSPPenrose.PhysicalEndSequence

/-! An arbitrary escaping sequence on a prepared end has small coefficients at the comparison scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


omit [T2Space M] in
theorem end_metric_flat (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hx : Tendsto x atTop (cocompact SpatialPoint)) :
    Tendsto (fun i => e.metricInCoordinates data (x i)) atTop (𝓝 1) := by
  have h := (P.end_conditions e he).2.tendsto_zero P.geom.positive_rate
  have h1 : Tendsto (e.metricInCoordinates data) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using h.add_const (1:CovariantTensor)
  exact h1.comp hx

theorem end_connection_small (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hx : Tendsto x atTop (cocompact SpatialPoint))
    {d : ℝ} (hd : 0 < d) (hd' : d < 2) (hdp : d < P.rate + 1) :
    let g := e.metricInCoordinates data
    Tendsto (fun i => (radial d (x i))⁻¹ • fderiv ℝ g (x i)) atTop (𝓝 0) ∧
    (∀ k j l, Tendsto (fun i => gamma g (x i) k j l) atTop (𝓝 0)) ∧
    (∀ k j l, Tendsto (fun i => (radial d (x i))⁻¹ * gamma g (x i) k j l) atTop (𝓝 0)) ∧
    ∀ v k j l, Tendsto (fun i => (radial d (x i))⁻¹ *
      partialD v (fun y => gamma g y k j l) (x i)) atTop (𝓝 0) := by
  intro g
  obtain ⟨ht,hg⟩ := P.end_conditions e he
  have hs := (hx.eventually ht).mono fun _ h => e.metricInCoordinates_contDiffAt data h
  have hp := (hx.eventually ht).mono fun _ h => e.metricInCoordinates_posDef data h
  have h1 := end_metric_flat he hx
  have h2 := scaled_derivative g hg hdp
  have h3 := gamma_small hx hs h1 h2
  obtain ⟨r,_,reg⟩ := P.exterior_region e he
  obtain ⟨hF,hS⟩ := EndBarrier.rescaled_metric_jets e data P.rate r P.geom.positive_rate
    (fun _ h => (reg _ h).1) hg
  refine ⟨h2.comp hx,?_,h3,dgamma_small hd' hx hs hp h1 hF hS⟩
  intro k j l
  have h := h3 k j l
  simp only [inv_radial] at h
  simpa only [Real.rpow_zero,one_mul] using rescale_down hd hx h

theorem end_equations_outside (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    ∃ R > (0:ℝ), ∀ u : P.Solution, ∀ y : SpatialPoint, R < ‖y‖ → ‖y‖ < u.r →
      P.endParameters.Solves (P.endFields e u.F u.Z) y := by
  obtain ⟨R,hR,reg⟩ := P.exterior_region e he
  refine ⟨R,hR,?_⟩
  intro U y hy hr
  have ht := (reg y hy).1
  apply U.solves_end hp e ht _ ((P.cut_end_inside e he ((hR.trans hy).trans hr) ht).mpr hr)
  filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hy)] with z hz
  exact (reg z hz).2.1

end JSPPenrose.FixedProfileJet.ExhaustionData
