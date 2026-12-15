import JSPPenrose.PhysicalEndConnection
import JSPPenrose.ExteriorNoEscape

/-! Application of the normalized comparison estimate to the actual two equations along moving cuts. -/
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


theorem end_good_point (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d s : ℝ} (hd : 0 < d) (hd' : d < 2) (hdp : d < P.rate + 1) (hs : s ≠ 0)
    (hx : Tendsto x atTop (cocompact SpatialPoint)) (hu : ∀ i, ‖x i‖ < (u i).r)
    {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hpos : ∀ i, 0 < m i)
    (hmx : ∀ i, m i ≤ ‖x i‖) {C : ℝ} (hZ : ∀ i, |(u i).Z (e.chart.symm (x i))| ≤ C) :
    ∃ i, -(radial d (x i))^2 < strength (P.endParameters.A (P.endFields e (u i).F (u i).Z))
      ((u i).F ∘ e.chart.symm) ((u i).Z ∘ e.chart.symm) s (m i) (x i) := by
  let W := fun i => P.endFields e (u i).F (u i).Z
  obtain ⟨r,_,sol⟩ := end_equations_outside hp he
  have hsol : ∀ᶠ i in atTop, P.endParameters.Solves (W i) (x i) :=
    ((tendsto_norm_cocompact_atTop.comp hx).eventually_gt_atTop r).mono
      fun i h => sol (u i) (x i) h (hu i)
  obtain ⟨B,c,hc,bound⟩ := end_grad_exp he hx hu
  have hr (a : ℝ) := faster_than_power hx hc bound a
  have h0 := hr 0
  simp only [Real.rpow_zero,one_smul] at h0
  have h1 : Tendsto (fun i => (radial d (x i))⁻¹ • Exterior.grad (W i).f (x i)) atTop (𝓝 0) := by
    simp only [inv_radial]
    exact hr d
  have h2 : Tendsto (fun i => ((radial d (x i))⁻¹)^2 • Exterior.grad (W i).f (x i))
      atTop (𝓝 0) := by
    simp only [inv_pow,radial_sq]
    simp only [inv_radial]
    exact hr (2*d)
  obtain ⟨dg,γ,γ₀,γ₁⟩ := end_connection_small he hx hd hd' hdp
  obtain ⟨bq,br⟩ := end_weight_small he hx hd'
  exact some_good (u:=W) (x:=x) (b:=fun i => radial d (x i)) hs
    (fun i => radial_pos d ((hpos i).trans_le (hmx i))) hm hsol hZ
    (end_metric_flat he hx) h0 (end_first_small he hx hu d) h1 h2
    (small_coefficient hx hc bound hpos hmx) dg γ γ₀ γ₁ bq br

end JSPPenrose.FixedProfileJet.ExhaustionData
