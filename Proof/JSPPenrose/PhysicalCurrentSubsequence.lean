import JSPPenrose.PhysicalCurrentRegular
import JSPPenrose.ExteriorCurrentCompact

/-! Energy control at a point of any escaping sequence with convergent rescaled height. -/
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


theorem LocalLimit.some_energy_good (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    {d : ℝ} (hd : 0 < d) (hd' : d < 2) (hdp : d < P.rate + 1)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hx : Tendsto x atTop (cocompact SpatialPoint)) (hx0 : ∀ i, 0 < ‖x i‖)
    {C : ℝ} (hc : ∀ i, |G.Z (e.chart.symm (x i))| ≤ C)
    {z : ℝ} (hz : Tendsto (fun i => ‖x i‖ * G.Z (e.chart.symm (x i))) atTop (𝓝 z)) :
    let U := P.endFields e G.F G.Z
    ∃ i, currentGood P.endParameters U (x i) (k i) (radial d (x i)) := by
  intro U
  have hm := tendsto_norm_cocompact_atTop.comp hx
  have hsol : ∀ᶠ i in atTop, P.endParameters.Solves U (x i) :=
    (hx.eventually (G.end_equations hp he)).mono fun _ h => h.1
  have hzero : Tendsto (fun i => U.z (x i)) atTop (𝓝 0) := (G.zero_end hp he hrate).1.comp hx
  obtain ⟨B,_,a,ha,r,_,bound⟩ := G.end_gradient_decay e he
  have hb : ∀ᶠ i in atTop, ‖Exterior.grad U.f (x i)‖ ≤ B * Real.exp (-(a*‖x i‖)) :=
    (hm.eventually_gt_atTop r).mono fun i hi => (grad_norm _ _).trans (bound _ hi)
  have hr (w : ℝ) := faster_than_power hx ha hb w
  have h0 := hr 0
  have h3 := hr 1
  simp only [Real.rpow_zero,one_smul] at h0
  simp only [Real.rpow_one] at h3
  have h1 : Tendsto (fun i => (radial d (x i))⁻¹ • Exterior.grad U.f (x i)) atTop (𝓝 0) := by
    simp only [inv_radial]
    exact hr d
  have h2 : Tendsto (fun i => ((radial d (x i))⁻¹)^2 • Exterior.grad U.f (x i))
      atTop (𝓝 0) := by
    simp only [inv_pow,radial_sq]
    simp only [inv_radial]
    exact hr (2*d)
  obtain ⟨A,_,l,hl,t,_,fbd⟩ := G.end_decay e he
  have hf : Tendsto (fun i => (radial d (x i))⁻¹ * U.f (x i)) atTop (𝓝 0) := by
    simp only [inv_radial]
    apply faster_than_power (f:=fun i => U.f (x i)) (C:=A) hx hl
    exact (hm.eventually_gt_atTop t).mono fun _ h => fbd _ h
  obtain ⟨dg,γ,γ₀,γ₁⟩ := end_connection_small he hx hd hd' hdp
  obtain ⟨bq,br⟩ := end_weight_small he hx hd'
  exact Exterior.some_energy_good (u:=fun _ => U) (x:=x) (b:=fun i => radial d (x i))
    (m:=fun i => ‖x i‖) (D:=P.endParameters) (k:=k) (z:=z) hk (fun i => radial_pos d (hx0 i)) hm (fun _ => rfl)
    hz hzero hsol hc (end_metric_flat he hx) h0 hf h1 h2 h3 dg γ γ₀ γ₁ bq br

end JSPPenrose.FixedProfileJet.ExhaustionData
