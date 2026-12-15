import JSPPenrose.ExteriorThirdRate
import JSPPenrose.PhysicalHessianPower
import JSPPenrose.ExhaustionSmoothMetric

/-! The two prescribed weights have the required differentiated decay on any scale bounded by the radius. -/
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
theorem end_weight_rate (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {q p : ℝ} (hq : 0 < q) (hp : p < q) {d : SpatialPoint → ℝ}
    (hd : ∀ᶠ x in cocompact SpatialPoint, |d x| ≤ ‖x‖) :
    SlowRate d p (P.weight q ∘ e.chart.symm) := by
  have hw : DerivativeDecay 2 q (P.weight q ∘ e.chart.symm) :=
    (twoEndWeight_tail P.c P.b P.geom.disjoint e he P.baseRadius q P.baseRadius_pos.le hq.le
      (fun _ hy => P.end_point e he hy.le)).1
  obtain ⟨C,_,R,_,hb⟩ := hw
  have ht := (tendsto_norm_cocompact_atTop (E:=SpatialPoint)).eventually_gt_atTop R
  have hv : EndSmall p (P.weight q ∘ e.chart.symm) := by
    apply small_of_bound (C:=C) hp
    filter_upwards [ht] with y hy
    simpa only [radial,norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using hb 0 (by decide) y hy
  have hf : EndSmall (p+1) (fderiv ℝ (P.weight q ∘ e.chart.symm)) := by
    apply small_of_bound (C:=C) (add_lt_add_left hp 1)
    filter_upwards [ht] with y hy
    simpa only [radial,norm_iteratedFDeriv_one,Nat.cast_one] using hb 1 (by decide) y hy
  refine SlowRate.radial hv hd ?_ (fun i => hf.axis i)
  filter_upwards [(P.end_conditions e he).1] with y hy
  have inv := e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds hy)
  exact (((P.weight_smooth q _).comp y inv).contDiffAt).differentiableAt (by simp)

end JSPPenrose.FixedProfileJet.ExhaustionData
