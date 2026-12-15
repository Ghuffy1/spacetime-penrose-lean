import JSPPenrose.PhysicalEndConnection
import JSPPenrose.ExteriorRadialCovariant
import JSPPenrose.ExteriorAxialLimit

/-! A fixed exterior radius for comparison with radial powers, independent of all the profile parameters. -/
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


theorem end_radial_condition (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ r > (0:ℝ), ∀ y : SpatialPoint, r ≤ ‖y‖ →
      y ∈ e.chart.target ∧ e.tensorInCoordinates data y = 0 ∧
      radialCondition d (e.metricInCoordinates data) y := by
  obtain ⟨R,hR,region⟩ := P.exterior_region e he
  suffices q : ∃ r > R, ∀ y : SpatialPoint, r ≤ ‖y‖ →
      radialCondition d (e.metricInCoordinates data) y by
    obtain ⟨r,hr,good⟩ := q
    exact ⟨r,hR.trans hr,fun y hy =>
      ⟨(region y (hr.trans_le hy)).1,(region y (hr.trans_le hy)).2.1,good y hy⟩⟩
  by_contra! bad
  let m := fun i : ℕ => (i:ℝ) + (R+1)
  have hm (i) : R < m i := by unfold m; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  choose x hx fail using fun i => bad (m i) (hm i)
  have large : Tendsto m atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx' : Tendsto x atTop (cocompact SpatialPoint) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hx large
  have hp (i) : 0 < ‖x i‖ := hR.trans_le ((hm i).le.trans (hx i))
  have hγ := (end_connection_small he hx' (d:=1) zero_lt_one (by norm_num)
    (by linarith only [P.geom.positive_rate])).2.2.1
  simp only [inv_radial,Real.rpow_one] at hγ
  have ht : Tendsto (fun i => scaledΓ (e.metricInCoordinates data) (x i)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun l =>
      hγ k j l
  obtain ⟨i,hi⟩ := some_axial_sign hd hd' hp (end_metric_flat he hx') ht
  exact fail i hi

end JSPPenrose.FixedProfileJet.ExhaustionData
