import JSPPenrose.PhysicalEndNoEscape

/-! A uniform exterior differential inequality on all sufficiently large truncations at fixed parameters. -/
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


theorem end_strength (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d s : ℝ} (hd : 0 < d) (hd' : d < 2) (hdp : d < P.rate + 1) (hs : s ≠ 0) :
    ∃ m > (0:ℝ), ∃ R > (0:ℝ), ∀ U : P.Solution, ∀ y : SpatialPoint, R < ‖y‖ → ‖y‖ < U.r →
      -(radial d y)^2 < strength (P.endParameters.A (P.endFields e U.F U.Z))
        (U.F ∘ e.chart.symm) (U.Z ∘ e.chart.symm) s m y := by
  obtain ⟨C,_,L,bound⟩ := P.global_bounds
  obtain ⟨r,_,reg⟩ := P.exterior_region e he
  by_contra! bad
  let m := fun i : ℕ => (i:ℝ) + 1
  have hm (i) : 0 < m i := by unfold m; positivity
  choose u x hx hu fail using fun i =>
    bad (m i) (hm i) (max (m i) (max L r)) (lt_max_of_lt_left (hm i))
  have large : Tendsto m atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hmx (i) : m i ≤ ‖x i‖ := (max_lt_iff.mp (hx i)).1.le
  have hx' : Tendsto x atTop (cocompact SpatialPoint) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hmx large
  have hz (i) : |(u i).Z (e.chart.symm (x i))| ≤ C := by
    obtain ⟨hl,hr⟩ := max_lt_iff.mp (max_lt_iff.mp (hx i)).2
    have hx0 := (hm i).trans_le (hmx i)
    have hi := (P.cut_end_inside e he (hx0.trans (hu i)) (reg (x i) hr).1).mpr (hu i)
    exact (bound (u i) (hl.trans (hu i)).le _ (interior_subset hi)).2.1
  obtain ⟨i,hi⟩ := end_good_point hp he hd hd' hdp hs hx' hu large hm hmx hz
  exact hi.not_ge (fail i)

end JSPPenrose.FixedProfileJet.ExhaustionData
