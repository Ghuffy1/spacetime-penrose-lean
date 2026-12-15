import JSPPenrose.PhysicalEndStrength
import JSPPenrose.ExteriorRadialTrace

/-! The radial power is strictly superharmonic sufficiently far out on either end, uniformly in the outer cut. -/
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


theorem end_good_direction (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d : ℝ} (hd : d < 1)
    (hx : Tendsto x atTop (cocompact SpatialPoint)) (hu : ∀ i, ‖x i‖ < (u i).r)
    (hpos : ∀ i, 0 < ‖x i‖) {C : ℝ} (hZ : ∀ i, |(u i).Z (e.chart.symm (x i))| ≤ C) :
    ∃ i, radialTrace d (P.endParameters.A (P.endFields e (u i).F (u i).Z) (x i))
      (Exterior.direction (x i)) < (d-1)/2 := by
  let Y := fun i => ((u i).Z (e.chart.symm (x i)), Exterior.direction (x i))
  have mem (i) : Y i ∈ Icc (-C) C ×ˢ sphere (0:SpatialPoint) 1 := by
    refine ⟨abs_le.mp (hZ i),?_⟩
    simpa only [Y,mem_sphere,dist_zero_right] using direction_norm (hpos i)
  obtain ⟨⟨t,v⟩,hm,φ,hφ,hY⟩ :=
    (isCompact_Icc.prod (isCompact_sphere _ _)).tendsto_subseq mem
  have hv : ‖v‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hm.2
  let D := P.endParameters
  let U := fun i => P.endFields e (u i).F (u i).Z
  obtain ⟨B,c,hc,small⟩ := end_grad_exp he hx hu
  have hdf := faster_than_power hx hc small 0
  simp only [Real.rpow_zero,one_smul] at hdf
  have hs : Tendsto (fun i => (U (φ i)).state (x (φ i))) atTop (𝓝 (flat t)) :=
    ((end_metric_flat he hx).comp hφ.tendsto_atTop).prodMk_nhds
      (hY.fst_nhds.prodMk_nhds (hdf.comp hφ.tendsto_atTop))
  have hA : Tendsto (fun i => D.A (U (φ i)) (x (φ i))) atTop (𝓝 1) := by
    rw [← mat_flat D.n D.hn t]
    exact (coefficients_smooth D.n D.hn t).1.continuousAt.tendsto.comp hs
  have h := ((radialTrace_continuous d).tendsto (1,v)).comp (hA.prodMk_nhds hY.snd_nhds)
  obtain ⟨i,hi⟩ := (h.eventually_lt_const
    (show radialTrace d 1 v < (d-1)/2 by rw [radialTrace_flat _ hv]; linarith only [hd])).exists
  exact ⟨φ i,hi⟩

theorem end_radial_bound (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ R > (0:ℝ), ∀ U : P.Solution, ∀ y : SpatialPoint, R < ‖y‖ → ‖y‖ < U.r →
      L (P.endParameters.A (P.endFields e U.F U.Z)) (radial d) y <
        -(d*(1-d)/2) * radial (d+2) y := by
  suffices tr : ∃ R > (0:ℝ), ∀ U : P.Solution, ∀ y : SpatialPoint, R < ‖y‖ → ‖y‖ < U.r →
      radialTrace d (P.endParameters.A (P.endFields e U.F U.Z) y)
        (Exterior.direction y) < (d-1)/2 by
    obtain ⟨R,hR,bd⟩ := tr
    refine ⟨R,hR,?_⟩
    intro U y hy h
    rw [radial_contraction _ d (hR.trans hy)]
    refine (mul_lt_mul_of_pos_left (bd U y hy h) (mul_pos hd (radial_pos _ (hR.trans hy)))).trans_eq ?_
    ring
  obtain ⟨C,_,L,bound⟩ := P.global_bounds
  obtain ⟨r,_,reg⟩ := P.exterior_region e he
  by_contra! bad
  let m := fun i : ℕ => (i:ℝ) + 1
  have hm (i) : 0 < m i := by unfold m; positivity
  choose u x hx hu fail using fun i =>
    bad (max (m i) (max L r)) (lt_max_of_lt_left (hm i))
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
  obtain ⟨i,hi⟩ := end_good_direction he hd' hx' hu (fun i => (hm i).trans_le (hmx i)) hz
  exact hi.not_ge (fail i)

end JSPPenrose.FixedProfileJet.ExhaustionData
