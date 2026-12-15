import JSPPenrose.PhysicalEndDirection
import JSPPenrose.ExteriorFlatRate
import JSPPenrose.ExteriorNewtonPower

/-! The metric and graph errors in the leading harmonic trace are smaller than the correcting power along the moving cuts. -/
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


theorem end_corrected_direction (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {σ : ℝ} (hσ : 0 < σ) (hr : σ < P.rate)
    (hx : Tendsto x atTop (cocompact SpatialPoint)) (hu : ∀ i, ‖x i‖ < (u i).r)
    (hpos : ∀ i, 0 < ‖x i‖) {C : ℝ} (hZ : ∀ i, |(u i).Z (e.chart.symm (x i))| ≤ C) :
    ∃ i, adjustedTrace σ (P.endParameters.A (P.endFields e (u i).F (u i).Z) (x i))
      (x i) < -((1+σ)*σ/2) := by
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
  have hs' : Tendsto (fun i => ‖x (φ i)‖^σ • (D.A (U (φ i)) (x (φ i)) - 1)) atTop (𝓝 0) :=
    mat_rate D.n D.hn hs (((metric_rate (P.end_conditions e he).2 hr).comp hx).comp hφ.tendsto_atTop)
      ((faster_than_power hx hc small σ).comp hφ.tendsto_atTop)
  have h0 := ((radialTrace_continuous 1).tendsto (0,v)).comp (hs'.prodMk_nhds hY.snd_nhds)
  have h1 := ((radialTrace_continuous (1+σ)).tendsto (1,v)).comp (hA.prodMk_nhds hY.snd_nhds)
  have h := (h0.const_mul 2).sub (h1.const_mul (1+σ))
  have lt : 2 * radialTrace 1 0 v - (1+σ) * radialTrace (1+σ) 1 v < -((1+σ)*σ/2) := by
    rw [radialTrace_flat _ hv,show radialTrace 1 0 v = 0 by simp [radialTrace]]
    nlinarith
  obtain ⟨i,hi⟩ := (h.eventually_lt_const lt).exists
  exact ⟨φ i,hi⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
