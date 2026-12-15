import JSPPenrose.PreparedCollarComparison
import JSPPenrose.EndAreaContinuity
import JSPPenrose.OriginalTimelikeReduction
import JSPPenrose.CoordinateTruncationExhaustion

/-! Geometric rest-end hypotheses before any trapped regions or collars are selected. Compact support gives zero ADM momentum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data D : SmoothInitialData M}
    {e : AsymptoticEnd M}
local notation "𝓓" => M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M

variable [T2Space M] {m : ℝ}

structure RestExterior (data : SmoothInitialData M) (e : AsymptoticEnd M) (m : ℝ) : Prop where
  boundary : ((𝓡∂ 3).boundary M).Nonempty
  complete : data.IsComplete
  decay : e.HasRequiredDecay data
  third : ∃ s > (1/2:ℝ), TensorDecay 3 s (fun x => e.metricInCoordinates data x - 1)
  integrable : data.HasIntegrableConstraints
  support : ∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, data.secondFundamentalForm p = 0
  margin : ∀ p, 0 < constraintMargin data p
  far : ∃ L > (0:ℝ), ∃ R : ℝ, ∀ x : SpatialPoint, R < ‖x‖ →
    L * ‖x‖^(-(4:ℝ)) ≤ constraintMargin data (e.chart.symm x)
  trapped : ∃ signs : ConnectedComponents (BoundaryPoint M) → HorizonSign,
    ∀ x : BoundaryPoint M,
      data.boundaryUnitNormal.nullExpansion (signs (ConnectedComponents.mk x)) x < 0
  energy : Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 m)

theorem RestExterior.tensor_vanishes (h : RestExterior data e m) :
    ∃ R : ℝ, ∀ x : SpatialPoint, R < ‖x‖ → e.tensorInCoordinates data x = zeroTensorField x := by
  obtain ⟨K,hK,hk⟩ := h.support
  obtain ⟨n,hn⟩ := (e.eventually_compact_subset_interior_compl_outerTail data h.decay
    (fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop hK).exists
  refine ⟨n,?_⟩
  intro x hx
  have hu : e.chart.symm x ∉ K := fun ht => (interior_subset (hn ht)) ⟨x,hx,rfl⟩
  ext i j
  simp only [AsymptoticEnd.tensorInCoordinates,SmoothCoordinateChart.tensorInCoordinates,
    AsymptoticEnd.toSmoothCoordinateChart,hk _ hu,zeroTensorField]
  rfl

theorem RestExterior.rest_charges (h : RestExterior data e m)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data)) :
    q.energy = m ∧ q.momentum = 0 := by
  refine ⟨tendsto_nhds_unique q.energy_limit h.energy,?_⟩
  obtain ⟨R,hR⟩ := h.tensor_vanishes
  ext i
  apply tendsto_nhds_unique (q.momentum_limit i)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (0:ℝ)] with r hr hr'
  have hh := (admFluxes_eq_on_coordinate_tail (firstMetric:=e.metricInCoordinates data)
    (secondMetric:=e.metricInCoordinates data) R (fun _ _ => rfl) hR hr' hr).2 i
  rw [hh,admMomentumFlux_zero]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
