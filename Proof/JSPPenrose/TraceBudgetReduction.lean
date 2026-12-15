import JSPPenrose.TraceBudgetGeometry
import JSPPenrose.StrictEndReplacement

/-! The original numerical conclusion follows from preparation with a strict trace budget and the Riemannian half inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open AsymptoticEnd
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M} {m : ℝ}

structure BudgetPreparation (base : SmoothInitialData M) (m : ℝ) (C : ℝ≥0) where
  Y : Type u
  [top : TopologicalSpace Y]
  [t2 : T2Space Y]
  [connected : ConnectedSpace Y]
  [charts : ChartedSpace (EuclideanHalfSpace 3) Y]
  [manifold : IsManifold (𝓡∂ 3) ∞ Y]
  background : SmoothInitialData Y
  construction : BudgetGeometry background base m C

def AdmitsBudgetGeometry (base : SmoothInitialData M) (m : ℝ) : Prop :=
  ∀ C : ℝ≥0, 1 < C → Nonempty (BudgetPreparation base m C)
theorem AdmitsBudgetGeometry.of_half_inequality (h : AdmitsBudgetGeometry data m)
    (hR : HalfInequality.{u}) : penroseAreaRadius data.minimumSmoothEnclosingArea ≤ m := by
  have ht : Tendsto (fun t : ℝ => t*m) (𝓝[>] 1) (𝓝 m) := by
    have hc : Continuous (fun t : ℝ => t*m) := by fun_prop
    simpa only [one_mul] using (hc.tendsto 1).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hu : 1 < t := ht'
  let C : ℝ≥0 := ⟨t,zero_le_one.trans hu.le⟩
  obtain ⟨R⟩ := h C hu
  let := R.top
  let := R.t2
  let := R.connected
  let := R.charts
  let := R.manifold
  exact R.construction.energy_bound_of_boundary_comparison fun D E hD =>
    hR R.Y D _ _ _ _ E hD

variable [ConnectedSpace M]

def PreparesWithBudget (e : AsymptoticEnd M) : Prop :=
  ∀ (D : SmoothInitialData M) E, RestExterior D e E → AdmitsBudgetGeometry D E

theorem MarginalData.numerical_from_budget (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (preparation : PreparesWithBudget e)
    (riemannian : HalfInequality.{u}) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) :=
  h.of_rest_bounds q (RestCorrection.replaces_strict_ends e) fun D E hD =>

    (preparation D E hD).of_half_inequality riemannian

end JSPPenrose.FixedProfileJet.ExhaustionData
