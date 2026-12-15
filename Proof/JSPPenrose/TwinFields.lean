import JSPPenrose.MirrorTwins

/-! The twin ends inherit the metric in coordinates and the intrinsic constraint margin exactly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

open AsymptoticEnd OuterAtlas
variable {e : AsymptoticEnd M} {r b m : ℝ} {y : SpatialPoint}

variable (hr : e.radius ≤ r) (ht : e.outerTail r ⊆ U)
include ht

variable {base : SmoothInitialData M}
    (hm : ∀ p ∈ e.outerTail r, SameNear data base p)
include hm

theorem twin_metric (s : Bool) (hy : r < ‖y‖) :
    (D.twin hr s).metricInCoordinates D.doubled y = e.metricInCoordinates base y := by
  have he := (D.patch s).chart_metric (e:=tailChart e hr) (D.twin_target hr ht s hy)
  refine he.trans ?_
  change e.toSmoothCoordinateChart.metricInCoordinates (signData data s) y =
    e.toSmoothCoordinateChart.metricInCoordinates base y
  have hh := (hm (e.chart.symm y) ⟨y,hy,rfl⟩).metric.self_of_nhds
  ext i j
  unfold SmoothCoordinateChart.metricInCoordinates
  change data.metric.inner (e.toSmoothCoordinateChart.chart.symm y) =
    base.metric.inner (e.toSmoothCoordinateChart.chart.symm y) at hh
  rw [sign_metric,hh]

theorem twin_margin (s : Bool) (hy : r < ‖y‖) :
    constraintMargin D.doubled ((D.twin hr s).chart.symm y) =
      constraintMargin base (e.chart.symm y) := by
  have hu := ht (show e.chart.symm y ∈ e.outerTail r from ⟨y,hy,rfl⟩)
  have hp : e.chart.symm y ∈ D.original.map.target := Or.inl hu
  have hg := (D.original.margin hp (D.side_interior hu)).trans
    (margin_congr (hm _ ⟨y,hy,rfl⟩))
  change constraintMargin D.doubled (D.inject false (e.chart.symm y)) = _ at hg
  rw [D.inject_positive _ (subset_closure hu)] at hg
  rw [D.twin_inverse hr ht s hy]
  cases s
  · exact hg
  exact (reflected_margin D.reflection (D.sectionMap false (e.chart.symm y))
    (D.all_inside _)).trans hg

theorem twin_decay (s : Bool) {n : ℕ} {a : ℝ}
    (hd : TensorDecay n a (fun x => e.metricInCoordinates base x - 1)) :
    TensorDecay n a (fun x => (D.twin hr s).metricInCoordinates D.doubled x - 1) :=
  tensorDecay_of_coordinate_tail_eq (radius:=r)
    (fun _ hy => congrArg (fun g => g - 1) (D.twin_metric hr ht hm s hy)) hd

theorem twin_energy (s : Bool)
    (he : Tendsto (admEnergyFlux (e.metricInCoordinates base)) atTop (𝓝 m)) :
    Tendsto (admEnergyFlux ((D.twin hr s).metricInCoordinates D.doubled)) atTop (𝓝 m) := by
  apply he.congr'
  filter_upwards [eventually_gt_atTop r,eventually_gt_atTop 0] with t h h₀
  exact (admFluxes_eq_on_coordinate_tail (firstTensor:=0) (secondTensor:=0) r
    (fun _ hy => D.twin_metric hr ht hm s hy) (fun _ _ => rfl) h₀ h).1.symm

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
