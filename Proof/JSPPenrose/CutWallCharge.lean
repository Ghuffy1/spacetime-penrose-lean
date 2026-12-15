import JSPPenrose.CutJointMeasure
import JSPPenrose.BoundaryAreaPositive

/-! Every neighborhood of a physical boundary point has positive wall area. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


open SmoothInitialData
lemma wall_positive (data : SmoothInitialData X) {point : X}
    (hpoint : point ∈ (𝓡∂ 3).boundary X) {V : Set X} (hv : V ∈ 𝓝 point) :
    0 < data.surfaceAreaMeasure (V ∩ (𝓡∂ 3).boundary X) := by
  let center : BoundaryPoint X := ⟨point, hpoint⟩
  let : RiemannianBundle (SpatialTangent : X → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : X → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace X := data.metricEMetricSpace
  obtain ⟨constant, _hconstant, N, hn, _hsource, hlipschitz⟩ :=
    RiemannianVolume.extChart_lipschitzOn_nhds (I := 𝓡∂ 3) center.val
  let neighborhood := N ∩ V
  have hneighborhood : neighborhood ∈ 𝓝 center.val := inter_mem hn hv
  let boundaryPart := neighborhood ∩ (𝓡∂ 3).boundary X
  let projection : X → SurfacePoint :=
    BoundaryModel.projection ∘ extChartAt (𝓡∂ 3) center.val
  have hprojection : LipschitzOnWith (‖BoundaryModel.projection‖₊ * constant)
      projection boundaryPart :=
    BoundaryModel.projection.lipschitzWith.comp_lipschitzOnWith
      (hlipschitz.mono (inter_subset_left.trans inter_subset_left))
  have hrelative : (Subtype.val : BoundaryPoint X → X) ⁻¹' neighborhood ∈ 𝓝 center :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hneighborhood
  have hchartNeighborhood : (BoundaryPoint.chart center) ''
      ((Subtype.val : BoundaryPoint X → X) ⁻¹' neighborhood) ∈
      𝓝 (BoundaryPoint.chart center center) :=
    (BoundaryPoint.chart center).image_mem_nhds (BoundaryPoint.mem_chart_source center) hrelative
  have himage : (BoundaryPoint.chart center) ''
      ((Subtype.val : BoundaryPoint X → X) ⁻¹' neighborhood) ⊆ projection '' boundaryPart := by
    rintro coordinate ⟨boundaryPoint, hmember, rfl⟩
    refine ⟨boundaryPoint.val, ⟨hmember, boundaryPoint.property⟩, ?_⟩
    rfl
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp hchartNeighborhood
  have hpositive : 0 < (MeasureTheory.volume : Measure SurfacePoint) (projection '' boundaryPart) :=
    (measure_ball_pos (MeasureTheory.volume : Measure SurfacePoint) (BoundaryPoint.chart center center) hradius).trans_le
      (measure_mono (hball.trans himage))
  have hmeasure : (MeasureTheory.volume : Measure SurfacePoint) (projection '' boundaryPart) ≤
      ((‖BoundaryModel.projection‖₊ * constant : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) *
        data.surfaceAreaMeasure boundaryPart := by
    simpa only [GeometricMeasure.euclidean_eq_volume, surfaceAreaMeasure, Nat.cast_ofNat] using
      (GeometricMeasure.lipschitzOn_image_le 2 hprojection)
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hpartZero : data.surfaceAreaMeasure boundaryPart = 0 :=
    measure_mono_null (show boundaryPart ⊆ V ∩ (𝓡∂ 3).boundary X from fun _ hx => ⟨hx.1.2,hx.2⟩) hzero
  rw [hpartZero, mul_zero] at hmeasure
  exact (not_le_of_gt hpositive) hmeasure

def withWall (t : joint d e W) : Measure X :=
  μ t + d.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary X)

lemma charges_wall (t : joint d e W) (hx : x ∈ (𝓡∂ 3).boundary X)
    (V : Set X) (hv : V ∈ 𝓝 x) : 0 < withWall t V := by
  obtain ⟨B,hb,ho,hx'⟩ := mem_nhds_iff.mp hv
  refine lt_of_lt_of_le ?_ (measure_mono hb)
  rw [withWall,add_apply,Measure.restrict_apply ho.measurableSet]
  exact (wall_positive d hx (ho.mem_nhds hx')).trans_le (le_add_self)
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
