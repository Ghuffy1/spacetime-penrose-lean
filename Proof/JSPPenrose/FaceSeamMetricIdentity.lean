import JSPPenrose.FaceInsertion
import JSPPenrose.BlendTraceMap

/-! The block metric computation at the seam implies equality of the two intrinsic forms on every tangent vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable (T : FaceTube X) (P : FaceProfile X σ D η)
    {d l u scale m : ℝ} (ha : -T.width < a) (hb : b < T.width)

omit [CompactSpace S] in
theorem metric_at_of_chart (F G : SmoothInitialData M) (C : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ C.chart.target)
    (h : C.metricInCoordinates F x = C.metricInCoordinates G x) :
    F.metric.inner (C.chart.symm x) = G.metric.inner (C.chart.symm x) := by
  let z := C.chart.symm x
  have hlin : (F.metric.inner z).toLinearMap = (G.metric.inner z).toLinearMap := by
    apply (C.coordinateBasis hx).ext
    intro i
    change F.metric.inner z (C.coordinateBasis hx i) = G.metric.inner z (C.coordinateBasis hx i)
    have hv : (F.metric.inner z (C.coordinateBasis hx i)).toLinearMap =
        (G.metric.inner z (C.coordinateBasis hx i)).toLinearMap := by
      apply (C.coordinateBasis hx).ext
      intro j
      rw [C.coordinateBasis_apply hx i,C.coordinateBasis_apply hx j]
      exact congrArg (fun A => A i j) h
    exact DFunLike.ext _ _ (fun v => LinearMap.congr_fun hv v)
  exact DFunLike.ext _ _ (fun v => LinearMap.congr_fun hlin v)

theorem FaceTube.seam_metric (hleft : a < 0) (hright : 0 < b)
    (ht : ∀ z, X.nullExpansion σ z < 0) (p : S × Icc a b) (hp : compactTime p = 0) :
    (P.outward (a := a) (b := b)).metric.inner p = (T.original ha hb).metric.inner p := by
  let center := p.1
  let coordinate := chartAt SurfacePoint center center
  have hc : center ∈ (chartAt SurfacePoint center).source := mem_chart_source _ _
  have hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target :=
    (chartAt SurfacePoint center).map_source hc
  let point : S × Icc a b := ((chartAt SurfacePoint center).symm coordinate,
    ⟨0, hleft.le, hright.le⟩)
  let chart := ProductCollar.interiorChart (left := a) (right := b) center
  have htarget : CollarCoordinates.leafInclusion 0 coordinate ∈ chart.chart.target := by
    rw [ProductCollar.interiorChart_target]
    rw [mem_ofPred, CollarCoordinates.leafInclusion_zero]
    simpa only [CollarCoordinates.leafInclusion, zero_smul, add_zero,
      BoundaryModel.projection_inclusion] using And.intro hcoordinate (And.intro hleft hright)
  have hpoint : chart.chart.symm (CollarCoordinates.leafInclusion 0 coordinate) = point := by
    have hvalue := ProductCollar.inclusion_inverseChart_value (S := S)
      (coordinate := CollarCoordinates.leafInclusion 0 coordinate) center
      (by simpa only [CollarCoordinates.leafInclusion_zero] using hleft)
      (by simpa only [CollarCoordinates.leafInclusion_zero] using hright)
    apply Prod.ext
    · have e := congrArg Prod.fst hvalue
      change _ = (chartAt SurfacePoint center).symm
        (BoundaryModel.projection (CollarCoordinates.leafInclusion 0 coordinate)) at e
      simpa only [point, CollarCoordinates.leafInclusion, zero_smul, add_zero,
        BoundaryModel.projection_inclusion] using! e
    · apply Subtype.ext
      have e := congrArg Prod.snd hvalue
      change _ = (CollarCoordinates.leafInclusion 0 coordinate) 0 at e
      rw [CollarCoordinates.leafInclusion_zero] at e
      exact e

  have hmatch := common_strict_seam_conditions X σ T.chart T.forward T.backward
    (T.contains ha hb) T.zero T.velocity
    (collarLapse P.first P.second P.scale)
    (collarFactor P.first P.second (X.seamInitialCoefficient σ) P.terminal P.length P.scale)
    (collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length)
    (collarCorrection P.terminal P.height P.length P.regularizer)
    (collarDrift (X.signedStabilityDrift σ))
    (collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth
      P.first_pos P.second_pos)
    (collarFactor_joint_smooth P.first P.second (X.seamInitialCoefficient σ) P.terminal
      P.length P.scale P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ)
      P.first_pos P.second_pos)
    (collarCoefficient_joint_smooth _ _ _ (X.seamInitialCoefficient_smooth σ))
    (collarCorrection_joint_smooth P.terminal P.height P.length P.regularizer
      P.terminal_pos.le P.regularizer_pos)
    (collarDrift_joint_smooth _ (X.signedStabilityDrift_smooth σ))
    (collarLapse_positive P.first P.second P.scale P.scale_pos)
    (collarFactor_initial P.first P.second _ P.terminal P.length P.scale)
    (collarCoefficient_initial _ P.terminal P.length)
    (collarDrift_initial (X.signedStabilityDrift σ))
    (fun z => by
      simpa only [neg_mul] using collarFactor_time_derivative P.first P.second
        (X.seamInitialCoefficient σ) P.terminal P.length P.scale
        P.first_smooth P.second_smooth (X.seamInitialCoefficient_smooth σ)
        P.first_pos P.second_pos z 0)
    ht hleft hright center coordinate hcoordinate
  have hmetric : chart.metricInCoordinates (P.outward (a := a) (b := b))
        (CollarCoordinates.leafInclusion 0 coordinate) =
      chart.metricInCoordinates (T.original ha hb) (CollarCoordinates.leafInclusion 0 coordinate) :=
    hmatch.1
  have he := metric_at_of_chart _ _ _ htarget hmetric
  have ep : point = p := Prod.ext ((chartAt SurfacePoint center).left_inv hc)
    (Subtype.ext hp.symm)
  rwa [hpoint,ep] at he

end JSPPenrose.FixedProfileJet.ExhaustionData
