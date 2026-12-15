import JSPPenrose.FaceSeamMetricIdentity
import JSPPenrose.TimeExpansionStrip

/-! Metric, normal row and time component of the trace reversed tensor in every chart used in the positive strip estimate. -/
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

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

open CollarCoordinates

theorem FaceTube.seam_data (T : FaceTube X) (P : FaceProfile X σ D η)
    (ha : -T.width < a) (hb : b < T.width) (hleft : a < 0) (hright : 0 < b)
    (ht : ∀ z, X.nullExpansion σ z < 0) :
    ∀ z : S, ∀ y ∈ (ProductCollar.interiorChart (left := a) (right := b) z).chart.target,
      y 0 = 0 →
      let c := ProductCollar.interiorChart z
      c.metricInCoordinates (P.outward (a:=a) (b:=b)) y = c.metricInCoordinates (T.original ha hb) y ∧
      (∀ i, c.metricInCoordinates (T.original ha hb) y 0 i = if i = 0 then 1 else 0) ∧
      c.tensorComponents (T.original ha hb).traceReversedData.secondFundamentalForm y 0 0 =
        c.tensorComponents (P.outward (a:=a) (b:=b)).traceReversedData.secondFundamentalForm y 0 0 := by
  intro center y hy hy₀
  rw [ProductCollar.interiorChart_target] at hy
  let coordinate := BoundaryModel.projection y
  have hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target := hy.1
  have he : leafInclusion 0 coordinate = y := by
    simpa only [hy₀] using gaussianCoordinates_inverse y
  rw [← he]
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
  refine ⟨hmatch.1,?_,(hmatch.2.1 0).symm⟩
  intro index
  have hrow := compact_metric_normal_row X T.chart T.forward T.backward
    (T.contains ha hb) T.zero T.velocity hleft hright center
    ((chartAt SurfacePoint center).symm coordinate) ((chartAt SurfacePoint center).map_target hcoordinate) index
  rw [(chartAt SurfacePoint center).right_inv hcoordinate] at hrow
  exact hrow

end JSPPenrose.FixedProfileJet.ExhaustionData
