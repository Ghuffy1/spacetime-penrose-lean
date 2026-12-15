import JSPPenrose.FaceProfileMetric
import JSPPenrose.CollarCompactEndpoints

/-! Initial induced metric, horizontal control on every slice, and a terminal product region with zero tensor. -/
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
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable (P : FaceProfile X σ D η)

theorem FaceProfile.initial_metric (p : S × Icc (0:ℝ) 1) (ht : p.2.val = 0)
    (v w : SurfaceTangent p.1) :
    P.actual.metric.inner p (ProductCollar.compactLeafVector p v) (ProductCollar.compactLeafVector p w) =
      Y.inducedMetric data p.1 v w :=
  constructedCompactCollar_metric_initial Y data (X.signedStabilityDrift σ)
    P.first P.second (X.seamInitialCoefficient σ) P.terminal P.height P.length P.regularizer P.scale
    (X.signedStabilityDrift_smooth σ) P.first_smooth P.second_smooth
    (X.seamInitialCoefficient_smooth σ) P.first_pos P.second_pos
    P.terminal_pos.le P.regularizer_pos P.scale_pos p ht v w

theorem FaceProfile.terminal_zero (p : S × Icc (0:ℝ) 1) (ht : 7 / 8 < p.2.val) :
    P.actual.secondFundamentalForm p = 0 := by
  have hx : P.auxiliary.secondFundamentalForm p = 0 :=
    constructedCompactCollar_tensor_terminal_zero Y data (X.signedStabilityDrift σ)
    P.first P.second (X.seamInitialCoefficient σ) P.terminal P.height P.length P.regularizer P.scale
      (X.signedStabilityDrift_smooth σ) P.first_smooth P.second_smooth
    (X.seamInitialCoefficient_smooth σ) P.first_pos P.second_pos
    P.terminal_pos.le P.regularizer_pos P.scale_pos p ht
  change (-σ.factor) • P.auxiliary.secondFundamentalForm p + (0:ℝ) • P.auxiliary.metric.inner p = 0
  rw [hx]
  ext v w
  simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul,
    mul_zero, zero_mul, add_zero]

theorem FaceProfile.horizontal (p : S × Icc (0:ℝ) 1) (v : SurfaceTangent p.1) :
    (1 + η)⁻¹ ^ 2 * Y.inducedMetric data p.1 v v ≤
      P.actual.metric.inner p (ProductCollar.compactLeafVector p v) (ProductCollar.compactLeafVector p v) := by
  have hv : 0 ≤ Y.inducedMetric data p.1 v v := by
    by_cases h : v = 0
    · simp [h]
    exact (Y.inducedMetric_pos data _ _ h).le
  have h := mul_le_mul_of_nonneg_right (P.uniform p.2.val p.2.property p.1).1 hv
  change _ ≤ P.auxiliary.metric.inner p _ _
  unfold auxiliary
  rw [constructedCompactCollarInitialData_metric,ProductCollar.inclusion_compactLeafVector]
  rw [ProductCollar.metricForm_apply]
  simpa only [ProductCollar.rechartedInclusion_apply,mul_zero,zero_add] using h

end JSPPenrose.FixedProfileJet.ExhaustionData
