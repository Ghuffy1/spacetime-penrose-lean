import JSPPenrose.SearchProfileBand

/-! Exact signed trace of the native product in terms of the tangential coefficient and the normal correction. -/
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

open CoupledWarp ProfileHomotopy SmoothCoordinateChart
open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
open CompactFlatHessian IntrinsicFixedProfileSecondMap
open EmbeddedSurface RestCorrection
variable {X : Y.UnitNormalField data} {D η ζ α : ℝ}
  {e₀ : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}
set_option maxHeartbeats 500000

variable [CompactSpace S]
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth
open EmbeddedSurface.UnitNormalField ProductCollar
variable (P : FaceProfile X σ D η)
set_option synthInstance.maxHeartbeats 180000

theorem FaceProfile.native_trace (p : S × Icc (0:ℝ) 1) :
    σ.factor * traceValue P.actual p =
      -(3 * collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length (p.1,p.2.val) +
        collarCorrection P.terminal P.height P.length P.regularizer (p.1,p.2.val) /
          collarLapse P.first P.second P.scale (p.1,p.2.val)) := by
  let n := compactNormal (collarLapse P.first P.second P.scale) p
  have h : traceValue P.auxiliary p - P.auxiliary.secondFundamentalForm p n n =
      2 * collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length (p.1,p.2.val) :=
    X.constructedCompactCollar_trace_gap σ P.first P.second P.terminal P.height P.length
      P.regularizer P.scale P.first_smooth P.second_smooth P.first_pos P.second_pos
      P.terminal_pos.le P.regularizer_pos P.scale_pos p
  have hn : P.auxiliary.secondFundamentalForm p n n =
      collarCoefficient (X.seamInitialCoefficient σ) P.terminal P.length (p.1,p.2.val) +
        collarCorrection P.terminal P.height P.length P.regularizer (p.1,p.2.val) /
          collarLapse P.first P.second P.scale (p.1,p.2.val) :=
    compactNormal_tensor_normal Y data (collarLapse P.first P.second P.scale)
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
      (fun q => (collarLapse_positive P.first P.second P.scale P.scale_pos q).ne') p
  have ht : traceValue P.actual p = -σ.factor * traceValue P.auxiliary p := by
    unfold traceValue FaceProfile.actual
    rw [SmoothInitialData.affineSecondFundamental_trace]
    ring
  rw [ht,← mul_assoc,mul_neg,show σ.factor * σ.factor = 1 by cases σ <;> norm_num [HorizonSign.factor]]
  linarith only [h,hn]

end JSPPenrose.FixedProfileJet.ExhaustionData
