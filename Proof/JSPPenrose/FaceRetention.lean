import JSPPenrose.FaceProfileOutward
import JSPPenrose.NativeCollarInteriorTransfer

/-! Pull the signed margin back to the interval selected by the height of the collar at each base point. -/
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


variable (P : FaceProfile X σ D η)

def FaceProfile.depth (z : S) : ℝ := collarLapse P.first P.second P.scale (z,0)

omit [CompactSpace S] in
theorem FaceProfile.depth_pos (z : S) : 0 < P.depth z :=
  collarLapse_positive P.first P.second P.scale P.scale_pos (z,0)

theorem FaceProfile.retained [Nonempty S] (p : S × Icc a b) (ha : a < compactTime p)
    (hb : compactTime p < b) (hl : -P.depth p.1 ≤ compactTime p) (hu : compactTime p ≤ 0) :
    P.gap / 4 ≤ constraintMargin (P.outward (a := a) (b := b)) p := by
  apply ProductCollar.outward_signed_unit_strictDEC Y data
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
    (fun p => (collarLapse_positive P.first P.second P.scale P.scale_pos p).ne')
    σ (collarLapse_positive P.first P.second P.scale P.scale_pos) a b (Fact.out : a < b)
    p ha hb hu hl (P.gap / 4)
  exact P.auxiliary_margin

end JSPPenrose.FixedProfileJet.ExhaustionData
