import JSPPenrose.FaceNormalTube
import JSPPenrose.OrientedProductCollarData

/-! The original strip and the profile in a common outward time coordinate. -/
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

local instance faceStripAtlas : ChartedSpace (EuclideanHalfSpace 3) (S × Icc a b) :=
  ProductCollar.compactHalfSpaceAtlas
local instance faceStripSmooth : IsManifold (𝓡∂ 3) ∞ (S × Icc a b) :=
  ProductCollar.compactHalfSpace_isManifold

def FaceTube.original (T : FaceTube X) (ha : -T.width < a) (hb : b < T.width) :
    SmoothInitialData (S × Icc a b) :=
  compactInitialData data T.chart T.forward T.backward (T.contains ha hb)

def FaceProfile.outward (P : FaceProfile X σ D η) : SmoothInitialData (S × Icc a b) :=
  (ProductCollar.outwardCompactInitialData (left := a) (right := b) Y data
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
    (fun p => (collarLapse_positive P.first P.second P.scale P.scale_pos p).ne')).affineSecondFundamental
      (-σ.factor) 0

end JSPPenrose.FixedProfileJet.ExhaustionData
