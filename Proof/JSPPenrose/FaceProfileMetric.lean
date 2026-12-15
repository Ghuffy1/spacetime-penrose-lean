import JSPPenrose.SearchProfileData
import JSPPenrose.CollarCompactDEC
import JSPPenrose.SignedInitialDataDEC

/-! The intrinsic energy margin on the compact product, including both end leaves and the sign required for attachment. -/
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
local instance faceProfileInterval : Fact ((0:ℝ) < 1) := ⟨by norm_num⟩
local instance faceProfileAtlas : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0:ℝ) 1) :=
  ProductCollar.compactHalfSpaceAtlas
local instance faceProfileSmooth : IsManifold (𝓡∂ 3) ∞ (S × Icc (0:ℝ) 1) :=
  ProductCollar.compactHalfSpace_isManifold

variable (P : FaceProfile X σ D η)

def FaceProfile.auxiliary : SmoothInitialData (S × Icc (0:ℝ) 1) :=
  constructedCompactCollarInitialData Y data (X.signedStabilityDrift σ)
    P.first P.second (X.seamInitialCoefficient σ) P.terminal P.height P.length P.regularizer P.scale
    (X.signedStabilityDrift_smooth σ) P.first_smooth P.second_smooth
    (X.seamInitialCoefficient_smooth σ) P.first_pos P.second_pos
    P.terminal_pos.le P.regularizer_pos P.scale_pos

def FaceProfile.actual : SmoothInitialData (S × Icc (0:ℝ) 1) :=
  P.auxiliary.affineSecondFundamental (-σ.factor) 0

theorem FaceProfile.auxiliary_margin (p : S × Icc (0:ℝ) 1) :
    P.gap / 4 ≤ constraintMargin P.auxiliary p := by
  exact constructedCompactCollar_energy_margin Y data (X.signedStabilityDrift σ)
    P.first P.second (X.seamInitialCoefficient σ) P.terminal P.height P.length P.regularizer P.scale (P.gap / 4)
    (X.signedStabilityDrift_smooth σ) P.first_smooth P.second_smooth
    (X.seamInitialCoefficient_smooth σ) P.first_pos P.second_pos
    P.terminal_pos.le P.regularizer_pos P.scale_pos
    (fun t ht z => (P.uniform t ht z).2.2) p

theorem FaceProfile.actual_margin (p : S × Icc (0:ℝ) 1) :
    P.gap / 4 ≤ constraintMargin P.actual p := by
  unfold constraintMargin actual
  rw [P.auxiliary.signed_energy_margin]
  exact P.auxiliary_margin p

theorem FaceProfile.strict (p : S × Icc (0:ℝ) 1) : 0 < constraintMargin P.actual p :=
  (div_pos P.gap_pos (by norm_num : (0:ℝ) < 4)).trans_le (P.actual_margin p)

end JSPPenrose.FixedProfileJet.ExhaustionData
