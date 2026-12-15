import JSPPenrose.FaceProfileEnds
import JSPPenrose.CollarSeamMomentum

/-! Matching normal row of trace-reversed momentum and the exact positive jump of the mean curvature. -/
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

theorem FaceProfile.matching (p : S × Icc (0:ℝ) 1) (ht : p.2.val = 0)
    (a : ℝ) (v : SurfaceTangent p.1) :
    let outward := -ProductCollar.compactNormal (collarLapse P.first P.second P.scale) p
    P.actual.traceReversedData.secondFundamentalForm p outward
      (a • outward + ProductCollar.compactLeafVector p v) =
    data.traceReversedData.secondFundamentalForm (Y.map p.1) (X.value p.1)
      (a • X.value p.1 + Y.differential p.1 v) :=
  X.constructedCompactCollar_momentum_row σ P.first P.second P.terminal P.height P.length P.regularizer P.scale
    P.first_smooth P.second_smooth P.first_pos P.second_pos
    P.terminal_pos.le P.regularizer_pos P.scale_pos p ht a v

theorem FaceProfile.jump (z : S) :
    let Y₀ := ProductCollar.boundarySliceSurface (S := S)
      (⟨0,by norm_num⟩ : Icc (0:ℝ) 1) (Or.inl rfl)
    Y₀.meanCurvature P.actual (-ProductCollar.compactNormal (collarLapse P.first P.second P.scale)) z -
      X.meanCurvature z = -X.nullExpansion σ z :=
  X.constructedCompactCollar_mean_jump σ P.first P.second P.terminal P.height P.length P.regularizer P.scale
    P.first_smooth P.second_smooth P.first_pos P.second_pos
    P.terminal_pos.le P.regularizer_pos P.scale_pos z

theorem SearchFace.seam_jump [T2Space M] (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (P : FaceProfile (unshift N) σ D η) (z : S) :
    let Y₀ := ProductCollar.boundarySliceSurface (S := S)
      (⟨0,by norm_num⟩ : Icc (0:ℝ) 1) (Or.inl rfl)
    Y₀.meanCurvature P.actual (-ProductCollar.compactNormal (collarLapse P.first P.second P.scale)) z -
      (unshift N).meanCurvature z = -k :=
  (P.jump z).trans (congrArg Neg.neg (h.expansion hs z))

end JSPPenrose.FixedProfileJet.ExhaustionData
