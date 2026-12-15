import JSPPenrose.SearchLapse

/-! Transfer both curvature eigenpairs and the complete lapse interpolation to the original metric and signed drift. -/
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

def PositiveLapse (X : Y.UnitNormalField data) (σ : HorizonSign) : Prop :=
    ∃ margin : ℝ, 0 < margin ∧ ∃ (first second : C(S, ℝ)) (firstValue secondValue : ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      margin ≤ firstValue ∧ margin ≤ secondValue ∧
      (∀ point, Y.surfaceDriftOperator data (Y.gaussCurvature data)
        (X.signedStabilityDrift σ) first point = firstValue * first point) ∧
      (∀ point, Y.surfaceDriftOperator data (Y.gaussCurvature data) 0 second point =
        secondValue * second point) ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun pair : ℝ × S => logLapseInterpolation first second pair.1 pair.2) ∧
      (∀ parameter point, 0 < logLapseInterpolation first second parameter point) ∧
      (∀ parameter, 0 ≤ parameter → parameter ≤ 1 → ∀ point,
        margin * logLapseInterpolation first second parameter point ≤
          Y.surfaceDriftOperator data (Y.gaussCurvature data)
            (parameter • X.signedStabilityDrift σ)
            (logLapseInterpolation first second parameter) point)

variable [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S]
  [PreconnectedSpace S]

theorem SearchFace.positive_lapse (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) :
    PositiveLapse (unshift N) σ := by
  have h₀ := h.lapse hs
  rw [unshift_drift N] at h₀
  exact h₀

end JSPPenrose.FixedProfileJet.ExhaustionData
