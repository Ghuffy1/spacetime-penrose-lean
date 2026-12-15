import JSPPenrose.PositiveLapseProfiles
import JSPPenrose.SurfaceSeamCoefficients

/-! The actual seam coefficient, exact jump, and collar parameters for the original signed side. -/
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

variable [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S]
  [PreconnectedSpace S]

open EmbeddedSurface

omit [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S] [PreconnectedSpace S] in
theorem SearchFace.mean_jump (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) (z : S) :
    2 * (unshift N).seamInitialCoefficient σ z - (unshift N).meanCurvature z = -k := by
  rw [(unshift N).seam_mean_jump,h.expansion hs]

theorem SearchFace.profiles (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (lapseBound : ℝ) (hlapseBound : 0 < lapseBound)
    (tolerance : ℝ) (htolerance : 0 < tolerance) :
    let initial := (unshift N).seamInitialCoefficient σ
    ∃ first second : S → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      ∃ gap terminal scale height length regularizer : ℝ,
        0 < gap ∧ 0 < terminal ∧ 0 < scale ∧ scale < lapseBound ∧
        (∀ point, collarLapse first second scale (point, 0) < lapseBound) ∧ 0 < height ∧ 0 < length ∧ length < 1 / 8 ∧
        0 < regularizer ∧ height * length ≤ 1 ∧
        (∀ point : S, 1 ≤ terminal - initial point ∧ 1 ≤ (terminal + initial point) / 2) ∧
        ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
          (1 + tolerance)⁻¹ ^ 2 ≤
            Real.exp (2 * collarFactor first second initial terminal length scale (point, time)) ∧
          gap / 2 ≤ collarNullEnergy Y data ((unshift N).signedStabilityDrift σ)
            first second initial terminal length scale time point ∧
          gap / 4 ≤ collarNullEnergy Y data ((unshift N).signedStabilityDrift σ)
              first second initial terminal length scale time point -
            collarNormalMomentum Y data ((unshift N).signedStabilityDrift σ)
              first second initial terminal height length regularizer scale time point -
            Real.sqrt ((collarNormalMomentum Y data ((unshift N).signedStabilityDrift σ)
                first second initial terminal height length regularizer scale time point) ^ 2 +
              (collarTangentialMomentumSize Y data ((unshift N).signedStabilityDrift σ)
                first second initial terminal length scale time point) ^ 2) := by
  exact (unshift N).exists_fitting_collar_profiles_of_lapse σ (h.positive_lapse hs)
    _ ((unshift N).seamInitialCoefficient_smooth σ) lapseBound hlapseBound tolerance htolerance

end JSPPenrose.FixedProfileJet.ExhaustionData
