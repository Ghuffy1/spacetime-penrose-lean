import JSPPenrose.SearchStability
import JSPPenrose.SearchUnshift
import JSPPenrose.SurfaceStabilityLapse

/-! Two strict Gauss-curvature spectral gaps and a common positive interpolated lapse. -/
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

omit [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S]
  [PreconnectedSpace S] in
theorem SearchFace.strict (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) (z : S) :
    Real.sqrt ((data.traceShift σ k).intrinsicMomentumNormSq (Y.map z)) <
      (data.traceShift σ k).intrinsicEnergyDensity (Y.map z) :=
  sub_pos.mp (hs.margin.trans_le (hs.shifted _
    (interior_subset (hs.free ((supportRegion_closed _ _ _ _).frontier_subset (h.frontier z))))))

theorem SearchFace.lapse (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) :
    ∃ margin : ℝ, 0 < margin ∧ ∃ (first second : C(S, ℝ)) (firstValue secondValue : ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      margin ≤ firstValue ∧ margin ≤ secondValue ∧
      (∀ point, Y.surfaceDriftOperator (data.traceShift σ k) (Y.gaussCurvature (data.traceShift σ k))
        (N.signedStabilityDrift .future) first point = firstValue * first point) ∧
      (∀ point, Y.surfaceDriftOperator (data.traceShift σ k) (Y.gaussCurvature (data.traceShift σ k)) 0 second point =
        secondValue * second point) ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun pair : ℝ × S => logLapseInterpolation first second pair.1 pair.2) ∧
      (∀ parameter point, 0 < logLapseInterpolation first second parameter point) ∧
      (∀ parameter, 0 ≤ parameter → parameter ≤ 1 → ∀ point,
        margin * logLapseInterpolation first second parameter point ≤
          Y.surfaceDriftOperator (data.traceShift σ k) (Y.gaussCurvature (data.traceShift σ k))
            (parameter • N.signedStabilityDrift .future)
            (logLapseInterpolation first second parameter) point) := by
  obtain ⟨eig,heig,u,hu,hp,he⟩ := h.stability hs
  obtain ⟨z⟩ := ‹Nonempty S›
  exact N.exists_uniform_positive_lapse_of_stability_supersolution .future (h.strict hs)
    u hu (fun y => (hp y).le) ⟨z,(hp z).ne'⟩
    (fun y => (mul_nonneg heig (hp y).le).trans_eq (he y).symm)

end JSPPenrose.FixedProfileJet.ExhaustionData
