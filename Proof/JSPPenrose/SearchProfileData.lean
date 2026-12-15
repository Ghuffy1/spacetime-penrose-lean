import JSPPenrose.SearchProfiles

/-! All coefficients of the signed product construction, with one choice valid simultaneously on the entire closed interval. -/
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

structure FaceProfile (X : Y.UnitNormalField data) (σ : HorizonSign) (D η : ℝ) where
  first : S → ℝ
  second : S → ℝ
  first_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first
  second_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second
  first_pos : ∀ z, 0 < first z
  second_pos : ∀ z, 0 < second z
  gap : ℝ
  terminal : ℝ
  scale : ℝ
  height : ℝ
  length : ℝ
  regularizer : ℝ
  gap_pos : 0 < gap
  terminal_pos : 0 < terminal
  scale_pos : 0 < scale
  scale_lt : scale < D
  fits : ∀ z, collarLapse first second scale (z,0) < D
  height_pos : 0 < height
  length_pos : 0 < length
  length_lt : length < 1 / 8
  regularizer_pos : 0 < regularizer
  product_le : height * length ≤ 1
  end_bounds : ∀ z, 1 ≤ terminal - X.seamInitialCoefficient σ z ∧
    1 ≤ (terminal + X.seamInitialCoefficient σ z) / 2
  uniform : let initial := X.seamInitialCoefficient σ
            ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
              (1 + η)⁻¹ ^ 2 ≤
                Real.exp (2 * collarFactor first second initial terminal length scale (point, time)) ∧
              gap / 2 ≤ collarNullEnergy Y data (X.signedStabilityDrift σ)
                first second initial terminal length scale time point ∧
              gap / 4 ≤ collarNullEnergy Y data (X.signedStabilityDrift σ)
                  first second initial terminal length scale time point -
                collarNormalMomentum Y data (X.signedStabilityDrift σ)
                  first second initial terminal height length regularizer scale time point -
                Real.sqrt ((collarNormalMomentum Y data (X.signedStabilityDrift σ)
                    first second initial terminal height length regularizer scale time point) ^ 2 +
                  (collarTangentialMomentumSize Y data (X.signedStabilityDrift σ)
                    first second initial terminal length scale time point) ^ 2)

variable [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S]
  [PreconnectedSpace S]

theorem SearchFace.profile (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (hD : 0 < D) (hη : 0 < η) :
    Nonempty (FaceProfile (unshift N) σ D η) := by
  obtain ⟨u,v,hu,hv,hup,hvp,g,a,s,b,l,r,hg,ha,hs',hsD,hfit,hb,hl,hll,hr,hbl,hend,huniform⟩ :=
    h.profiles hs D hD η hη
  exact ⟨⟨u,v,hu,hv,hup,hvp,g,a,s,b,l,r,hg,ha,hs',hsD,hfit,hb,hl,hll,hr,hbl,hend,huniform⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
