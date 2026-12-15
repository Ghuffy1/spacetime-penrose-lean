import JSPPenrose.BrayHalfPositiveExterior

/-! The mass step of the discrete flow follows from a single exterior spectral estimate. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfSpectralReductionMeas : MeasurableSpace M := borel M
local instance BrayHalfSpectralReductionBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


theorem bound_of_spectral {S : ClosedSurface M} {E : ℝ}
    (hm : MinimalHalf D Ω S c b E)
    (hs : ∀ G : SmoothInitialData M, ∀ H q m B,
      PositiveExterior G Ω H c q m →
      (∀ w, Datum Ω w → Disjoint (tsupport w) (obstacle G) → B ≤ scalarEnergy G w) →
      B ≤ 4*Real.pi*m) :
    penroseAreaRadius (halfArea D Ω) ≤ E := by
  obtain ⟨r,R,q,hq,h₁,hg⟩ := choose_geometry hm
  let : SigmaCompactSpace M := sigma hg
  obtain ⟨J,hex,hΩ⟩ := hm.symmetry
  have he := of_half hg hΩ hex
  apply bound_of_capacity hm hg h₁
  intro a ha F h H hH
  have hu := normalized_superharmonic h ha he hg.positive_rate
  have hx := normalized_exterior hm hg hq h₁ h ha hH hu
  have ht := hs _ _ _ _ (dirichlet D Ω (obstacle (h.physical ha)) -
      charge D (normalizedFactor a F)) hx (fun w hw hd => hu.bound
      hg.interior hΩ.isOpen hw (by rwa [normalized_obstacle h ha hm.zero hu] at hd)
      hm.integrable (fun x => (hm.positive x).le))
  rw [normalized_charge h,← coefficient_identity D F] at ht
  have hπ := Real.pi_pos
  field_simp at ht ⊢
  linarith only [ht]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

