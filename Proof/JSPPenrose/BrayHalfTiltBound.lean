import JSPPenrose.BrayHalfTiltCore
import JSPPenrose.BrayHalfTiltCurvature

/-! Uniform relative energy estimate for the seam tilt. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfTiltBoundMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltBoundBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Tilt
open SmoothPositivePartApproximation
variable {φ ψ η v w : M → ℝ} {Ω H : Set M} {δ k₀ : ℝ}
variable [T2Space M] {χ : M → ℝ}

variable [SigmaCompactSpace M]

theorem core_bound (hg : OuterCut D Ω H k₀ g) (hb : FluxBound D g O K C)
    (hi : ∀ x : M, (I₃).IsInteriorPoint x) (hp : ∀ x, 0 < D.scalarCurvature x)
    (hk : 0 < k₀) (hC : 0 < C) (hδ : k₀*C ≤ δ)
    (h : CollarWeight g η χ O K) (hs : O ⊆ K) (hK : IsCompact K)
    (he : Tail (outside g) c a) (hd : Disjoint K (chartOuterTail c R))
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    let φ := factor D k₀ g η
    (1-δ)*coreEnergy D (outside g) c R (φ*f) ≤
      coreEnergy (D.conformal φ (factor_smooth D k₀ hg.smooth h) (factor_positive D k₀ g η))
        (outside g) c R f := by
  intro φ
  let u := φ*f
  let w := η * u^2
  have hu : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ u := (factor_smooth D k₀ hg.smooth h).mul hf
  have hw : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ w := h.smooth.mul (hu.pow 2)
  have hw' : regularOn g w := fun x hx => h.regular x (tsupport_mul_subset_left hx)
  have hn (x : M) : w x ∈ Icc (0:ℝ) (u x^2) :=
    ⟨mul_nonneg (h.bounds x).1 (sq_nonneg _),mul_le_of_le_one_left (sq_nonneg _) (h.bounds x).2⟩
  have ht := hb u w hu hw (tsupport_mul_subset_left.trans h.supported) hw' hn
  have hle : (∫ x in K ∩ outside g, Capacity.density D u x ∂D.volume) ≤
      coreEnergy D (outside g) c R u :=
    setIntegral_mono_set (integrable_core D he R (density_continuous D hu))
      (Eventually.of_forall (density_nn hp u))
        (Eventually.of_forall (show K ∩ outside g ⊆ outside g \ chartOuterTail c R from
          fun _ hx => ⟨hx.2,fun ht => disjoint_left.mp hd hx.1 ht⟩))
  have hn' : 0 ≤ coreEnergy D (outside g) c R u := integral_nonneg (density_nn hp u)
  rw [core_change D hi k₀ hg.smooth h hs hK he hd hf]
  have hx := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hle hC.le)) hk.le
  change (1-δ)*coreEnergy D (outside g) c R u ≤ coreEnergy D (outside g) c R u +
    k₀ * ∫ x in outside g, normalDivergence D g w x ∂D.volume
  linarith only [hx,mul_le_mul_of_nonneg_right hδ hn']

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
