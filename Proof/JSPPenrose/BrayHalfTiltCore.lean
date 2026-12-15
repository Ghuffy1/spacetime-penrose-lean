import JSPPenrose.BrayHalfTiltSplit

/-! Integrating the exact tilt identity over a compact core. -/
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

local instance BrayHalfTiltCoreMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltCoreBorel : BorelSpace M := ⟨rfl⟩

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

theorem cut_integral (D : SmoothInitialData M) (hU : IsOpen U)
    (hd : Disjoint K (chartOuterTail c R)) (hs : tsupport w ⊆ K) (f : M → ℝ) :
    (∫ x in U \ chartOuterTail c R, D.scalarGreenIntegrand f w x ∂D.volume) =
      ∫ x in U, D.scalarGreenIntegrand f w x ∂D.volume := by
  rw [← integral_indicator (hU.measurableSet.diff (tail_open c R).measurableSet),
    ← integral_indicator hU.measurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    by_cases hy : x ∈ chartOuterTail c R
    · rw [indicator_of_notMem (show x ∉ U \ chartOuterTail c R from fun h => h.2 hy)]
      exact (D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport f w
        (fun h => disjoint_left.mp hd (hs h) hy)).symm
    rw [indicator_of_mem (show x ∈ U \ chartOuterTail c R from ⟨hx,hy⟩)]
  rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ U \ chartOuterTail c R from
    fun h => hx h.1)]

variable [SigmaCompactSpace M]

theorem integral_change (D : SmoothInitialData M) (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (hm : MeasurableSet W) (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ) (hp : ∀ x, 0 < φ x)
    (f : M → ℝ) :
    (∫ x in W, f x ∂(D.conformal φ hφ hp).volume) =
      ∫ x in W, φ x ^ 6 * f x ∂D.volume := by
  rw [← integral_indicator hm,integral_conformal _ _ _ hi,← integral_indicator hm]
  congr 1
  ext x
  by_cases hx : x ∈ W
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

theorem core_change (D : SmoothInitialData M) (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (k : ℝ) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (h : CollarWeight g η χ O K) (hs : O ⊆ K) (hK : IsCompact K)
    (he : Tail (outside g) c a) (hd : Disjoint K (chartOuterTail c R))
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    let φ := factor D k g η
    let u := φ*f
    coreEnergy (D.conformal φ (factor_smooth D k hg h) (factor_positive D k g η))
        (outside g) c R f =
      coreEnergy D (outside g) c R u +
        k * ∫ x in outside g, normalDivergence D g (η * u^2) x ∂D.volume := by
  intro φ u
  let v := normalWeight D g η
  let w := η * u^2
  let z := χ * u^2
  have hu : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ u := (factor_smooth D k hg h).mul hf
  have hw : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ w := h.smooth.mul (hu.pow 2)
  have hv : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ v := Diffuse.weight_smooth D hg h.smooth h.regular
  have hz : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ z := h.cutoff.mul (hu.pow 2)
  have hw' : regularOn g w := fun x hx => h.regular x (tsupport_mul_subset_left hx)
  have hwK : tsupport (normalWeight D g w) ⊆ K :=
    (weight_support _ _ _).trans (tsupport_mul_subset_left.trans (h.supported.trans hs))
  have hzK : tsupport z ⊆ K := tsupport_mul_subset_left.trans h.compact
  have ht : HasCompactSupport z := hK.of_isClosed_subset (isClosed_tsupport _) hzK
  have hi₁ := integrable_core D he R (density_continuous D hu)
  have hi₂ := integrable_core D he R (normalDivergence_cont D hg hw hw')
  have hi₃ := integrable_core D he R (D.scalarGreenIntegrand_continuous hv (hg.mul hz))
  have hm := (outside_open hg).measurableSet.diff (tail_open c R).measurableSet
  unfold coreEnergy setEnergy
  rw [integral_change D hi hm]
  have heq : (fun x => φ x ^ 6 * Capacity.density
      (D.conformal φ (factor_smooth D k hg h) (factor_positive D k g η)) f x) =
        fun x => Capacity.density D u x + k *
          (normalDivergence D g w + D.scalarGreenIntegrand v (g*z)) x :=
    funext (split_density D k hg h hf)
  rw [heq]
  rw [integral_add hi₁ ((hi₂.add hi₃).const_mul k),integral_const_mul,integral_add' hi₂ hi₃,
    cut_integral D (outside_open hg) hd (show tsupport (g*z) ⊆ K from tsupport_mul_subset_right.trans hzK) v,
    outside_green D hi hv hg hz ht,add_zero]
  exact congrArg (_ + k * ·) (cut_integral D (outside_open hg) hd hwK g)

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
