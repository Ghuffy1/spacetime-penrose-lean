module

public import JSPPenrose.CompactCollarInitialData
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
Smooth rescaling of each product-collar time fibre. Its differential at
time zero fixes the tangential directions and rescales the time direction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def timeScaling (weight : S → ℝ) (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight)
    (hnonzero : ∀ point, weight point ≠ 0) : (S × ℝ) ≃ₘ⟮model, model⟯ (S × ℝ) where
  toFun point := (point.1, point.2 * weight point.1)
  invFun point := (point.1, point.2 * (weight point.1)⁻¹)
  left_inv point := by
    apply Prod.ext
    · rfl
    · change (point.2 * weight point.1) * (weight point.1)⁻¹ = point.2
      rw [mul_assoc, mul_inv_cancel₀ (hnonzero point.1), mul_one]
  right_inv point := by
    apply Prod.ext
    · rfl
    · change (point.2 * (weight point.1)⁻¹) * weight point.1 = point.2
      rw [mul_assoc, inv_mul_cancel₀ (hnonzero point.1), mul_one]
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.mul (hweight.comp contMDiff_fst))
  contMDiff_invFun := contMDiff_fst.prodMk
    (contMDiff_snd.mul ((hweight.inv₀ hnonzero).comp contMDiff_fst))

theorem timeScaling_apply (weight : S → ℝ) (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight)
    (hnonzero : ∀ point, weight point ≠ 0) (point : S × ℝ) :
    timeScaling weight hweight hnonzero point = (point.1, point.2 * weight point.1) := rfl

theorem timeScaling_zero (weight : S → ℝ) (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight)
    (hnonzero : ∀ point, weight point ≠ 0) (point : S) :
    timeScaling weight hweight hnonzero (point, 0) = (point, 0) := by
  simp only [timeScaling_apply, zero_mul]

theorem timeScaling_differential_zero (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight)
    (hnonzero : ∀ point, weight point ≠ 0) (point : S)
    (vector : SurfaceTangent point × ℝ) :
    mfderiv model model (timeScaling weight hweight hnonzero) (point, 0) vector =
      (vector.1, weight point * vector.2) := by
  have hweightAt : MDifferentiableAt model 𝓘(ℝ, ℝ)
      (fun pair : S × ℝ => weight pair.1) (point, 0) :=
    (hweight.comp contMDiff_fst).contMDiffAt.mdifferentiableAt (by simp)
  have hproduct : HasMFDerivAt model 𝓘(ℝ, ℝ)
      (fun pair : S × ℝ => pair.2 * weight pair.1) (point, (0 : ℝ))
      (weight point • ContinuousLinearMap.snd ℝ (SurfaceTangent point) ℝ) := by
    simpa +instances only [Pi.mul_apply, Prod.snd, Prod.fst, zero_smul, zero_add] using!
      (hasMFDerivAt_snd (point, (0 : ℝ))).mul hweightAt.hasMFDerivAt
  have hvertical : mfderiv model 𝓘(ℝ, ℝ)
      (fun pair : S × ℝ => pair.2 * weight pair.1) (point, 0) =
      weight point • ContinuousLinearMap.snd ℝ (SurfaceTangent point) ℝ := by
    exact hproduct.mfderiv
  change mfderiv model model (fun pair : S × ℝ => (pair.1, pair.2 * weight pair.1))
    (point, 0) vector = _
  rw [mfderiv_prodMk mdifferentiableAt_fst hproduct.mdifferentiableAt,
    mfderiv_fst, hvertical]
  rfl

def seamNormalizedInclusion (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0)
    {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    (S × Icc left right) → S × ℝ := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let initial : S → ℝ := fun point => lapse (point, 0)
  have hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial :=
    hlapse.comp (contMDiff_id.prodMk contMDiff_const)
  exact timeScaling (fun point => (initial point)⁻¹)
    (hinitial.inv₀ (fun point => hpositive (point, 0)))
    (fun point => inv_ne_zero (hpositive (point, 0))) ∘ rechartedInclusion

theorem seamNormalizedInclusion_apply (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0)
    {left right : ℝ} [Fact (left < right)] (point : S × Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    seamNormalizedInclusion lapse hlapse hpositive point =
      (point.1, point.2.val * (lapse (point.1, 0))⁻¹) := rfl

theorem seamNormalizedInclusion_smooth (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0)
    {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    ContMDiff (𝓡∂ 3) model ∞ (seamNormalizedInclusion lapse hlapse hpositive
      (left := left) (right := right)) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let initial : S → ℝ := fun point => lapse (point, 0)
  have hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial :=
    hlapse.comp (contMDiff_id.prodMk contMDiff_const)
  exact (timeScaling (fun point => (initial point)⁻¹)
    (hinitial.inv₀ (fun point => hpositive (point, 0)))
    (fun point => inv_ne_zero (hpositive (point, 0)))).contMDiff.comp rechartedInclusion_smooth

theorem seamNormalizedInclusion_differential_injective (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0)
    {left right : ℝ} [Fact (left < right)] (point : S × Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    Function.Injective (mfderiv (𝓡∂ 3) model
      (seamNormalizedInclusion lapse hlapse hpositive) point) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let initial : S → ℝ := fun point => lapse (point, 0)
  have hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial :=
    hlapse.comp (contMDiff_id.prodMk contMDiff_const)
  let scaling := timeScaling (fun point => (initial point)⁻¹)
    (hinitial.inv₀ (fun point => hpositive (point, 0)))
    (fun point => inv_ne_zero (hpositive (point, 0)))
  change Function.Injective (mfderiv (𝓡∂ 3) model (scaling ∘ rechartedInclusion) point)
  rw [mfderiv_comp point (scaling.contMDiffAt.mdifferentiableAt (by simp))
    (rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  exact (scaling.isInvertible_mfderiv (by simp)).injective.comp
    (rechartedInclusion_differential_injective point)

end

end JSPPenrose.ProductCollar
