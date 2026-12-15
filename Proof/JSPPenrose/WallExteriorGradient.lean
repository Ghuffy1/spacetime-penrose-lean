module

public import JSPPenrose.WallExteriorEnd
public import JSPPenrose.MetricGradient
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The actual inclusion of the retained three-manifold sends metric
gradients and their normalized unit vectors to the ambient gradients.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Bundle ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

theorem inclusion_differential_surjective :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ point : Retained function,
      Function.Surjective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let linear := (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point).toLinearMap
  have hdimension : Module.finrank ℝ (SpatialTangent point) =
      Module.finrank ℝ (SpatialTangent point.val) := by
    simp only [SpatialTangent, TangentSpace]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimension).mp
    (inclusion_differential_injective function hsmooth hinterior hregular point)

theorem scalarDerivative_pullback (scalar : M → ℝ)
    (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function) (vector : SpatialTangent point),
      mvfderiv (I := 𝓡∂ 3) (scalar ∘ (Subtype.val : Retained function → M)) point vector =
        mvfderiv (I := 𝓡∂ 3) scalar point.val
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point vector) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point vector
  exact mvfderiv_comp_apply point (hscalar.mdifferentiableAt (by simp))
    ((inclusion_smooth function hsmooth hinterior hregular).mdifferentiableAt (by simp)) vector

theorem gradient_pushforward (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ point : Retained function,
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point
      ((restrictedData function hsmooth hinterior hregular data hcompact).gradient
        (scalar ∘ (Subtype.val : Retained function → M)) point) =
      data.gradient scalar point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let inclusionDerivative := mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point
  let difference := inclusionDerivative
    (actual.gradient (scalar ∘ (Subtype.val : Retained function → M)) point) -
      data.gradient scalar point.val
  have hpairing (vector : SpatialTangent point.val) :
      data.metric.inner point.val difference vector = 0 := by
    obtain ⟨original, rfl⟩ := inclusion_differential_surjective function hsmooth hinterior hregular point vector
    change data.metric.inner point.val
      (inclusionDerivative (actual.gradient (scalar ∘ (Subtype.val : Retained function → M)) point) -
        data.gradient scalar point.val) (inclusionDerivative original) = 0
    rw [map_sub, sub_apply, data.gradient_pairing]
    change actual.metric.inner point
        (actual.gradient (scalar ∘ (Subtype.val : Retained function → M)) point) original -
      mvfderiv (I := 𝓡∂ 3) scalar point.val (inclusionDerivative original) = 0
    rw [actual.gradient_pairing, scalarDerivative_pullback function hsmooth hinterior hregular scalar hscalar,
      sub_self]
  have hzero : difference = 0 := by
    by_contra hnonzero
    exact (data.metric.pos point.val difference hnonzero).ne' (hpairing difference)
  exact sub_eq_zero.mp hzero

theorem gradientNorm_pullback (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ point : Retained function,
    (restrictedData function hsmooth hinterior hregular data hcompact).tangentNorm point
        ((restrictedData function hsmooth hinterior hregular data hcompact).gradient
          (scalar ∘ (Subtype.val : Retained function → M)) point) =
      data.tangentNorm point.val (data.gradient scalar point.val) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  have hgradient := gradient_pushforward function hsmooth hinterior hregular data hcompact scalar hscalar point
  change Real.sqrt (data.metric.inner point.val
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point
      ((restrictedData function hsmooth hinterior hregular data hcompact).gradient
        (scalar ∘ (Subtype.val : Retained function → M)) point))
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point
      ((restrictedData function hsmooth hinterior hregular data hcompact).gradient
        (scalar ∘ (Subtype.val : Retained function → M)) point))) = _
  simpa only [hgradient, SmoothInitialData.tangentNorm]

theorem unitGradient_pushforward (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ point : Retained function,
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point
      ((restrictedData function hsmooth hinterior hregular data hcompact).unitGradient
        (scalar ∘ (Subtype.val : Retained function → M)) point) =
      data.unitGradient scalar point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  change mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point
    (((restrictedData function hsmooth hinterior hregular data hcompact).tangentNorm point
      ((restrictedData function hsmooth hinterior hregular data hcompact).gradient
        (scalar ∘ (Subtype.val : Retained function → M)) point))⁻¹ •
      (restrictedData function hsmooth hinterior hregular data hcompact).gradient
        (scalar ∘ (Subtype.val : Retained function → M)) point) = _
  rw [map_smul, gradient_pushforward function hsmooth hinterior hregular data hcompact scalar hscalar,
    gradientNorm_pullback function hsmooth hinterior hregular data hcompact scalar hscalar]
  rfl

theorem scalarDerivative_pullback_nonzero (scalar : M → ℝ)
    (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ point : Retained function, mvfderiv (I := 𝓡∂ 3) scalar point.val ≠ 0 →
    mvfderiv (I := 𝓡∂ 3) (scalar ∘ (Subtype.val : Retained function → M)) point ≠ 0 := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point hnonzero
  intro hzero
  apply hnonzero
  ext vector
  obtain ⟨original, rfl⟩ := inclusion_differential_surjective function hsmooth hinterior hregular point vector
  have hvalue := scalarDerivative_pullback function hsmooth hinterior hregular scalar hscalar point original
  rw [hzero, zero_apply] at hvalue
  exact hvalue.symm

end

end JSPPenrose.WallExterior
