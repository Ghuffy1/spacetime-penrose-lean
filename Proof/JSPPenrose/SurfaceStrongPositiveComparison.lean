import JSPPenrose.SurfaceSmoothMinorant
import JSPPenrose.SurfaceStrongMaximum

/-!
Order comparison transfers the actual classical strong minimum principle
from smooth inputs to every continuous nonnegative nonzero input.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceDriftOperator_zero (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (field : SurfaceVectorField S) (point : S) :
    surface.surfaceDriftOperator data potential field (0 : S → ℝ) point = 0 := by
  have hgradient : surface.surfaceGradient data (0 : S → ℝ) = 0 := by
    funext other
    apply (surface.surfaceGradient_eq_zero_iff data (0 : S → ℝ) other).mpr
    exact mvfderiv_const (0 : ℝ)
  have hlaplacian : surface.surfaceLaplacian data (0 : S → ℝ) point = 0 := by
    unfold surfaceLaplacian surfaceDivergence
    rw [hgradient, (surface.surfaceConnection data).zero]
    simp
  unfold surfaceDriftOperator
  rw [hlaplacian, hgradient]
  simp

variable [T2Space M] [T2Space S] [CompactSpace S] [PreconnectedSpace S]

omit [T2Space M] in
theorem exists_strong_positive_comparison_threshold (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (hpotential : Continuous potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ threshold : ℝ, ∀ shift ≥ threshold,
      ∀ operator : C(S, ℝ) →L[ℝ] C(S, ℝ),
      (∀ first second : C(S, ℝ), (∀ point, first point ≤ second point) →
        ∀ point, operator first point ≤ operator second point) →
      (∀ source : C(S, ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ source →
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (operator source) ∧
          ∀ point, surface.surfaceDriftOperator data potential field (operator source) point +
            shift * operator source point = source point) →
      ∀ source : C(S, ℝ), (∀ point, 0 ≤ source point) → source ≠ 0 →
        ∀ point, 0 < operator source point := by
  obtain ⟨threshold, hthreshold⟩ :=
    surface.exists_shifted_surface_strong_maximum_threshold data potential hpotential field hfield
  refine ⟨threshold, ?_⟩
  intro shift hshift operator hmonotone hregularity source hnonnegative hnonzero
  apply SurfaceCalculus.positive_on_continuous_inputs_of_positive_on_smooth
    operator hmonotone ?_ source hnonnegative hnonzero
  intro smoothSource hsmoothSource hsmoothNonnegative hsmoothNonzero
  obtain ⟨hsmoothSolution, hequation⟩ := hregularity smoothSource hsmoothSource
  have hsolutionNonnegative : ∀ point, 0 ≤ operator smoothSource point := by
    intro point
    have horder := hmonotone 0 smoothSource hsmoothNonnegative point
    simpa only [map_zero, ContinuousMap.zero_apply] using horder
  have hsolutionNonzero : ∃ point, operator smoothSource point ≠ 0 := by
    by_contra! hzero
    have hzeroFunction : (operator smoothSource : S → ℝ) = 0 := funext hzero
    apply hsmoothNonzero
    ext point
    have hpoint := hequation point
    simp only [hzeroFunction, surface.surfaceDriftOperator_zero data potential field, Pi.zero_apply,
      mul_zero, add_zero] at hpoint
    exact hpoint.symm
  apply hthreshold shift hshift (operator smoothSource) hsmoothSolution hsolutionNonnegative
    (fun point => ?_) hsolutionNonzero
  rw [hequation]
  exact hsmoothNonnegative point

end

end JSPPenrose.EmbeddedSurface
