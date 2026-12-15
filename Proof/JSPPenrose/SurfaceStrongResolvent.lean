import JSPPenrose.SurfaceDriftC0
import JSPPenrose.SurfaceDriftSmoothness
import JSPPenrose.SurfaceStrongPositiveComparison
import JSPPenrose.PositiveCompactEigenfunction

/-!
The actual compact continuous surface resolvent is strongly positive on
a connected compact surface. Smooth-input regularity and order comparison
are established for the same variational solution operator.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [PreconnectedSpace S]

local instance surfaceStrongResolventInstance0 : MeasurableSpace M := borel M
local instance surfaceStrongResolventInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceStrongResolventInstance2 : MeasurableSpace S := borel S
local instance surfaceStrongResolventInstance3 : BorelSpace S := ⟨rfl⟩

local instance surfaceStrongResolventFinite (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    IsFiniteMeasure (surface.inducedAreaMeasure data) :=
  ⟨surface.inducedAreaMeasure_univ_lt_top data⟩

theorem H1.exists_strong_positive_compact_surface_resolvent
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ threshold : ℝ, ∀ shift ≥ threshold,
      ∃ (resolvent : Lp ℝ 2 (surface.inducedAreaMeasure data) →L[ℝ] H1 surface data)
        (continuousResolvent : C(S, ℝ) →L[ℝ] C(S, ℝ)),
        IsCompactOperator resolvent ∧ IsCompactOperator continuousResolvent ∧
        (∀ source test, H1.shiftedDriftForm surface data potential hpotential.continuous field hfield shift
          (resolvent source) test = inner ℝ source (H1.valueMap surface data test)) ∧
        (∀ source value, (∀ test,
          H1.shiftedDriftForm surface data potential hpotential.continuous field hfield shift value test =
            inner ℝ source (H1.valueMap surface data test)) → value = resolvent source) ∧
        (∀ source : C(S, ℝ),
          (continuousResolvent source : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
            H1.valueMap surface data (resolvent
              (ContinuousMap.toLp 2 (surface.inducedAreaMeasure data) ℝ source))) ∧
        (∀ source : C(S, ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ source →
          ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (continuousResolvent source) ∧
            ∀ point, surface.surfaceDriftOperator data potential field (continuousResolvent source) point +
              shift * continuousResolvent source point = source point) ∧
        PositiveCompactOperator.StronglyPositive continuousResolvent := by
  obtain ⟨weakThreshold, hweakThreshold⟩ := H1.exists_positive_compact_continuous_drift_resolvent
    surface data potential hpotential.continuous field hfield
  obtain ⟨comparisonThreshold, hcomparisonThreshold⟩ :=
    surface.exists_strong_positive_comparison_threshold data potential hpotential.continuous field hfield
  refine ⟨max weakThreshold comparisonThreshold, ?_⟩
  intro shift hshift
  obtain ⟨resolvent, continuousResolvent, hcompact, hcompactContinuous,
    hequation, hunique, hrepresentative, _hnonnegative, hordered⟩ :=
    hweakThreshold shift ((le_max_left _ _).trans hshift)
  have hregularity (source : C(S, ℝ)) (hsource : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ source) :
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (continuousResolvent source) ∧
        ∀ point, surface.surfaceDriftOperator data potential field (continuousResolvent source) point +
          shift * continuousResolvent source point = source point :=
    H1.smooth_classical_of_continuous_drift_representative surface data potential hpotential field hfield
      shift (ContinuousMap.toLp 2 (surface.inducedAreaMeasure data) ℝ source) ⟨source, hsource⟩
      (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (surface.inducedAreaMeasure data) source)
      (resolvent (ContinuousMap.toLp 2 (surface.inducedAreaMeasure data) ℝ source))
      (continuousResolvent source) (hrepresentative source)
      (hequation (ContinuousMap.toLp 2 (surface.inducedAreaMeasure data) ℝ source))
  refine ⟨resolvent, continuousResolvent, hcompact, hcompactContinuous,
    hequation, hunique, hrepresentative, hregularity, ?_⟩
  exact hcomparisonThreshold shift ((le_max_right _ _).trans hshift)
    continuousResolvent hordered hregularity

end

end JSPPenrose.SurfaceEnergy
