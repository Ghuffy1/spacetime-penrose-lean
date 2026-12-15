import JSPPenrose.CollarConstructedMetric
import JSPPenrose.CompactCollarInitialData

/-!
The concrete profile fields define actual smooth initial data on the compact
three-dimensional collar with the campaign's half-space atlas.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance collarUnitInterval : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

def constructedCompactCollarInitialData (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) (hscale : 0 < scale) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpace_isManifold
    SmoothInitialData (S × Set.Icc (0 : ℝ) 1) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpace_isManifold
  exact ProductCollar.compactInitialData surface data
    (collarLapse first second scale) (collarFactor first second initial terminal length scale)
    (collarCoefficient initial terminal length) (collarCorrection terminal height length regularizer)
    (collarDrift field)
    (collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive)
    (collarFactor_joint_smooth first second initial terminal length scale hfirst hsecond hinitial
      hfirstPositive hsecondPositive)
    (collarCoefficient_joint_smooth initial terminal length hinitial)
    (collarCorrection_joint_smooth terminal height length regularizer hterminal hregularizer)
    (collarDrift_joint_smooth field hfield)
    (fun point => (collarLapse_positive first second scale hscale point).ne')

theorem constructedCompactCollarInitialData_metric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) (hscale : 0 < scale)
    (point : S × Set.Icc (0 : ℝ) 1) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpace_isManifold
    ∀ left right : SpatialTangent point,
      (constructedCompactCollarInitialData surface data field first second initial
        terminal height length regularizer scale hfield hfirst hsecond hinitial
        hfirstPositive hsecondPositive hterminal hregularizer hscale).metric.inner point left right =
      ProductCollar.metricForm surface data (collarLapse first second scale)
        (collarFactor first second initial terminal length scale) (ProductCollar.rechartedInclusion point)
        (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point left)
        (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point right) := by
  intro left right
  rfl

end

end JSPPenrose.EmbeddedSurface
