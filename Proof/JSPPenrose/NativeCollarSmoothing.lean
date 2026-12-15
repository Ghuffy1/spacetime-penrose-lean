import JSPPenrose.NativeCollarConstraintIndependence
import JSPPenrose.CommonCollarConstructedSmoothing

/-!
The strict native collar constraint supplies the normalized-side input
for the actual common-collar smoothing. The signed rescaling is carried
through both tensor slots and its intrinsic constraint densities.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [Nonempty S] {left right : ℝ} [Fact (left < right)]

theorem exists_native_strict_smoothing
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (lapse factor coefficient correction : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hcorrection : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ correction)
    (hfield : ContMDiff ProductCollar.model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, 0 < lapse point)
    (hfactorZero : ∀ point, factor (point, 0) = 0)
    (hcoefficientZero : ∀ point, coefficient (point, 0) = normal.seamInitialCoefficient sign point)
    (hfieldZero : ∀ point, field (point, 0) = normal.signedStabilityDrift sign point)
    (hevolution : ∀ point, HasDerivAt (fun time => factor (point, time))
      (-lapse (point, 0) * coefficient (point, 0)) 0)
    (htrapped : ∀ point, normal.nullExpansion sign point < 0)
    (hleft : left < 0) (hright : 0 < right)
    (supply : ℝ) (hs : 0 < supply) {cap : ℝ} (hcap : 0 < cap)
    (horiginalStrict : ∀ point, supply ≤ data.intrinsicEnergyDensity (surface.map point) -
        Real.sqrt (data.intrinsicMomentumNormSq (surface.map point))) :
    let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
    let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpaceAtlas
    let : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpace_isManifold
    let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let original := compactInitialData data collar hforward hbackward hcontained
    let native := ProductCollar.compactInitialData (left := (0 : ℝ)) (right := 1) surface data lapse factor
      coefficient correction field hlapse hfactor hcoefficient hcorrection hfield (fun point => (hpositive point).ne')
    let joined := (ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
      hlapse hfactor hcoefficient hcorrection hfield (fun point => (hpositive point).ne')).affineSecondFundamental (-sign.factor) 0
    (∀ point : S, supply ≤ native.intrinsicEnergyDensity (point, ⟨0, by norm_num⟩) -
        Real.sqrt (native.intrinsicMomentumNormSq (point, ⟨0, by norm_num⟩))) →
    ∃ radius transitionLeft transitionRight threshold : ℝ,
      0 < radius ∧ left < -radius ∧ radius < right ∧ radius < cap ∧
      1 / 2 < transitionLeft ∧ transitionLeft < transitionRight ∧ transitionRight < 1 ∧ 0 < threshold ∧
      ∀ scale, threshold ≤ scale → ∀ point : S × Icc left right,
        compactTime point ∈ Icc (-radius) radius →
          let actual := original.fullExactSmoothedData joined compactTime compactTime_smooth
            (radius / 3) (2 * radius / 3) transitionLeft transitionRight scale
          (supply / 2) / 4 < actual.intrinsicEnergyDensity point - Real.sqrt (actual.intrinsicMomentumNormSq point) := by
  let : T2Space S := surface.smoothEmbedding.isEmbedding.t2Space
  let : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (0 : ℝ) 1) := ProductCollar.compactHalfSpace_isManifold
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  dsimp only
  intro hnative
  apply exists_strict_common_collar_smoothing normal sign collar hforward hbackward hcontained hzero hvelocity
    lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    hfactorZero hcoefficientZero hfieldZero hevolution htrapped hleft hright supply hs hcap horiginalStrict
  exact ProductCollar.outward_signed_zero_strictDEC surface data sign lapse
    factor coefficient correction field
    hlapse hfactor
    hcoefficient hcorrection hfield (fun point => (hpositive point).ne')
    left right (Fact.out : left < right) hleft hright supply hnative

end

end JSPPenrose.NormalCollarData
