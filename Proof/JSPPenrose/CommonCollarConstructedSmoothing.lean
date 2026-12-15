import JSPPenrose.CommonCollarLocalSmoothing
import JSPPenrose.CommonCollarSeamConditions
import JSPPenrose.CommonCollarOriginalConstraints

/-!
The actual original normal-collar pullback and the signed constructed
collar satisfy the hypotheses of the intrinsic smoothing theorem. The
input strict constraint at the normalized constructed zero leaf remains
explicit until pullback covariance from its native profile is supplied.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped Matrix.Norms.Elementwise

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [Nonempty S] {left right : ℝ} [Fact (left < right)]

omit [T2Space M] in
theorem exists_strict_common_collar_smoothing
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
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let original := compactInitialData data collar hforward hbackward hcontained
    let joined := (ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
      hlapse hfactor
      hcoefficient hcorrection hfield (fun point => (hpositive point).ne')).affineSecondFundamental (-sign.factor) 0
    (∀ point : S, supply ≤ joined.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) -
        Real.sqrt (joined.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩))) →
    ∃ radius transitionLeft transitionRight threshold : ℝ,
      0 < radius ∧ left < -radius ∧ radius < right ∧ radius < cap ∧
      1 / 2 < transitionLeft ∧ transitionLeft < transitionRight ∧ transitionRight < 1 ∧ 0 < threshold ∧
      ∀ scale, threshold ≤ scale → ∀ point : S × Icc left right,
        compactTime point ∈ Icc (-radius) radius →
          let actual := original.fullExactSmoothedData joined compactTime compactTime_smooth
            (radius / 3) (2 * radius / 3) transitionLeft transitionRight scale
          (supply / 2) / 4 < actual.intrinsicEnergyDensity point - Real.sqrt (actual.intrinsicMomentumNormSq point) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let original := compactInitialData data collar hforward hbackward hcontained
  let constructed := ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield (fun point => (hpositive point).ne')
  let joined := constructed.affineSecondFundamental (-sign.factor) 0
  dsimp only
  intro hjoinedStrict
  have hfirst := compact_original_strict_at_zero collar hforward hbackward hcontained hzero
    hleft hright supply horiginalStrict
  have hconditions (center : S) (coordinate : SurfacePoint)
      (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :=
    common_strict_seam_conditions normal sign collar hforward hbackward hcontained hzero hvelocity
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
      hfactorZero hcoefficientZero hfieldZero hevolution htrapped
      hleft hright center coordinate hcoordinate
  apply exists_common_collar_local_smoothing hleft hright supply hs hcap original joined hfirst hjoinedStrict
  · intro center coordinate hcoordinate
    exact (hconditions center coordinate hcoordinate).1
  · intro center coordinate hcoordinate index
    have hrow := compact_metric_normal_row normal collar hforward hbackward hcontained hzero hvelocity
      hleft hright center ((chartAt SurfacePoint center).symm coordinate)
      ((chartAt SurfacePoint center).map_target hcoordinate) index
    rwa [(chartAt SurfacePoint center).right_inv hcoordinate] at hrow
  · intro center coordinate hcoordinate index
    exact ((hconditions center coordinate hcoordinate).2.1 index).symm
  · intro center coordinate hcoordinate
    let chart := ProductCollar.interiorChart (left := left) (right := right) center
    let location := CollarCoordinates.leafInclusion 0 coordinate
    have htarget : location ∈ chart.chart.target := by
      rw [ProductCollar.interiorChart_target]
      simpa only [location, CollarCoordinates.leafInclusion, zero_smul, add_zero, mem_ofPred_eq,
        BoundaryModel.projection_inclusion, BoundaryModel.inclusion_zero] using
        And.intro hcoordinate (And.intro hleft hright)
    have hmatrix := CollarCoordinates.tensorPartialDerivative_sub_at
      (chart.metricInCoordinates joined) (chart.metricInCoordinates original) location
      ((chart.metricInCoordinates_contDiffAt joined htarget).differentiableAt (by simp))
      ((chart.metricInCoordinates_contDiffAt original htarget).differentiableAt (by simp)) 0
    have hgain := (hconditions center coordinate hcoordinate).2.2
    change 0 < CollarCoordinates.fullNormalTrace (chart.metricInCoordinates original location)
      (tensorPartialDerivative 0 (fun other => chart.metricInCoordinates joined other -
        chart.metricInCoordinates original other) location) at hgain
    rwa [hmatrix] at hgain

end

end JSPPenrose.NormalCollarData
