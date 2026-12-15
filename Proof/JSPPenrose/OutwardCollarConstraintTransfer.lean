import JSPPenrose.ScaledProductCollarCoordinates
import JSPPenrose.CommonCollarOriginalConstraints
import JSPPenrose.ParametricCompactConstraints

/-!
The normalized constructed collar has the same constraint densities as
its native collar at the corresponding point. An actual scaled local
diffeomorphism supplies the coordinate comparison.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]
  {left right nativeLeft nativeRight : ℝ} [Fact (left < right)] [Fact (nativeLeft < nativeRight)]

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient correction : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hcorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ correction)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0)

omit [T2Space M] [T2Space S] in
theorem outward_constraint_densities
    (hcontained : ∀ point : S × Icc left right,
      NormalCollarData.timeFirstInclusion point ∈
        (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight)
          (fun point => -(lapse (point, 0))⁻¹)
          (((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀
            (fun point => hpositive (point, 0))).neg)
          (fun point => neg_ne_zero.mpr (inv_ne_zero (hpositive (point, 0))))).source)
    (point : S × Icc left right) (hleft : left < point.2.val) (hright : point.2.val < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc nativeLeft nativeRight) := compactHalfSpace_isManifold
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    let weight := fun point => -(lapse (point, 0))⁻¹
    let weightSmooth := (((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀
      (fun point => hpositive (point, 0))).neg)
    let weightNonzero := fun point => neg_ne_zero.mpr (inv_ne_zero (hpositive (point, 0)))
    let collar := scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight)
      weight weightSmooth weightNonzero
    let native := compactInitialData (left := nativeLeft) (right := nativeRight) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    let actual := outwardCompactInitialData (left := left) (right := right) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    actual.intrinsicEnergyDensity point =
        native.intrinsicEnergyDensity (NormalCollarData.compactMap collar point) ∧
      actual.intrinsicMomentumNormSq point =
        native.intrinsicMomentumNormSq (NormalCollarData.compactMap collar point) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc nativeLeft nativeRight) := compactHalfSpace_isManifold
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let weight : S → ℝ := fun point => -(lapse (point, 0))⁻¹
  have hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight :=
    (((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀
      (fun point => hpositive (point, 0))).neg)
  have hweightNonzero : ∀ point, weight point ≠ 0 :=
    fun point => neg_ne_zero.mpr (inv_ne_zero (hpositive (point, 0)))
  let collar := scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hweightNonzero
  let native := compactInitialData (left := nativeLeft) (right := nativeRight) surface data
    lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
  let pulled := NormalCollarData.compactInitialData native collar
    (scaledProductCollar_smooth _ _ _) (scaledProductCollar_inverse_smooth _ _ _) hcontained
  let actual := outwardCompactInitialData (left := left) (right := right) surface data
    lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
  let chart := interiorChart (left := left) (right := right) point.1
  let coordinate := chart.chart point
  have hsource : point ∈ chart.chart.source := by
    rw [interiorChart_source]
    exact ⟨mem_chart_source SurfacePoint point.1, hleft, hright⟩
  have htarget : coordinate ∈ chart.chart.target := chart.chart.map_source hsource
  have hfields : (chart.metricInCoordinates actual =ᶠ[𝓝 coordinate] chart.metricInCoordinates pulled) ∧
      (chart.tensorInCoordinates actual =ᶠ[𝓝 coordinate] chart.tensorInCoordinates pulled) := by
    have hboth : ∀ᶠ other in 𝓝 coordinate,
        chart.metricInCoordinates actual other = chart.metricInCoordinates pulled other ∧
        chart.tensorInCoordinates actual other = chart.tensorInCoordinates pulled other := by
      filter_upwards [] with other
      have h := scaledProductCollar_metric_tensor_fields surface data lapse factor coefficient correction field
        hlapse hfactor hcoefficient hcorrection hfield hpositive hcontained point.1 other
      exact ⟨h.1.symm, h.2.symm⟩
    exact ⟨hboth.mono (fun _ h => h.1), hboth.mono (fun _ h => h.2)⟩
  have hactual := chart.constraint_densities_of_germs actual htarget hfields.1 hfields.2
  have hpulled := chart.constraint_densities_of_germs pulled htarget
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  rw [chart.chart.left_inv hsource] at hactual hpulled
  have hnative := NormalCollarData.compact_original_constraint_densities native collar
    (scaledProductCollar_smooth _ _ _) (scaledProductCollar_inverse_smooth _ _ _) hcontained point hleft hright
  exact ⟨(hactual.2.1.trans hpulled.2.1.symm).trans hnative.1,
    (hactual.2.2.2.1.trans hpulled.2.2.2.1.symm).trans hnative.2⟩

omit [T2Space M] [T2Space S] in
theorem outward_zero_constraint_densities [Nonempty S] (hleft : left < 0) (hright : 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    ∃ radius : ℝ, ∃ hradius : 0 < radius,
      letI : Fact (-radius < radius) := ⟨by linarith⟩
      letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (-radius) radius) := compactHalfSpaceAtlas
      letI : IsManifold (𝓡∂ 3) ∞ (S × Icc (-radius) radius) := compactHalfSpace_isManifold
      let native := compactInitialData (left := -radius) (right := radius) surface data
        lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
      let actual := outwardCompactInitialData (left := left) (right := right) surface data
        lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
      ∀ point : S,
        actual.intrinsicEnergyDensity (point, ⟨0, hleft.le, hright.le⟩) =
            native.intrinsicEnergyDensity (point, ⟨0, by constructor <;> linarith⟩) ∧
          actual.intrinsicMomentumNormSq (point, ⟨0, hleft.le, hright.le⟩) =
            native.intrinsicMomentumNormSq (point, ⟨0, by constructor <;> linarith⟩) := by
  classical
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let weight : S → ℝ := fun point => -(lapse (point, 0))⁻¹
  have hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight :=
    (((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀
      (fun point => hpositive (point, 0))).neg)
  have hweightNonzero : ∀ point, weight point ≠ 0 :=
    fun point => neg_ne_zero.mpr (inv_ne_zero (hpositive (point, 0)))
  obtain ⟨radius, hradius, hcontained⟩ := exists_scaledProductCollar_container weight hweight hweightNonzero
    left right (Fact.out : left < right)
  refine ⟨radius, hradius, ?_⟩
  let : Fact (-radius < radius) := ⟨by linarith⟩
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc (-radius) radius) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc (-radius) radius) := compactHalfSpace_isManifold
  dsimp only
  intro point
  have h := outward_constraint_densities (nativeLeft := -radius) (nativeRight := radius)
    surface data lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    hcontained (point, ⟨0, hleft.le, hright.le⟩) hleft hright
  have hvalue : NormalCollarData.compactMap
      (scaledProductCollar (nativeLeft := -radius) (nativeRight := radius) weight hweight hweightNonzero)
      (point, ⟨0, hleft.le, hright.le⟩) = (point, ⟨0, by constructor <;> linarith⟩) := by
    change (point, projIcc (-radius) radius (by linarith) (0 * weight point)) = _
    rw [zero_mul, projIcc_of_mem (by linarith) (by constructor <;> linarith)]
  dsimp only at h
  erw [hvalue] at h
  exact h

end

end JSPPenrose.ProductCollar
