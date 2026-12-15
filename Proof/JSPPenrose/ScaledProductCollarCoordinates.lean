import JSPPenrose.ScaledProductCollarMap
import JSPPenrose.OutwardCollarCoordinateMetric
import JSPPenrose.LocalConstraintDensities

/-!
The actual pullback through the scaled product collar has exactly the
outward-normalized native metric and tensor fields in each common chart.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]
  {left right nativeLeft nativeRight : ℝ} [Fact (left < right)] [Fact (nativeLeft < nativeRight)]

omit [T2Space M] [T2Space S] in
theorem scaledProductCollar_metric_tensor_fields
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient correction : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hcorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ correction)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    (hcontained : ∀ point : S × Icc left right,
      NormalCollarData.timeFirstInclusion point ∈
        (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight)
          (fun point => -(lapse (point, 0))⁻¹)
          (((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀
            (fun point => hpositive (point, 0))).neg)
          (fun point => neg_ne_zero.mpr (inv_ne_zero (hpositive (point, 0))))).source)
    (center : S) (coordinate : SpatialPoint) :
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
    let pulled := NormalCollarData.compactInitialData native collar
      (scaledProductCollar_smooth _ _ _) (scaledProductCollar_inverse_smooth _ _ _) hcontained
    let actual := outwardCompactInitialData (left := left) (right := right) surface data
      lapse factor coefficient correction field hlapse hfactor hcoefficient hcorrection hfield hpositive
    (interiorChart (left := left) (right := right) center).metricInCoordinates pulled coordinate =
        (interiorChart center).metricInCoordinates actual coordinate ∧
      (interiorChart center).tensorInCoordinates pulled coordinate =
        (interiorChart center).tensorInCoordinates actual coordinate := by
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
  let collar := scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight)
    weight hweight hweightNonzero
  let map := NormalCollarData.compactMap (left := left) (right := right) collar
  let composite := rechartedInclusion (left := nativeLeft) (right := nativeRight) ∘ map
  let direct := outwardCompactInclusion (left := left) (right := right) lapse hlapse hpositive
  have hmapSmooth := NormalCollarData.compactMap_smooth collar
    (scaledProductCollar_smooth _ _ _) hcontained
  have hequal : composite = direct := by
    funext point
    exact scaledProductCollar_recharted weight hweight hweightNonzero
      (NormalCollarData.timeFirstInclusion point) (hcontained point)
  let chart := interiorChart (left := left) (right := right) center
  let point := chart.chart.symm coordinate
  have hderivative : mfderiv (𝓡∂ 3) model composite point =
      (mfderiv (𝓡∂ 3) model rechartedInclusion (map point)).comp
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point) :=
    mfderiv_comp point (rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))
      (hmapSmooth.contMDiffAt.mdifferentiableAt (by simp))
  have hvalue : composite point = direct point := congrFun hequal point
  have hderivativeEqual : mfderiv (𝓡∂ 3) model composite point = mfderiv (𝓡∂ 3) model direct point := by
    rw [hequal]
  have hvector (index : SpatialIndex) :
      mfderiv (𝓡∂ 3) model rechartedInclusion (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point (chart.inverseDifferential coordinate (spatialDirection index))) =
      mfderiv (𝓡∂ 3) model direct point (chart.inverseDifferential coordinate (spatialDirection index)) := by
    change ((mfderiv (𝓡∂ 3) model rechartedInclusion (map point)).comp
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point)) (chart.inverseDifferential coordinate (spatialDirection index)) = _
    rw [← hderivative, hderivativeEqual]
    rfl
  constructor
  · ext row column
    change metricForm surface data lapse factor (composite point)
      (mfderiv (𝓡∂ 3) model rechartedInclusion (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point (chart.inverseDifferential coordinate (spatialDirection row))))
      (mfderiv (𝓡∂ 3) model rechartedInclusion (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point (chart.inverseDifferential coordinate (spatialDirection column)))) =
      metricForm surface data lapse factor (direct point)
        (mfderiv (𝓡∂ 3) model direct point (chart.inverseDifferential coordinate (spatialDirection row)))
        (mfderiv (𝓡∂ 3) model direct point (chart.inverseDifferential coordinate (spatialDirection column)))
    rw [hvector row, hvector column, hvalue]
  · ext row column
    change tensorForm surface data lapse factor coefficient correction field (composite point)
      (mfderiv (𝓡∂ 3) model rechartedInclusion (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point (chart.inverseDifferential coordinate (spatialDirection row))))
      (mfderiv (𝓡∂ 3) model rechartedInclusion (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point (chart.inverseDifferential coordinate (spatialDirection column)))) =
      tensorForm surface data lapse factor coefficient correction field (direct point)
        (mfderiv (𝓡∂ 3) model direct point (chart.inverseDifferential coordinate (spatialDirection row)))
        (mfderiv (𝓡∂ 3) model direct point (chart.inverseDifferential coordinate (spatialDirection column)))
    rw [hvector row, hvector column, hvalue]

end

end JSPPenrose.ProductCollar
