import JSPPenrose.ParametricCoordinateConstraints
import JSPPenrose.ProductCollarMixedCoordinates
import JSPPenrose.ProfileConstraintDensities

/-!
The collar block metric and tensor have jointly smooth coordinate
constraint densities for a jointly smooth parameter-dependent factor.
The lapse, scalar tensor coefficients and mixed field remain fixed.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Matrix
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def factorFamilySlice (factor : ℝ → S × ℝ → ℝ) (parameter : ℝ) : S × ℝ → ℝ :=
  factor parameter

omit [IsManifold (𝓡 2) ∞ S] in
theorem factorFamilySlice_smooth (factor : ℝ → S × ℝ → ℝ)
    (hfactor : ContMDiff (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry factor))
    (parameter : ℝ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (factorFamilySlice factor parameter) :=
  hfactor.comp (contMDiff_const.prodMk contMDiff_id)

def familyMetricCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse : S × ℝ → ℝ) (factor : ℝ → S × ℝ → ℝ)
    (parameter : ℝ) : TensorField :=
  CollarCoordinates.blockMetric (scalarCoordinates center lapse)
    (leafMetricCoordinates surface data center (factor parameter))

def familyTensorCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse coefficient normalCorrection : S × ℝ → ℝ)
    (factor : ℝ → S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (parameter : ℝ) : TensorField :=
  CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
    (scalarCoordinates center normalCorrection) (mixedCoordinates surface data center field)
    (leafMetricCoordinates surface data center (factor parameter))

theorem factorFamilyCoordinates_contDiffAt (center : S) (factor : ℝ → S × ℝ → ℝ)
    (hfactor : ContMDiff (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry factor))
    {point : ℝ × SpatialPoint}
    (hcoordinate : BoundaryModel.projection point.2 ∈ (chartAt SurfacePoint center).target) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × SpatialPoint => scalarCoordinates center (factor pair.1) pair.2) point := by
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × SpatialPoint) (𝓘(ℝ, ℝ).prod model) ∞
      (fun pair : ℝ × SpatialPoint => (pair.1, coordinatePoint center pair.2)) point :=
    (contDiffAt_fst.contMDiffAt).prodMk ((coordinatePoint_smoothAt center hcoordinate).comp point contDiffAt_snd.contMDiffAt)
  exact (hfactor.contMDiffAt.comp point hmap).contDiffAt

private theorem blockTensor_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {normal : E → ℝ} {mixed : E → Fin 2 → ℝ} {leaf : E → CollarCoordinates.LeafMatrix} {point : E}
    (hnormal : ContDiffAt ℝ ∞ normal point)
    (hmixed : ∀ index, ContDiffAt ℝ ∞ (fun other => mixed other index) point)
    (hleaf : ContDiffAt ℝ ∞ leaf point) :
    ContDiffAt ℝ ∞ (fun other => CollarCoordinates.blockTensor (normal other) (mixed other) (leaf other)) point := by
  apply contDiffAt_pi.mpr
  intro first
  apply contDiffAt_pi.mpr
  intro second
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun second => ?_) second
    · exact hnormal
    · exact hmixed second
  · refine Fin.cases ?_ (fun second => ?_) second
    · exact hmixed first
    · exact (SurfaceCalculus.entryMap first second).contDiff.contDiffAt.comp point hleaf

theorem familyCoordinateFields_contDiffAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse coefficient normalCorrection : S × ℝ → ℝ)
    (factor : ℝ → S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormal : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfactor : ContMDiff (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry factor))
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    {point : ℝ × SpatialPoint}
    (hcoordinate : BoundaryModel.projection point.2 ∈ (chartAt SurfacePoint center).target) :
    ContDiffAt ℝ ∞ (Function.uncurry (familyMetricCoordinates surface data center lapse factor)) point ∧
      ContDiffAt ℝ ∞ (Function.uncurry
        (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field)) point := by
  have hη := (scalarCoordinates_contDiffAt center hlapse hcoordinate).comp point contDiffAt_snd
  have ha := (scalarCoordinates_contDiffAt center hcoefficient hcoordinate).comp point contDiffAt_snd
  have hb := (scalarCoordinates_contDiffAt center hnormal hcoordinate).comp point contDiffAt_snd
  have hf := factorFamilyCoordinates_contDiffAt center factor hfactor hcoordinate
  have hq := (surface.surfaceChartMetric_contDiffAt data center hcoordinate).comp point
    (BoundaryModel.projection.contDiff.contDiffAt.comp point contDiffAt_snd)
  have hleaf : ContDiffAt ℝ ∞
      (fun pair : ℝ × SpatialPoint => leafMetricCoordinates surface data center (factor pair.1) pair.2) point :=
    ((contDiffAt_const.mul hf).exp).smul hq
  have hβ := (mixedCoordinates_contDiffAt surface data center hfield hcoordinate).comp point contDiffAt_snd
  have hβentry (index : Fin 2) := (ContinuousLinearMap.proj index : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp point hβ
  constructor
  · exact blockTensor_contDiffAt (hη.pow 2) (fun _ => contDiffAt_const) hleaf
  · exact blockTensor_contDiffAt (((hη.pow 2).mul ha).add (hη.mul hb))
      (fun index => hη.mul (hβentry index)) (ha.smul hleaf)

theorem familyMetricCoordinates_det_pos (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse : S × ℝ → ℝ) (factor : ℝ → S × ℝ → ℝ)
    (hpositive : ∀ point, lapse point ≠ 0) (parameter : ℝ) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    0 < (familyMetricCoordinates surface data center lapse factor parameter coordinate).det := by
  apply CollarCoordinates.blockMetric_det_pos _ _ _ (hpositive (coordinatePoint center coordinate))
  change 0 < (Real.exp (2 * scalarCoordinates center (factor parameter) coordinate) •
    surface.surfaceChartMetric data center (BoundaryModel.projection coordinate)).det
  rw [Matrix.det_smul]
  exact mul_pos (pow_pos (Real.exp_pos _) _) (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos

theorem familyCoordinateConstraints_continuousAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse coefficient normalCorrection : S × ℝ → ℝ)
    (factor : ℝ → S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormal : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfactor : ContMDiff (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry factor))
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    {point : ℝ × SpatialPoint}
    (hcoordinate : BoundaryModel.projection point.2 ∈ (chartAt SurfacePoint center).target) :
    ContinuousAt (fun pair : ℝ × SpatialPoint =>
      energyDensity (familyMetricCoordinates surface data center lapse factor pair.1)
        (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field pair.1)
        pair.2) point ∧
      ContinuousAt (fun pair : ℝ × SpatialPoint =>
        momentumNormSq (familyMetricCoordinates surface data center lapse factor pair.1)
          (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field pair.1)
          pair.2) point := by
  obtain ⟨hmetric, htensor⟩ := familyCoordinateFields_contDiffAt surface data center lapse coefficient
    normalCorrection factor field hlapse hcoefficient hnormal hfactor hfield hcoordinate
  have hdet := (familyMetricCoordinates_det_pos surface data center lapse factor hpositive point.1 hcoordinate).ne'
  exact ⟨(ParametricConstraints.energyDensity_contDiffAt hmetric htensor hdet).continuousAt,
    (ParametricConstraints.momentumNormSq_contDiffAt hmetric htensor hdet).continuousAt⟩

end

end JSPPenrose.ProductCollar
