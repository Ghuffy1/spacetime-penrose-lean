module

public import JSPPenrose.SurfaceArea
public import JSPPenrose.SurfaceChartDiffeomorph
public import JSPPenrose.BoundaryPushDifferential

/-!
Compact embedded surfaces described by their smooth inclusion and injective
differential. This formulation permits tangential contact with the ambient
boundary. The image construction transports the source atlas through the
ambient embedding.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold MeasureTheory Set Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure SmoothClosedSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  carrier : Set M
  [chartedSpace : ChartedSpace SurfacePoint carrier]
  [isManifold : IsManifold (𝓡 2) ∞ carrier]
  inclusion_smooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : carrier → M)
  differential_injective : ∀ point : carrier,
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : carrier → M) point)
  isCompact : IsCompact carrier

namespace SmoothClosedSurface

instance {surface : SmoothClosedSurface M} : ChartedSpace SurfacePoint surface.carrier :=
  surface.chartedSpace

instance {surface : SmoothClosedSurface M} : IsManifold (𝓡 2) ∞ surface.carrier :=
  surface.isManifold

instance {surface : SmoothClosedSurface M} : CompactSpace surface.carrier :=
  isCompact_iff_compactSpace.mp surface.isCompact

theorem inclusion_isEmbedding (surface : SmoothClosedSurface M) :
    IsEmbedding (Subtype.val : surface.carrier → M) := Topology.IsEmbedding.subtypeVal

theorem isClosed [T2Space M] (surface : SmoothClosedSurface M) : IsClosed surface.carrier :=
  surface.isCompact.isClosed

def area [T2Space M] (surface : SmoothClosedSurface M) (data : SmoothInitialData M) : ℝ≥0∞ :=
  data.surfaceAreaMeasure surface.carrier

theorem area_lt_top [T2Space M] (surface : SmoothClosedSurface M) (data : SmoothInitialData M) :
    surface.area data < ⊤ := by
  simpa only [area, Subtype.range_coe] using
    data.smooth_image_area_lt_top surface.inclusion_smooth

def realArea [T2Space M] (surface : SmoothClosedSurface M) (data : SmoothInitialData M) : ℝ :=
  (surface.area data).toReal

theorem realArea_nonneg [T2Space M] (surface : SmoothClosedSurface M)
    (data : SmoothInitialData M) : 0 ≤ surface.realArea data := ENNReal.toReal_nonneg

theorem ofReal_realArea [T2Space M] (surface : SmoothClosedSurface M) (data : SmoothInitialData M) :
    ENNReal.ofReal (surface.realArea data) = surface.area data :=
  ENNReal.ofReal_toReal (surface.area_lt_top data).ne

def image (surface : SmoothClosedSurface M) (map : M → M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hderivative : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point)) :
    SmoothClosedSurface M := by
  let equivalence := (hembedding.homeomorphImage surface.carrier).symm
  letI := SurfaceChartTransport.chartedSpace equivalence
  letI := SurfaceChartTransport.isManifold equivalence
  let changeCoordinates := SurfaceChartTransport.diffeomorph equivalence
  let inclusion := (map ∘ (Subtype.val : surface.carrier → M)) ∘ equivalence
  have hinclusion : inclusion = (Subtype.val : map '' surface.carrier → M) := by
    funext point
    exact congrArg Subtype.val ((hembedding.homeomorphImage surface.carrier).apply_symm_apply point)
  have hcomposition : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ inclusion :=
    (hsmooth.comp surface.inclusion_smooth).comp changeCoordinates.contMDiff
  have hinjective : ∀ point, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) inclusion point) := by
    intro point
    have hequivalence := changeCoordinates.mdifferentiable (by simp) point
    have hsource := surface.inclusion_smooth.mdifferentiable (by simp) (equivalence point)
    have hmap := hsmooth.mdifferentiable (by simp) (equivalence point).val
    change Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3)
      ((map ∘ (Subtype.val : surface.carrier → M)) ∘ equivalence) point)
    rw [mfderiv_comp point (hmap.comp _ hsource) hequivalence,
      mfderiv_comp (equivalence point) hmap hsource]
    exact (hderivative (equivalence point).val).comp
      ((surface.differential_injective (equivalence point)).comp
        (changeCoordinates.isInvertible_mfderiv (by simp)).injective)
  exact {
    carrier := map '' surface.carrier
    inclusion_smooth := by simpa only [hinclusion] using hcomposition
    differential_injective := by
      intro point
      rw [← hinclusion]
      exact hinjective point
    isCompact := surface.isCompact.image hsmooth.continuous
  }

theorem image_carrier (surface : SmoothClosedSurface M) (map : M → M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hderivative : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point)) :
    (surface.image map hsmooth hembedding hderivative).carrier = map '' surface.carrier := rfl

theorem image_area_le [T2Space M] (surface : SmoothClosedSurface M) (data : SmoothInitialData M)
    (map : M → M) (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hderivative : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    {constant : ℝ≥0} :
    letI : EMetricSpace M := data.metricEMetricSpace
    LipschitzOnWith constant map surface.carrier →
      (surface.image map hsmooth hembedding hderivative).area data ≤
        (constant : ℝ≥0∞) ^ 2 * surface.area data := by
  let : EMetricSpace M := data.metricEMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hlipschitz
  change GeometricMeasure.ofDimension 2 M (map '' surface.carrier) ≤
    (constant : ℝ≥0∞) ^ 2 * GeometricMeasure.ofDimension 2 M surface.carrier
  simpa only [ENNReal.rpow_natCast] using GeometricMeasure.lipschitzOn_image_le 2 hlipschitz

theorem image_realArea_le [T2Space M] (surface : SmoothClosedSurface M) (data : SmoothInitialData M)
    (map : M → M) (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hderivative : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    {constant : ℝ≥0} :
    letI : EMetricSpace M := data.metricEMetricSpace
    LipschitzOnWith constant map surface.carrier →
      (surface.image map hsmooth hembedding hderivative).realArea data ≤
        (constant : ℝ) ^ 2 * surface.realArea data := by
  let : EMetricSpace M := data.metricEMetricSpace
  intro hlipschitz
  have hbound := surface.image_area_le data map hsmooth hembedding hderivative hlipschitz
  have hfinite : surface.area data ≠ ⊤ := (surface.area_lt_top data).ne
  have hright : (constant : ℝ≥0∞) ^ 2 * surface.area data ≠ ⊤ := by finiteness
  have hreal := ENNReal.toReal_mono hright hbound
  simpa only [realArea, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] using hreal

end SmoothClosedSurface

namespace ClosedSurface

def toSmoothClosedSurface (surface : ClosedSurface M) : SmoothClosedSurface M where
  carrier := surface.carrier
  chartedSpace := surface.chartedSpace
  isManifold := surface.isManifold
  inclusion_smooth := surface.smoothEmbedding.contMDiff
  differential_injective := surface.smoothEmbedding.isImmersion.mfderiv_injective (by simp)
  isCompact := surface.isCompact

theorem toSmoothClosedSurface_carrier (surface : ClosedSurface M) :
    surface.toSmoothClosedSurface.carrier = surface.carrier := rfl

theorem toSmoothClosedSurface_area [T2Space M] (surface : ClosedSurface M)
    (data : SmoothInitialData M) : surface.toSmoothClosedSurface.area data = surface.area data := by
  rw [surface.area_eq]
  rfl

theorem toSmoothClosedSurface_realArea [T2Space M] (surface : ClosedSurface M)
    (data : SmoothInitialData M) : surface.toSmoothClosedSurface.realArea data = surface.realArea data :=
  congrArg ENNReal.toReal (surface.toSmoothClosedSurface_area data)

end ClosedSurface

end

end JSPPenrose
