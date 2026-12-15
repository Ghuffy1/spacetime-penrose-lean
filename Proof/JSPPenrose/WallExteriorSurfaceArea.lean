module

public import JSPPenrose.WallExteriorEnd
public import JSPPenrose.WallExteriorPullback
public import JSPPenrose.InteriorSmoothEmbedding
public import JSPPenrose.SurfaceChartDiffeomorph

/-!
Embedded cut surfaces in the retained exterior give actual embedded
surfaces in the original ambient manifold. Their induced metrics,
tensors and areas agree for the pulled-back initial data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped Classical ContDiff ENNReal Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def ambientSurface (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    EmbeddedSurface (Retained function) S)
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y, 0 < function (surface.map y).val) : EmbeddedSurface M S := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  refine { map := Subtype.val ∘ surface.map, smoothEmbedding := ?_ }
  apply isSmoothEmbedding_of_interior (Subtype.val ∘ surface.map)
    ((inclusion_smooth function hsmooth hinterior hregular).comp surface.smoothEmbedding.contMDiff)
    (Topology.IsEmbedding.subtypeVal.comp surface.smoothEmbedding.isEmbedding)
  · intro point
    rw [mfderiv_comp point
      ((inclusion_smooth function hsmooth hinterior hregular).mdifferentiableAt (by simp))
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))]
    exact (inclusion_differential_injective function hsmooth hinterior hregular (surface.map point)).comp
      (surface.differential_injective point)
  · intro point
    exact hinterior.pos (surface.map point) (hi point)

theorem ambientSurface_inducedMetric (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    EmbeddedSurface (Retained function) S)
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y, 0 < function (surface.map y).val)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    (point : S) (first second : SurfaceTangent point) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    surface.inducedMetric (restrictedData function hsmooth hinterior hregular data hcompact) point first second =
      (ambientSurface function hsmooth hinterior hregular surface hi).inducedMetric data point first second := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  exact EmbeddedSurface.wall_inducedMetric_eq surface
    (ambientSurface function hsmooth hinterior hregular surface hi)
    (restrictedData function hsmooth hinterior hregular data hcompact) data
    Subtype.val (inclusion_smooth function hsmooth hinterior hregular) rfl
    (fun _ _ _ => rfl) point first second

theorem ambientSurface_inducedTensor (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    EmbeddedSurface (Retained function) S)
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y, 0 < function (surface.map y).val)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    (point : S) (first second : SurfaceTangent point) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    surface.inducedTensor (restrictedData function hsmooth hinterior hregular data hcompact) point first second =
      (ambientSurface function hsmooth hinterior hregular surface hi).inducedTensor data point first second := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  have hderivative : (ambientSurface function hsmooth hinterior hregular surface hi).differential point =
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) (surface.map point)).comp
        (surface.differential point) :=
    mfderiv_comp point
      ((inclusion_smooth function hsmooth hinterior hregular).mdifferentiableAt (by simp))
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))
  change _ = data.secondFundamentalForm (surface.map point).val
    ((ambientSurface function hsmooth hinterior hregular surface hi).differential point first)
    ((ambientSurface function hsmooth hinterior hregular surface hi).differential point second)
  rw [hderivative]
  rfl

theorem ambientSurface_area [CompactSpace S]
    (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    EmbeddedSurface (Retained function) S)
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y, 0 < function (surface.map y).val)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    surface.area (restrictedData function hsmooth hinterior hregular data hcompact) =
      (ambientSurface function hsmooth hinterior hregular surface hi).area data := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  rw [surface.area_eq_induced, (ambientSurface function hsmooth hinterior hregular surface hi).area_eq_induced,
    EmbeddedSurface.wall_inducedAreaMeasure_eq surface
      (ambientSurface function hsmooth hinterior hregular surface hi)
      (restrictedData function hsmooth hinterior hregular data hcompact) data
      (ambientSurface_inducedMetric function hsmooth hinterior hregular surface hi data hcompact)]

def ambientClosedSurface (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ClosedSurface (Retained function))
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y : surface.carrier, 0 < function y.val.val) : ClosedSurface M := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let embedding : Retained function → M := Subtype.val
  have hembedding : Topology.IsEmbedding embedding := Topology.IsEmbedding.subtypeVal
  let equivalence := (hembedding.homeomorphImage surface.carrier).symm
  letI := SurfaceChartTransport.chartedSpace equivalence
  letI := SurfaceChartTransport.isManifold equivalence
  let ambient := ambientSurface function hsmooth hinterior hregular surface.embedded hi
  have hmap : (ambient.map ∘ equivalence) =
      (Subtype.val : embedding '' surface.carrier → M) := by
    funext point
    exact congrArg Subtype.val ((hembedding.homeomorphImage surface.carrier).apply_symm_apply point)
  exact {
    carrier := embedding '' surface.carrier
    smoothEmbedding := by
      rw [← hmap]
      exact ⟨SurfaceChartTransport.immersion equivalence ambient.smoothEmbedding.isImmersion,
        by simpa only [hmap] using (Topology.IsEmbedding.subtypeVal :
          Topology.IsEmbedding (Subtype.val : embedding '' surface.carrier → M))⟩
    isCompact := surface.isCompact.image continuous_subtype_val }

theorem ambientClosedSurface_carrier (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ClosedSurface (Retained function))
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y : surface.carrier, 0 < function y.val.val) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    (ambientClosedSurface function hsmooth hinterior hregular surface hi).carrier =
      (Subtype.val : Retained function → M) '' surface.carrier := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  rfl

theorem ambientClosedSurface_area (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ClosedSurface (Retained function))
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y : surface.carrier, 0 < function y.val.val)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    surface.area (restrictedData function hsmooth hinterior hregular data hcompact) =
      (ambientClosedSurface function hsmooth hinterior hregular surface hi).area data := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  have harea := ambientSurface_area function hsmooth hinterior hregular surface.embedded hi data hcompact
  have hrange : range (ambientSurface function hsmooth hinterior hregular surface.embedded hi).map =
      (Subtype.val : Retained function → M) '' surface.carrier := by
    ext point
    constructor
    · rintro ⟨source, rfl⟩
      exact ⟨source.val, source.property, rfl⟩
    · rintro ⟨source, hsource, rfl⟩
      exact ⟨⟨source, hsource⟩, rfl⟩
  rw [(ambientClosedSurface function hsmooth hinterior hregular surface hi).area_eq,
    ambientClosedSurface_carrier]
  change surface.embedded.area (restrictedData function hsmooth hinterior hregular data hcompact) = _
  rw [harea, EmbeddedSurface.area, hrange]

theorem ambientClosedSurface_realArea (surface :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ClosedSurface (Retained function))
    (hi :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ y : surface.carrier, 0 < function y.val.val)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    surface.realArea (restrictedData function hsmooth hinterior hregular data hcompact) =
      (ambientClosedSurface function hsmooth hinterior hregular surface hi).realArea data := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  exact congrArg ENNReal.toReal (ambientClosedSurface_area function hsmooth hinterior hregular surface hi data hcompact)

end

end JSPPenrose.WallExterior
