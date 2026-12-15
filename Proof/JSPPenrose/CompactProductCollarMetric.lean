module

public import JSPPenrose.ProductCollarForms
public import JSPPenrose.ProductHalfSpaceModel
public import JSPPenrose.SmoothMetricPullback
public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
The actual smooth metric on S times a compact interval, pulled back from
the native open product collar by the genuine interval inclusion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

local instance compactIntervalProductChartedSpace {left right : ℝ} [Fact (left < right)] :
    ChartedSpace (SurfacePoint × EuclideanHalfSpace 1) (S × Set.Icc left right) :=
  @prodChartedSpace SurfacePoint _ S _ _ (EuclideanHalfSpace 1) _ (Set.Icc left right) _
    (instIccChartedSpace left right)

local instance compactIntervalProductIsManifold {left right : ℝ} [Fact (left < right)] :
    IsManifold intervalProductModel ∞ (S × Set.Icc left right) :=
  IsManifold.prod S (Set.Icc left right)

def intervalInclusion {left right : ℝ} (point : S × Set.Icc left right) : S × ℝ :=
  (point.1, point.2.val)

theorem intervalInclusion_smooth {left right : ℝ} [Fact (left < right)] :
    ContMDiff intervalProductModel model ∞ (intervalInclusion (S := S) (left := left) (right := right)) := by
  exact contMDiff_id.prodMap (contMDiff_subtypeVal_Icc (n := ∞))

theorem intervalInclusion_differential {left right : ℝ} [Fact (left < right)]
    (point : S × Set.Icc left right) :
    mfderiv intervalProductModel model intervalInclusion point =
      (ContinuousLinearMap.id ℝ (SurfaceTangent point.1)).prodMap
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc left right → ℝ) point.2) := by
  change mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : S → S) (Subtype.val : Set.Icc left right → ℝ)) point = _
  have h := mfderiv_prodMap (mdifferentiableAt_id (I := 𝓡 2))
    ((contMDiff_subtypeVal_Icc (n := ∞) point.2).mdifferentiableAt (by simp))
  simpa only [mfderiv_id] using h

theorem intervalInclusion_differential_injective {left right : ℝ} [Fact (left < right)]
    (point : S × Set.Icc left right) :
    Function.Injective (mfderiv intervalProductModel model intervalInclusion point) := by
  have hinjective := (isSmoothEmbedding_subtypeVal_Icc (x := left) (y := right) (n := ∞)).isImmersion.mfderiv_injective
    (by simp) point.2
  rw [intervalInclusion_differential]
  intro first second hequality
  have hfirst := congrArg Prod.fst hequality
  have hsecond := congrArg Prod.snd hequality
  apply Prod.ext
  · exact hfirst
  · exact hinjective hsecond

def intervalMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0)
    {left right : ℝ} [Fact (left < right)] :
    ContMDiffRiemannianMetric intervalProductModel ∞ (SurfacePoint × EuclideanSpace ℝ (Fin 1))
      (TangentSpace intervalProductModel : S × Set.Icc left right → Type _) :=
  SmoothMetricPullback.metric (smoothMetric surface data lapse factor hlapse hfactor hpositive)
    intervalInclusion intervalInclusion_smooth
      (fun point => intervalInclusion_differential_injective point)

theorem intervalMetric_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0)
    {left right : ℝ} [Fact (left < right)] (point : S × Set.Icc left right)
    (first second : TangentSpace intervalProductModel point) :
    (intervalMetric surface data lapse factor hlapse hfactor hpositive).inner point first second =
      lapse (intervalInclusion point) ^ 2 *
        (NormedSpace.fromTangentSpace (point.2 : ℝ)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc left right → ℝ) point.2 first.2)) *
        (NormedSpace.fromTangentSpace (point.2 : ℝ)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc left right → ℝ) point.2 second.2)) +
      Real.exp (2 * factor (intervalInclusion point)) *
        surface.inducedMetric data point.1 first.1 second.1 := by
  change metricForm surface data lapse factor (intervalInclusion point)
    (mfderiv intervalProductModel model intervalInclusion point first)
    (mfderiv intervalProductModel model intervalInclusion point second) = _
  rw [intervalInclusion_differential, metricForm_apply]
  simp only [ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.id_apply, intervalInclusion]
  rfl

theorem intervalInclusion_unit_time {left right : ℝ} [Fact (left < right)]
    (point : S × Set.Icc left right) :
    mfderiv intervalProductModel model intervalInclusion point
      ((0 : SurfaceTangent point.1), (1 : TangentSpace (𝓡∂ 1) point.2)) = (0, 1) := by
  rw [intervalInclusion_differential]
  change ((0 : SurfaceTangent point.1),
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc left right → ℝ) point.2 1) = (0, 1)
  rw [mfderiv_subtypeVal_Icc_one]

theorem intervalProduct_compact [CompactSpace S] {left right : ℝ} :
    IsCompact (Set.univ : Set (S × Set.Icc left right)) := isCompact_univ

end

end JSPPenrose.ProductCollar
