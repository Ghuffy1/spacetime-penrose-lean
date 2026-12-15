import JSPPenrose.CollarCompactData
import JSPPenrose.CompactCollarNormal

/-!
The concrete compact collar has the prescribed initial leaf metric and
tensor components, and its tensor vanishes throughout the terminal strip.
All vectors below belong to the actual recharted compact collar.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance compactEndpointUnitInterval : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
local instance collarCompactEndpointsInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc (0 : ℝ) 1) :=
  ProductCollar.compactHalfSpaceAtlas
local instance collarCompactEndpointsInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc (0 : ℝ) 1) :=
  ProductCollar.compactHalfSpace_isManifold

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (field : SurfaceVectorField S) (first second initial : S → ℝ)
  (terminal height length regularizer scale : ℝ)
  (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point (field point)))
  (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
  (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
  (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
  (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
  (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) (hscale : 0 < scale)

theorem constructedCompactCollar_metric_initial
    (point : S × Set.Icc (0 : ℝ) 1) (htime : point.2.val = 0)
    (left right : SurfaceTangent point.1) :
    (constructedCompactCollarInitialData surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hinitial
      hfirstPositive hsecondPositive hterminal hregularizer hscale).metric.inner point
      (ProductCollar.compactLeafVector point left) (ProductCollar.compactLeafVector point right) =
      surface.inducedMetric data point.1 left right := by
  rw [constructedCompactCollarInitialData_metric,
    ProductCollar.inclusion_compactLeafVector, ProductCollar.inclusion_compactLeafVector]
  change ProductCollar.metricForm surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale) (point.1, point.2.val)
    (left, 0) (right, 0) = _
  rw [htime]
  exact constructedCollar_metric_initial surface data first second initial terminal length scale
    point.1 left right

theorem constructedCompactCollar_tensor_initial_tangent
    (point : S × Set.Icc (0 : ℝ) 1) (htime : point.2.val = 0)
    (left right : SurfaceTangent point.1) :
    (constructedCompactCollarInitialData surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hinitial
      hfirstPositive hsecondPositive hterminal hregularizer hscale).secondFundamentalForm point
      (ProductCollar.compactLeafVector point left) (ProductCollar.compactLeafVector point right) =
      initial point.1 * surface.inducedMetric data point.1 left right := by
  change ProductCollar.tensorForm surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift field)
    (ProductCollar.rechartedInclusion point)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point
      (ProductCollar.compactLeafVector point left))
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point
      (ProductCollar.compactLeafVector point right)) = _
  rw [ProductCollar.inclusion_compactLeafVector, ProductCollar.inclusion_compactLeafVector]
  change ProductCollar.tensorForm surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift field)
    (point.1, point.2.val) (left, 0) (right, 0) = _
  rw [htime]
  exact constructedCollar_tensor_initial_tangent surface data field first second initial
    terminal height length regularizer scale point.1 left right

theorem constructedCompactCollar_tensor_initial_mixed
    (point : S × Set.Icc (0 : ℝ) 1) (htime : point.2.val = 0)
    (vector : SurfaceTangent point.1) :
    (constructedCompactCollarInitialData surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hinitial
      hfirstPositive hsecondPositive hterminal hregularizer hscale).secondFundamentalForm point
      (ProductCollar.compactNormal (collarLapse first second scale) point)
      (ProductCollar.compactLeafVector point vector) =
      surface.inducedMetric data point.1 (field point.1) vector := by
  change ProductCollar.tensorForm surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift field)
    (ProductCollar.rechartedInclusion point)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point
      (ProductCollar.compactNormal (collarLapse first second scale) point))
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point
      (ProductCollar.compactLeafVector point vector)) = _
  rw [ProductCollar.inclusion_compactNormal, ProductCollar.inclusion_compactLeafVector]
  change ProductCollar.tensorForm surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift field)
    (point.1, point.2.val) (ProductCollar.normal (collarLapse first second scale) (point.1, point.2.val))
    (vector, 0) = _
  rw [htime]
  exact constructedCollar_tensor_initial_mixed surface data field first second initial
    terminal height length regularizer scale hscale point.1 vector

theorem constructedCompactCollar_tensor_initial_normal
    (hlength : 0 < length) (point : S × Set.Icc (0 : ℝ) 1) (htime : point.2.val = 0) :
    (constructedCompactCollarInitialData surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hinitial
      hfirstPositive hsecondPositive hterminal hregularizer hscale).secondFundamentalForm point
      (ProductCollar.compactNormal (collarLapse first second scale) point)
      (ProductCollar.compactNormal (collarLapse first second scale) point) = initial point.1 := by
  change ProductCollar.tensorForm surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift field)
    (ProductCollar.rechartedInclusion point)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point
      (ProductCollar.compactNormal (collarLapse first second scale) point))
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point
      (ProductCollar.compactNormal (collarLapse first second scale) point)) = _
  rw [ProductCollar.inclusion_compactNormal]
  rw [ProductCollar.tensorForm_normal surface data _ _ _ _ _ _
    (collarLapse_positive first second scale hscale _).ne']
  change collarCoefficient initial terminal length (point.1, point.2.val) +
    collarCorrection terminal height length regularizer (point.1, point.2.val) /
      collarLapse first second scale (point.1, point.2.val) = initial point.1
  rw [htime, collarCoefficient_initial,
    collarCorrection_initial terminal height length regularizer hlength]
  simp only [zero_div, add_zero]

theorem constructedCompactCollar_tensor_terminal_zero
    (point : S × Set.Icc (0 : ℝ) 1) (htime : 7 / 8 < point.2.val) :
    (constructedCompactCollarInitialData surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hinitial
      hfirstPositive hsecondPositive hterminal hregularizer hscale).secondFundamentalForm point = 0 := by
  ext left right
  change ProductCollar.tensorForm surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift field)
    (point.1, point.2.val)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point left)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point right) = 0
  have h := constructedCollar_tensor_terminal_zero surface data field first second initial
    terminal height length regularizer scale point.2.val point.1 htime
  exact congrArg (fun form => form
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point left)
    (mfderiv (𝓡∂ 3) ProductCollar.model ProductCollar.rechartedInclusion point right)) h

end

end JSPPenrose.EmbeddedSurface
