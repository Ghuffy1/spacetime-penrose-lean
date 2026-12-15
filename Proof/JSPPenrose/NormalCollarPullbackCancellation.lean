import JSPPenrose.NormalCollarTransplantConstraints
import JSPPenrose.CommonCollarOriginalConstraints

/-!
Pulling the original data to the compact collar and back through its
actual inverse recovers both ambient tensor fields on the open strip.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

theorem original_pullback_cancellation
    (data : SmoothInitialData M) (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (point : M) (hpoint : point ∈ inverseStrip (left := left) (right := right) collar) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let pulled := compactInitialData data collar hforward hbackward hcontained
    SmoothMetricPullback.form pulled.metric (compactInverse (left := left) (right := right) collar) point = data.metric.inner point ∧
      SmoothMetricPullback.tensor pulled.secondFundamentalForm (compactInverse (left := left) (right := right) collar) point =
        data.secondFundamentalForm point := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let pulled := compactInitialData data collar hforward hbackward hcontained
  let map := compactMap (left := left) (right := right) collar
  let inverse := compactInverse (left := left) (right := right) collar
  have hmap := compactMap_smooth collar hforward hcontained
  have hinverse := (compactInverse_smoothOn (left := left) (right := right) collar hbackward point hpoint).contMDiffAt
    ((inverseStrip_isOpen (left := left) (right := right) collar).mem_nhds hpoint)
  have hagreement : (map ∘ inverse) =ᶠ[𝓝 point] (id : M → M) := by
    filter_upwards [(inverseStrip_isOpen (left := left) (right := right) collar).mem_nhds hpoint] with other hother
    exact compactMap_compactInverse (left := left) (right := right) collar other hother
  have hchain := mfderiv_comp point (hmap.contMDiffAt.mdifferentiableAt (by simp))
    (hinverse.mdifferentiableAt (by simp))
  have hderivative : mfderiv (𝓡∂ 3) (𝓡∂ 3) (map ∘ inverse) point =
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (id : M → M) point := hagreement.mfderiv_eq
  rw [hchain, mfderiv_id] at hderivative
  have hvalue : map (inverse point) = point := compactMap_compactInverse (left := left) (right := right) collar point hpoint
  have hvector (vector : SpatialTangent point) :
      mfderiv (𝓡∂ 3) (𝓡∂ 3) map (inverse point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) inverse point vector) = vector :=
    congrArg (fun linear => linear vector) hderivative
  constructor
  · ext first second
    change data.metric.inner (map (inverse point))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (inverse point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) inverse point first))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (inverse point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) inverse point second)) = _
    rw [hvector first, hvector second]
    exact congrArg (fun u => data.metric.inner u first second) hvalue
  · ext first second
    change data.secondFundamentalForm (map (inverse point))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (inverse point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) inverse point first))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map (inverse point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) inverse point second)) = _
    rw [hvector first, hvector second]
    exact congrArg (fun u => data.secondFundamentalForm u first second) hvalue

end

end JSPPenrose.NormalCollarData
