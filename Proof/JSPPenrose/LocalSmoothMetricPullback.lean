module

public import JSPPenrose.SmoothMetricPullback

/-!
The smooth pullback calculation is local in the map and in the tensor.
This form applies to the inverse of a collar on its actual open target.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothMetricPullback

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {E F H G N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]

theorem tensor_smoothAt
    (field : (point : P) → TangentSpace J point →L[ℝ] TangentSpace J point →L[ℝ] ℝ)
    (map : N → P) (center : N)
    (hfield : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) point (field point)) (map center))
    (hmap : ContMDiffAt I J ∞ map center) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) point (tensor (I := I) field map point)) center := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let metricCoordinates := fun point =>
    ContinuousLinearMap.inCoordinates F (TangentSpace J : P → Type _)
      (F →L[ℝ] ℝ) (fun target : P => TangentSpace J target →L[ℝ] ℝ)
      (map center) (map point) (map center) (map point) (field (map point))
  let differentialCoordinates := inTangentCoordinates I J id map (mfderiv I J map) center
  have hmetric : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ metricCoordinates center := by
    exact ((contMDiffAt_hom_bundle _).mp hfield).2.comp center hmap
  have hdifferential : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ differentialCoordinates center :=
    hmap.mfderiv_const (m := ∞) (by simp)
  have hcoordinates : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun point => (metricCoordinates point).bilinearComp
        (differentialCoordinates point) (differentialCoordinates point)) center := by
    apply contMDiffAt_bilinear_of_evaluations
    intro first second
    exact (hmetric.clm_apply (hdifferential.clm_apply contMDiffAt_const)).clm_apply
      (hdifferential.clm_apply contMDiffAt_const)
  apply hcoordinates.congr_of_eventuallyEq
  have hsource : ∀ᶠ point in 𝓝 center,
      point ∈ (trivializationAt E (TangentSpace I : N → Type _) center).baseSet :=
    (trivializationAt E (TangentSpace I : N → Type _) center).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _)
  have htarget : ∀ᶠ point in 𝓝 center, map point ∈
      (trivializationAt F (TangentSpace J : P → Type _) (map center)).baseSet :=
    hmap.continuousAt
      ((trivializationAt F (TangentSpace J : P → Type _) (map center)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hsource, htarget] with point hpoint himage
  exact tensor_inCoordinates field map center point hpoint himage

theorem tensor_smoothOn
    (field : (point : P) → TangentSpace J point →L[ℝ] TangentSpace J point →L[ℝ] ℝ)
    (hfield : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) point (field point)))
    (map : N → P) (domain : Set N) (hopen : IsOpen domain)
    (hmap : ContMDiffOn I J ∞ map domain) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) point (tensor (I := I) field map point)) domain := by
  intro point hpoint
  exact (tensor_smoothAt field map point hfield.contMDiffAt
    ((hmap point hpoint).contMDiffAt (hopen.mem_nhds hpoint))).contMDiffWithinAt

end

end JSPPenrose.SmoothMetricPullback
