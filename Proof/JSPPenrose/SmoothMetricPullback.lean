module

public import JSPPenrose.FiniteBilinearSmoothness
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Pulling a smooth Riemannian metric back along a smooth map with injective
differential gives a genuine smooth metric on the source tangent bundle.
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

def tensor (field : (point : P) → TangentSpace J point →L[ℝ] TangentSpace J point →L[ℝ] ℝ)
    (map : N → P) (point : N) :
    TangentSpace I point →L[ℝ] TangentSpace I point →L[ℝ] ℝ :=
  (field (map point)).bilinearComp (mfderiv I J map point) (mfderiv I J map point)

def form (metric : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : P → Type _))
    (map : N → P) (point : N) :
    TangentSpace I point →L[ℝ] TangentSpace I point →L[ℝ] ℝ := tensor metric.inner map point

theorem form_apply
    (metric : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : P → Type _))
    (map : N → P) (point : N) (first second : TangentSpace I point) :
    form metric map point first second = metric.inner (map point)
      (mfderiv I J map point first) (mfderiv I J map point second) := rfl

theorem tensor_inCoordinates
    (field : (point : P) → TangentSpace J point →L[ℝ] TangentSpace J point →L[ℝ] ℝ)
    (map : N → P) (center point : N)
    (hpoint : point ∈ (trivializationAt E (TangentSpace I : N → Type _) center).baseSet)
    (himage : map point ∈ (trivializationAt F (TangentSpace J : P → Type _) (map center)).baseSet) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I : N → Type _)
        (E →L[ℝ] ℝ) (fun point : N => TangentSpace I point →L[ℝ] ℝ)
        center point center point (tensor field map point) =
      (ContinuousLinearMap.inCoordinates F (TangentSpace J : P → Type _)
        (F →L[ℝ] ℝ) (fun point : P => TangentSpace J point →L[ℝ] ℝ)
        (map center) (map point) (map center) (map point) (field (map point))).bilinearComp
        (inTangentCoordinates I J id map (mfderiv I J map) center point)
        (inTangentCoordinates I J id map (mfderiv I J map) center point) := by
  let sourceTrivialization := trivializationAt E (TangentSpace I : N → Type _) center
  let targetTrivialization := trivializationAt F (TangentSpace J : P → Type _) (map center)
  have hdifferential (vector : E) :
      targetTrivialization.symm (map point)
          (inTangentCoordinates I J id map (mfderiv I J map) center point vector) =
        mfderiv I J map point (sourceTrivialization.symm point vector) := by
    change targetTrivialization.symm (map point)
      (targetTrivialization.continuousLinearMapAt ℝ (map point)
        (mfderiv I J map point (sourceTrivialization.symmL ℝ point vector))) = _
    rw [sourceTrivialization.symmL_apply hpoint]
    exact targetTrivialization.symm_linearMapAt himage _
  dsimp only [sourceTrivialization, targetTrivialization] at hdifferential
  ext first second
  rw [ContinuousLinearMap.bilinearComp_apply,
    _root_.inCoordinates_apply_eq₂ hpoint hpoint (by simp),
    _root_.inCoordinates_apply_eq₂ himage himage (by simp)]
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
    tensor, ContinuousLinearMap.bilinearComp_apply, hdifferential]

theorem tensor_smooth
    (field : (point : P) → TangentSpace J point →L[ℝ] TangentSpace J point →L[ℝ] ℝ)
    (hfield : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) point (field point)))
    (map : N → P) (hmap : ContMDiff I J ∞ map) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) point (tensor (I := I) field map point)) := by
  intro center
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let metricCoordinates := fun point =>
    ContinuousLinearMap.inCoordinates F (TangentSpace J : P → Type _)
      (F →L[ℝ] ℝ) (fun target : P => TangentSpace J target →L[ℝ] ℝ)
      (map center) (map point) (map center) (map point) (field (map point))
  let differentialCoordinates := inTangentCoordinates I J id map (mfderiv I J map) center
  have hmetric : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ metricCoordinates center := by
    have h := (contMDiffAt_hom_bundle _).mp (hfield (map center))
    exact h.2.comp center hmap.contMDiffAt
  have hdifferential : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ differentialCoordinates center :=
    hmap.contMDiffAt.mfderiv_const (m := ∞) (by simp)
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
    hmap.continuous.continuousAt
      ((trivializationAt F (TangentSpace J : P → Type _) (map center)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hsource, htarget] with point hpoint himage
  exact tensor_inCoordinates field map center point hpoint himage

theorem form_inCoordinates
    (metric : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : P → Type _))
    (map : N → P) (center point : N)
    (hpoint : point ∈ (trivializationAt E (TangentSpace I : N → Type _) center).baseSet)
    (himage : map point ∈ (trivializationAt F (TangentSpace J : P → Type _) (map center)).baseSet) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I : N → Type _)
        (E →L[ℝ] ℝ) (fun point : N => TangentSpace I point →L[ℝ] ℝ)
        center point center point (form metric map point) =
      (ContinuousLinearMap.inCoordinates F (TangentSpace J : P → Type _)
        (F →L[ℝ] ℝ) (fun point : P => TangentSpace J point →L[ℝ] ℝ)
        (map center) (map point) (map center) (map point) (metric.inner (map point))).bilinearComp
        (inTangentCoordinates I J id map (mfderiv I J map) center point)
        (inTangentCoordinates I J id map (mfderiv I J map) center point) :=
  tensor_inCoordinates metric.inner map center point hpoint himage

theorem form_smooth
    (metric : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : P → Type _))
    (map : N → P) (hmap : ContMDiff I J ∞ map) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) point (form (I := I) metric map point)) :=
  tensor_smooth metric.inner metric.contMDiff map hmap

theorem form_isVonNBounded
    (metric : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : P → Type _))
    (map : N → P) (point : N) (hinjective : Function.Injective (mfderiv I J map point)) :
    Bornology.IsVonNBounded ℝ {vector : TangentSpace I point | form metric map point vector vector < 1} := by
  have hker : LinearMap.ker (mfderiv I J map point).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinjective
  obtain ⟨inverse, hinverse⟩ :=
    (mfderiv I J map point).toLinearMap.exists_leftInverse_of_injective hker
  let inverseContinuous : TangentSpace J (map point) →L[ℝ] TangentSpace I point :=
    inverse.toContinuousLinearMap
  have hbounded := (metric.isVonNBounded (map point)).image inverseContinuous
  apply Bornology.IsVonNBounded.subset (hs₂ := hbounded)
  intro vector hvector
  refine ⟨mfderiv I J map point vector, hvector, ?_⟩
  change inverse ((mfderiv I J map point).toLinearMap vector) = vector
  exact congrArg (fun linear : TangentSpace I point →ₗ[ℝ] TangentSpace I point => linear vector) hinverse

def metric (original : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : P → Type _))
    (map : N → P) (hmap : ContMDiff I J ∞ map)
    (hinjective : ∀ point, Function.Injective (mfderiv I J map point)) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N → Type _) where
  inner := form original map
  symm point first second := original.symm _ _ _
  pos point vector hvector := original.pos _ _ (by
    intro hzero
    exact hvector (hinjective point (by simpa only [ContinuousLinearMap.coe_coe, map_zero] using hzero)))
  isVonNBounded point := form_isVonNBounded original map point (hinjective point)
  contMDiff := form_smooth original map hmap

end

end JSPPenrose.SmoothMetricPullback
