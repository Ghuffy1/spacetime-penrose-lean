module

public import JSPPenrose.LocalSmoothMetricPullback
public import JSPPenrose.CoordinateInitialData
public import JSPPenrose.MomentumTraceReversal

/-!
A local smooth metric and tensor pulled back through an immersion can be
installed on the original manifold with a smooth supported scalar cutoff.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

def supportedPullbackMetricForm (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (cutoff : M → ℝ) (point : M) :
    SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ :=
  original.metric.inner point + cutoff point •
    (SmoothMetricPullback.form incoming.metric map point - original.metric.inner point)

theorem supportedPullbackMetricForm_smooth (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain : Set M) (hopen : IsOpen domain)
    (hmap : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map domain)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ domain) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point
        (supportedPullbackMetricForm original incoming map cutoff point)) := by
  have hpullback := SmoothMetricPullback.tensor_smoothOn incoming.metric.inner incoming.metric.contMDiff
    map domain hopen hmap
  have hcorrection := hcutoff.contMDiffOn.smul_section_of_tsupport hopen hsupport
    (hpullback.sub_section original.metric.contMDiff.contMDiffOn)
  exact original.metric.contMDiff.add_section hcorrection

theorem supportedPullbackMetricForm_pos (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain : Set M)
    (hinjective : ∀ point ∈ domain, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (cutoff : M → ℝ) (hsupport : tsupport cutoff ⊆ domain)
    (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1)
    (point : M) (vector : SpatialTangent point) (hvector : vector ≠ 0) :
    0 < supportedPullbackMetricForm original incoming map cutoff point vector vector := by
  by_cases hzero : cutoff point = 0
  · change 0 < original.metric.inner point vector vector + cutoff point *
      (SmoothMetricPullback.form incoming.metric map point vector vector -
        original.metric.inner point vector vector)
    rw [hzero, zero_mul, add_zero]
    exact original.metric.pos point vector hvector
  · have hpoint : point ∈ domain := hsupport (subset_tsupport cutoff hzero)
    have hnonzero : mfderiv (𝓡∂ 3) (𝓡∂ 3) map point vector ≠ 0 := by
      intro hequal
      exact hvector (hinjective point hpoint (by simpa only [map_zero] using hequal))
    have hpositive := incoming.metric.pos (map point)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point vector) hnonzero
    have hweight : 0 < cutoff point := lt_of_le_of_ne (hrange point).1 (Ne.symm hzero)
    have horiginal := original.metric.pos point vector hvector
    have hfirst := mul_nonneg (sub_nonneg.mpr (hrange point).2) horiginal.le
    have hsecond := mul_pos hweight hpositive
    change 0 < original.metric.inner point vector vector + cutoff point *
      (incoming.metric.inner (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point vector)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point vector) - original.metric.inner point vector vector)
    nlinarith only [hfirst, hsecond]

def supportedPullbackMetric (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain : Set M) (hopen : IsOpen domain)
    (hmap : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map domain)
    (hinjective : ∀ point ∈ domain, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ domain) (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1) :
    ContMDiffRiemannianMetric (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) where
  inner := supportedPullbackMetricForm original incoming map cutoff
  symm point first second := by
    change original.metric.inner point first second + cutoff point *
      (incoming.metric.inner (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second) - original.metric.inner point first second) =
      original.metric.inner point second first + cutoff point *
        (incoming.metric.inner (map point)
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second)
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first) - original.metric.inner point second first)
    rw [original.metric.symm point first second,
      incoming.metric.symm (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second)]
  pos point vector hvector := supportedPullbackMetricForm_pos original incoming map domain hinjective
    cutoff hsupport hrange point vector hvector
  isVonNBounded point := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨original.metric.toRiemannianMetric⟩
    exact CoordinateInitialData.positiveForm_isVonNBounded _ (fun vector hvector =>
      supportedPullbackMetricForm_pos original incoming map domain hinjective cutoff hsupport hrange
        point vector hvector)
  contMDiff := supportedPullbackMetricForm_smooth original incoming map domain hopen hmap
    cutoff hcutoff hsupport

def supportedPullbackTensor (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (cutoff : M → ℝ) (point : M) :
    SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ :=
  original.secondFundamentalForm point + cutoff point •
    (SmoothMetricPullback.tensor incoming.secondFundamentalForm map point - original.secondFundamentalForm point)

def supportedPullbackData (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain : Set M) (hopen : IsOpen domain)
    (hmap : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map domain)
    (hinjective : ∀ point ∈ domain, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ domain) (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1) :
    SmoothInitialData M where
  metric := original.supportedPullbackMetric incoming map domain hopen hmap hinjective
    cutoff hcutoff hsupport hrange
  secondFundamentalForm := supportedPullbackTensor original incoming map cutoff
  tensor_symmetric point first second := by
    change original.secondFundamentalForm point first second + cutoff point *
      (incoming.secondFundamentalForm (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second) - original.secondFundamentalForm point first second) =
      original.secondFundamentalForm point second first + cutoff point *
        (incoming.secondFundamentalForm (map point)
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second)
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first) - original.secondFundamentalForm point second first)
    rw [original.tensor_symmetric point first second,
      incoming.tensor_symmetric (map point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second)]
  tensor_smooth := by
    have hpullback := SmoothMetricPullback.tensor_smoothOn incoming.secondFundamentalForm incoming.tensor_smooth
      map domain hopen hmap
    have hcorrection := hcutoff.contMDiffOn.smul_section_of_tsupport hopen hsupport
      (hpullback.sub_section original.tensor_smooth.contMDiffOn)
    exact original.tensor_smooth.add_section hcorrection
  compact_boundary := original.compact_boundary

theorem supportedPullbackData_eq_original_at (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain : Set M) (hopen : IsOpen domain)
    (hmap : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map domain)
    (hinjective : ∀ point ∈ domain, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ domain) (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1)
    (point : M) (hzero : cutoff point = 0) :
    (original.supportedPullbackData incoming map domain hopen hmap hinjective cutoff hcutoff hsupport hrange).metric.inner point =
        original.metric.inner point ∧
      (original.supportedPullbackData incoming map domain hopen hmap hinjective cutoff hcutoff hsupport hrange).secondFundamentalForm point =
        original.secondFundamentalForm point := by
  constructor
  · ext first second
    change original.metric.inner point first second + cutoff point *
      (SmoothMetricPullback.form incoming.metric map point first second -
        original.metric.inner point first second) = original.metric.inner point first second
    rw [hzero, zero_mul, add_zero]
  · ext first second
    change original.secondFundamentalForm point first second + cutoff point *
      (SmoothMetricPullback.tensor incoming.secondFundamentalForm map point first second -
        original.secondFundamentalForm point first second) = original.secondFundamentalForm point first second
    rw [hzero, zero_mul, add_zero]

theorem supportedPullbackData_eq_incoming_at (original : SmoothInitialData M) (incoming : SmoothInitialData N)
    (map : M → N) (domain : Set M) (hopen : IsOpen domain)
    (hmap : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map domain)
    (hinjective : ∀ point ∈ domain, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : tsupport cutoff ⊆ domain) (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1)
    (point : M) (hone : cutoff point = 1) :
    (original.supportedPullbackData incoming map domain hopen hmap hinjective cutoff hcutoff hsupport hrange).metric.inner point =
        SmoothMetricPullback.form incoming.metric map point ∧
      (original.supportedPullbackData incoming map domain hopen hmap hinjective cutoff hcutoff hsupport hrange).secondFundamentalForm point =
        SmoothMetricPullback.tensor incoming.secondFundamentalForm map point := by
  constructor
  · ext first second
    change original.metric.inner point first second + cutoff point *
      (SmoothMetricPullback.form incoming.metric map point first second -
        original.metric.inner point first second) = SmoothMetricPullback.form incoming.metric map point first second
    rw [hone, one_mul]
    ring
  · ext first second
    change original.secondFundamentalForm point first second + cutoff point *
      (SmoothMetricPullback.tensor incoming.secondFundamentalForm map point first second -
        original.secondFundamentalForm point first second) =
      SmoothMetricPullback.tensor incoming.secondFundamentalForm map point first second
    rw [hone, one_mul]
    ring

end

end JSPPenrose.SmoothInitialData
