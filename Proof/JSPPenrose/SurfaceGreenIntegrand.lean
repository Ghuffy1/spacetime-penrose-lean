module

public import JSPPenrose.SurfaceScalarCalculus
public import JSPPenrose.SurfaceScalarIntegration
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
The intrinsic scalar Green integrand of the induced surface metric is
continuous, integrable on compact surfaces, and compatible with a
finite smooth partition of unity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance surfaceGreenAmbientMeasurableSpace : MeasurableSpace M := borel M
local instance surfaceGreenAmbientBorelSpace : BorelSpace M := ⟨rfl⟩
local instance surfaceGreenSurfaceMeasurableSpace : MeasurableSpace S := borel S
local instance surfaceGreenSurfaceBorelSpace : BorelSpace S := ⟨rfl⟩

theorem surface_mvfderiv_eq_of_eventuallyEq {first second : S → ℝ} {point : S}
    (hequal : first =ᶠ[𝓝 point] second) :
    mvfderiv (I := 𝓡 2) first point = mvfderiv (I := 𝓡 2) second point := by
  ext vector
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) first point vector =
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) second point vector
  exact congrArg (fun derivative => derivative vector)
    (hequal.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)))

theorem surface_mvfderiv_finset_sum {index : Type*} (indices : Finset index)
    (functions : index → S → ℝ) (point : S)
    (hsmooth : ∀ i ∈ indices, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (functions i)) :
    mvfderiv (I := 𝓡 2) (fun other => ∑ i ∈ indices, functions i other) point =
      ∑ i ∈ indices, mvfderiv (I := 𝓡 2) (functions i) point := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvfderiv_const]
  | @insert i indices hi inductionHypothesis =>
    simp only [Finset.mem_insert] at hsmooth
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add ((hsmooth i (Or.inl rfl)).mdifferentiableAt (by simp))
      ((ContMDiff.sum (fun j hj => hsmooth j (Or.inr hj))).mdifferentiableAt (by simp))]
    rw [inductionHypothesis (fun j hj => hsmooth j (Or.inr hj))]

def surfaceGreenIntegrand (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function test : S → ℝ) (point : S) : ℝ :=
  mvfderiv (I := 𝓡 2) test point (surface.surfaceGradient data function point) +
    test point * surface.surfaceLaplacian data function point

theorem surfaceGreenIntegrand_continuous (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {function test : S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    Continuous (surface.surfaceGreenIntegrand data function test) := by
  have hpairing : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun point => mvfderiv (I := 𝓡 2) test point
        (surface.surfaceGradient data function point)) := by
    intro point
    exact htest.contMDiffAt.mvfderiv
      (surface.surfaceGradient_smoothAt data (hfunction.contMDiffAt (x := point))) (by simp)
  have hlaplacian : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data function) :=
    fun point => surface.surfaceLaplacian_smoothAt data (hfunction.contMDiffAt (x := point))
  exact hpairing.continuous.add (htest.continuous.mul hlaplacian.continuous)

theorem surfaceGreenIntegrand_eq_zero_of_notMem_tsupport
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (function test : S → ℝ)
    {point : S} (hpoint : point ∉ tsupport test) :
    surface.surfaceGreenIntegrand data function test point = 0 := by
  have hderivative : mvfderiv (I := 𝓡 2) test point = 0 := by
    rw [surface_mvfderiv_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hpoint),
      mvfderiv_zero]
  simp only [surfaceGreenIntegrand, hderivative, ContinuousLinearMap.zero_apply,
    image_eq_zero_of_notMem_tsupport hpoint, zero_mul, add_zero]

theorem inducedAreaMeasure_univ_lt_top [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    surface.inducedAreaMeasure data univ < ⊤ := by
  rw [← surface.area_eq_induced data]
  exact surface.area_lt_top data

theorem continuous_integrable_inducedArea [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {function : S → ℝ} (hfunction : Continuous function) :
    Integrable function (surface.inducedAreaMeasure data) := by
  have h := hfunction.continuousOn.integrableOn_of_subset_isCompact
    isCompact_univ MeasurableSet.univ (Subset.rfl : (univ : Set S) ⊆ univ)
    (surface.inducedAreaMeasure_univ_lt_top data).ne
  simpa only [IntegrableOn, Measure.restrict_univ] using h

theorem surfaceGreenIntegrand_integrable [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) {function test : S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    Integrable (surface.surfaceGreenIntegrand data function test) (surface.inducedAreaMeasure data) :=
  surface.continuous_integrable_inducedArea data
    (surface.surfaceGreenIntegrand_continuous data hfunction htest)

theorem sum_surfaceGreenIntegrand (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (tests : index → S → ℝ)
    (htests : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (tests i))
    (function : S → ℝ) {neighborhood : Set S} (hopen : IsOpen neighborhood)
    (hsum : ∀ point ∈ neighborhood, ∑ i, tests i point = 1)
    {point : S} (hpoint : point ∈ neighborhood) :
    ∑ i, surface.surfaceGreenIntegrand data function (tests i) point =
      surface.surfaceLaplacian data function point := by
  have hgerm : (fun other => ∑ i, tests i other) =ᶠ[𝓝 point] (fun _ => (1 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hpoint] with other hother
    exact hsum other hother
  have hderivative := surface_mvfderiv_eq_of_eventuallyEq hgerm
  rw [surface_mvfderiv_finset_sum Finset.univ tests point (fun i _ => htests i),
    mvfderiv_const] at hderivative
  have hpairing : (∑ i, mvfderiv (I := 𝓡 2) (tests i) point
      (surface.surfaceGradient data function point)) = 0 := by
    have hvalue := congrArg (fun derivative : SurfaceTangent point →L[ℝ] ℝ =>
      derivative (surface.surfaceGradient data function point)) hderivative
    simpa only [sum_apply, ContinuousLinearMap.zero_apply] using hvalue
  simp only [surfaceGreenIntegrand, Finset.sum_add_distrib, ← Finset.sum_mul,
    hpairing, hsum point hpoint, one_mul, zero_add]

theorem sum_integral_surfaceGreenIntegrand [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (tests : index → S → ℝ)
    (htests : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (tests i))
    (function : S → ℝ) (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (hsum : ∀ point, ∑ i, tests i point = 1) :
    (∑ i, ∫ point, surface.surfaceGreenIntegrand data function (tests i) point
        ∂surface.inducedAreaMeasure data) =
      ∫ point, surface.surfaceLaplacian data function point ∂surface.inducedAreaMeasure data := by
  rw [← integral_finsetSum Finset.univ
    (fun i _ => surface.surfaceGreenIntegrand_integrable data hfunction (htests i))]
  apply integral_congr_ae
  exact Eventually.of_forall fun point =>
    surface.sum_surfaceGreenIntegrand data tests htests function isOpen_univ
      (fun other _ => hsum other) (mem_univ point)

end

end JSPPenrose.EmbeddedSurface
