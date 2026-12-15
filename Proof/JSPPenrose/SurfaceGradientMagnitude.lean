module

public import JSPPenrose.SurfaceEnergySpace
public import JSPPenrose.ScalarSourceL2Bound
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Analysis.Normed.Order.Lattice

/-!
The actual smooth metric-gradient magnitude extends as a Lipschitz
L2 map on the intrinsic surface H1 completion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceGradientMagnitudeMeasurableSpaceM : MeasurableSpace M := borel M
local instance surfaceGradientMagnitudeBorelSpaceM : BorelSpace M := ⟨rfl⟩
local instance surfaceGradientMagnitudeMeasurableSpaceS : MeasurableSpace S := borel S
local instance surfaceGradientMagnitudeBorelSpaceS : BorelSpace S := ⟨rfl⟩

namespace EnergyGenerator

def gradientSize (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) (point : S) : ℝ :=
  Real.sqrt (gradientPairing surface data (toSmooth surface data function)
    (toSmooth surface data function) point)

theorem gradientSize_nonneg (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) (point : S) :
    0 ≤ gradientSize surface data function point := Real.sqrt_nonneg _

theorem gradientSize_sq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) (point : S) :
    gradientSize surface data function point ^ 2 =
      gradientPairing surface data (toSmooth surface data function) (toSmooth surface data function) point :=
  Real.sq_sqrt (surface.surfaceGradient_energy_nonneg data _ point)

theorem gradientSize_eq_norm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    gradientSize surface data function point =
      ‖surface.surfaceGradient data (toSmooth surface data function) point‖ := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  change Real.sqrt (inner ℝ (surface.surfaceGradient data (toSmooth surface data function) point)
    (surface.surfaceGradient data (toSmooth surface data function) point)) = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem gradientSize_continuous (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) : Continuous (gradientSize surface data function) :=
  Real.continuous_sqrt.comp (gradientPairing_continuous surface data
    (toSmooth surface data function) (toSmooth surface data function))

theorem gradientSize_memLp (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) :
    MemLp (gradientSize surface data function) 2 (surface.inducedAreaMeasure data) := by
  apply (memLp_two_iff_integrable_sq (gradientSize_continuous surface data function).aestronglyMeasurable).mpr
  have hequal : (fun point => gradientSize surface data function point ^ 2) =
      gradientPairing surface data (toSmooth surface data function) (toSmooth surface data function) :=
    funext (gradientSize_sq surface data function)
  rw [hequal]
  exact gradientPairing_integrable surface data (toSmooth surface data function) (toSmooth surface data function)

def gradientSizeLp (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) : Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (gradientSize_memLp surface data function).toLp (gradientSize surface data function)

theorem gradientSizeLp_ae (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) :
    (gradientSizeLp surface data function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      gradientSize surface data function :=
  (gradientSize_memLp surface data function).coeFn_toLp

theorem gradientSizeLp_norm_sq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) :
    ‖gradientSizeLp surface data function‖ ^ 2 =
      ∫ point, gradientPairing surface data (toSmooth surface data function)
        (toSmooth surface data function) point ∂surface.inducedAreaMeasure data := by
  rw [gradientSizeLp, JSPPenrose.lp_norm_sq_eq_integral_sq]
  apply integral_congr_ae
  exact Eventually.of_forall (gradientSize_sq surface data function)

theorem gradientSizeLp_norm_le (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) : ‖gradientSizeLp surface data function‖ ≤ ‖function‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gradientSizeLp_norm_sq, norm_sq, energyPairing]
  apply integral_mono (gradientPairing_integrable surface data
    (toSmooth surface data function) (toSmooth surface data function))
    (energyDensity_integrable surface data (toSmooth surface data function) (toSmooth surface data function))
  intro point
  exact le_add_of_nonneg_left (mul_self_nonneg _)

theorem gradientSize_sub (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : EnergyGenerator surface data) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    gradientSize surface data (first - second) point =
      ‖surface.surfaceGradient data (toSmooth surface data first) point -
        surface.surfaceGradient data (toSmooth surface data second) point‖ := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [gradientSize_eq_norm]
  change ‖surface.surfaceGradient data
    ((toSmooth surface data first : S → ℝ) - toSmooth surface data second) point‖ = _
  unfold EmbeddedSurface.surfaceGradient
  rw [mvfderiv_sub ((toSmooth surface data first).property.mdifferentiableAt (by simp))
    ((toSmooth surface data second).property.mdifferentiableAt (by simp)), map_sub]

theorem gradientSizeLp_lipschitz (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    LipschitzWith 1 (gradientSizeLp surface data) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have hcomparison : ‖gradientSizeLp surface data first - gradientSizeLp surface data second‖ ≤
      ‖gradientSizeLp surface data (first - second)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [gradientSizeLp_ae surface data first, gradientSizeLp_ae surface data second,
      gradientSizeLp_ae surface data (first - second),
      Lp.coeFn_sub (gradientSizeLp surface data first) (gradientSizeLp surface data second)]
      with point hfirst hsecond hdifference hsub
    rw [hsub, Pi.sub_apply, hfirst, hsecond, hdifference]
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    rw [gradientSize_eq_norm, gradientSize_eq_norm, gradientSize_sub]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      abs_norm_sub_norm_le (surface.surfaceGradient data (toSmooth surface data first) point)
        (surface.surfaceGradient data (toSmooth surface data second) point)
  exact hcomparison.trans (gradientSizeLp_norm_le surface data (first - second))

end EnergyGenerator

namespace H1

def gradientMagnitude (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    H1 surface data → Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  UniformSpace.Completion.extension (EnergyGenerator.gradientSizeLp surface data)

theorem gradientMagnitude_coe (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : EnergyGenerator surface data) :
    gradientMagnitude surface data function = EnergyGenerator.gradientSizeLp surface data function :=
  UniformSpace.Completion.extension_coe (EnergyGenerator.gradientSizeLp_lipschitz surface data).uniformContinuous function

theorem gradientMagnitude_lipschitz (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    LipschitzWith 1 (gradientMagnitude surface data) :=
  (EnergyGenerator.gradientSizeLp_lipschitz surface data).completion_extension

theorem gradientMagnitude_continuous (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    Continuous (gradientMagnitude surface data) := (gradientMagnitude_lipschitz surface data).continuous

theorem gradientMagnitude_norm_sq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : H1 surface data) :
    ‖gradientMagnitude surface data function‖ ^ 2 = dirichletForm surface data function function := by
  refine UniformSpace.Completion.induction_on function
    (isClosed_eq ((gradientMagnitude_continuous surface data).norm.pow 2) (by fun_prop)) ?_
  intro generator
  rw [gradientMagnitude_coe, EnergyGenerator.gradientSizeLp_norm_sq, dirichletForm_coe]

theorem gradientMagnitude_nonneg (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : H1 surface data) :
    ∀ᵐ point ∂surface.inducedAreaMeasure data, 0 ≤ gradientMagnitude surface data function point := by
  apply (Lp.coeFn_nonneg _).mpr
  refine UniformSpace.Completion.induction_on function
    (isClosed_le continuous_const (gradientMagnitude_continuous surface data)) ?_
  intro generator
  apply (Lp.coeFn_nonneg _).mp
  rw [gradientMagnitude_coe]
  filter_upwards [EnergyGenerator.gradientSizeLp_ae surface data generator] with point hpoint
  rw [hpoint]
  exact EnergyGenerator.gradientSize_nonneg surface data generator point

theorem norm_le_value_gradient_sum (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : H1 surface data) :
    ‖function‖ ≤ ‖valueMap surface data function‖ + ‖gradientMagnitude surface data function‖ := by
  have hidentity := gradientMagnitude_norm_sq surface data function
  rw [dirichletForm_self] at hidentity
  nlinarith [norm_nonneg function, norm_nonneg (valueMap surface data function),
    norm_nonneg (gradientMagnitude surface data function),
    mul_nonneg (norm_nonneg (valueMap surface data function)) (norm_nonneg (gradientMagnitude surface data function))]

end H1

end

end JSPPenrose.SurfaceEnergy
