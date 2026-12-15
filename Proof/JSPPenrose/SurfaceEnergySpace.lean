module

public import JSPPenrose.SurfaceAreaPositivity
public import JSPPenrose.SurfaceGreenIntegrand
public import Mathlib.Analysis.InnerProductSpace.Completion
public import EllipticPdes.Sobolev.Graph

/-!
The intrinsic H1 completion of all smooth functions on an actual compact
embedded surface, with its L2 value map and metric Dirichlet form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩

def smoothFunctions (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] :
    Submodule ℝ (S → ℝ) where
  carrier := {function | ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function}
  zero_mem' := contMDiff_const
  add_mem' {first second} hfirst hsecond := hfirst.add hsecond
  smul_mem' := by
    intro scalar function hfunction
    exact contMDiff_const.mul hfunction

private theorem smoothFunctions_smooth (function : smoothFunctions S) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (function : S → ℝ) := function.property

def gradientPairing (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : S → ℝ) (point : S) : ℝ :=
  surface.inducedMetric data point (surface.surfaceGradient data first point)
    (surface.surfaceGradient data second point)

def energyDensity (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : S → ℝ) (point : S) : ℝ :=
  first point * second point + gradientPairing surface data first second point

def energyPairing (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : S → ℝ) : ℝ :=
  ∫ point, energyDensity surface data first second point ∂surface.inducedAreaMeasure data

theorem gradientPairing_continuous (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : smoothFunctions S) : Continuous (gradientPairing surface data first second) := by
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (gradientPairing surface data first second) := by
    intro point
    exact surface.contMDiffAt_inducedMetric_apply data
      (surface.surfaceGradient_smoothAt data ((smoothFunctions_smooth first).contMDiffAt (x := point)))
      (surface.surfaceGradient_smoothAt data ((smoothFunctions_smooth second).contMDiffAt (x := point)))
  exact hsmooth.continuous

theorem gradientPairing_integrable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : smoothFunctions S) :
    Integrable (gradientPairing surface data first second) (surface.inducedAreaMeasure data) :=
  surface.continuous_integrable_inducedArea data (gradientPairing_continuous surface data first second)

theorem energyDensity_integrable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : smoothFunctions S) :
    Integrable (energyDensity surface data first second) (surface.inducedAreaMeasure data) := by
  apply surface.continuous_integrable_inducedArea data
  exact ((smoothFunctions_smooth first).continuous.mul (smoothFunctions_smooth second).continuous).add
    (gradientPairing_continuous surface data first second)

theorem energyPairing_comm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : S → ℝ) :
    energyPairing surface data first second = energyPairing surface data second first := by
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change first point * second point + surface.inducedMetric data point
      (surface.surfaceGradient data first point) (surface.surfaceGradient data second point) = _
    rw [surface.inducedMetric_symmetric, mul_comm (first point)]
    rfl

theorem energyPairing_add_left (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second third : smoothFunctions S) :
    energyPairing surface data (first + second) third =
      energyPairing surface data first third + energyPairing surface data second third := by
  have hdensity : energyDensity surface data (first + second) third =
      (fun point => energyDensity surface data first third point +
        energyDensity surface data second third point) := by
    funext point
    change ((first : S → ℝ) point + (second : S → ℝ) point) * (third : S → ℝ) point +
      surface.inducedMetric data point (surface.surfaceGradient data
        ((first : S → ℝ) + (second : S → ℝ)) point) (surface.surfaceGradient data third point) = _
    rw [surface.surfaceGradient_add data ((smoothFunctions_smooth first).mdifferentiableAt (by simp))
      ((smoothFunctions_smooth second).mdifferentiableAt (by simp))]
    simp only [map_add, add_apply, energyDensity, gradientPairing, Pi.add_apply]
    ring
  rw [energyPairing, hdensity,
    integral_add (energyDensity_integrable surface data first third)
      (energyDensity_integrable surface data second third)]
  rfl

theorem energyPairing_smul_left (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scalar : ℝ) (first second : smoothFunctions S) :
    energyPairing surface data (scalar • first) second =
      scalar * energyPairing surface data first second := by
  have hgradient (point : S) : surface.surfaceGradient data (scalar • first : smoothFunctions S) point =
      scalar • surface.surfaceGradient data first point := by
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    change surface.surfaceGradient data ((fun _ : S => scalar) * (first : S → ℝ)) point = _
    unfold EmbeddedSurface.surfaceGradient
    rw [mvfderiv_mul mdifferentiableAt_const ((smoothFunctions_smooth first).mdifferentiableAt (by simp)),
      mvfderiv_const, smul_zero, add_zero, map_smul]
  have hdensity : energyDensity surface data (scalar • first) second =
      fun point => scalar * energyDensity surface data first second point := by
    funext point
    change (scalar * (first : S → ℝ) point) * (second : S → ℝ) point +
      surface.inducedMetric data point (surface.surfaceGradient data (scalar • first : smoothFunctions S) point)
        (surface.surfaceGradient data second point) = _
    rw [hgradient]
    simp only [map_smul, smul_apply, smul_eq_mul, energyDensity, gradientPairing]
    ring
  rw [energyPairing, hdensity, integral_const_mul]
  rfl

theorem energyPairing_nonneg (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) : 0 ≤ energyPairing surface data function function := by
  apply integral_nonneg
  intro point
  exact add_nonneg (mul_self_nonneg (function point))
    (surface.surfaceGradient_energy_nonneg data function point)

theorem energyPairing_definite (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : smoothFunctions S) (hzero : energyPairing surface data function function = 0) :
    function = 0 := by
  letI : Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) :=
    surface.inducedAreaMeasure_isOpenPosMeasure data
  have henergy : energyDensity surface data function function =ᵐ[surface.inducedAreaMeasure data] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun point => add_nonneg (mul_self_nonneg ((function : S → ℝ) point))
        (surface.surfaceGradient_energy_nonneg data function point))
      (energyDensity_integrable surface data function function)).mp hzero
  have hfunction : (function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] 0 := by
    filter_upwards [henergy] with point hpoint
    have hpositive := surface.surfaceGradient_energy_nonneg data function point
    change (function : S → ℝ) point * (function : S → ℝ) point +
      gradientPairing surface data function function point = 0 at hpoint
    have hsquare : (function : S → ℝ) point ^ 2 = 0 := by
      change 0 ≤ gradientPairing surface data function function point at hpositive
      nlinarith [sq_nonneg ((function : S → ℝ) point)]
    exact sq_eq_zero_iff.mp hsquare
  exact Subtype.ext (Measure.eq_of_ae_eq hfunction (smoothFunctions_smooth function).continuous continuous_const)

/-- Smooth functions with their intrinsic H1 norm. -/
def EnergyGenerator (surface : EmbeddedSurface M S) (data : SmoothInitialData M) : Type _ :=
  ↥(smoothFunctions S)
deriving AddCommGroup, Module ℝ

namespace EnergyGenerator

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)

def toSmooth (function : EnergyGenerator surface data) : smoothFunctions S := function

instance energyCore : InnerProductSpace.Core ℝ (EnergyGenerator surface data) where
  inner first second := energyPairing surface data (toSmooth surface data first) (toSmooth surface data second)
  conj_inner_symm first second := by
    simpa using energyPairing_comm surface data (toSmooth surface data second) (toSmooth surface data first)
  re_inner_nonneg function := energyPairing_nonneg surface data (toSmooth surface data function)
  add_left first second third := energyPairing_add_left surface data
    (toSmooth surface data first) (toSmooth surface data second) (toSmooth surface data third)
  smul_left first second scalar := by
    change energyPairing surface data
      (scalar • (toSmooth surface data first : S → ℝ)) (toSmooth surface data second) = _
    exact energyPairing_smul_left surface data scalar (toSmooth surface data first) (toSmooth surface data second)
  definite function hzero := energyPairing_definite surface data (toSmooth surface data function) hzero

instance energyNormedAddCommGroup : NormedAddCommGroup (EnergyGenerator surface data) :=
  (energyCore surface data).toNormedAddCommGroup

instance energyInnerProductSpace : InnerProductSpace ℝ (EnergyGenerator surface data) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (EnergyGenerator surface data))

theorem norm_sq (function : EnergyGenerator surface data) :
    ‖function‖ ^ 2 = energyPairing surface data (toSmooth surface data function) (toSmooth surface data function) := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

theorem value_memLp (function : EnergyGenerator surface data) :
    MemLp (toSmooth surface data function : S → ℝ) 2 (surface.inducedAreaMeasure data) := by
  letI : IsFiniteMeasure (surface.inducedAreaMeasure data) :=
    ⟨surface.inducedAreaMeasure_univ_lt_top data⟩
  obtain ⟨bound, hbound⟩ := isCompact_univ.exists_bound_of_continuousOn
    (smoothFunctions_smooth (toSmooth surface data function)).continuous.continuousOn
  exact MemLp.of_bound (smoothFunctions_smooth (toSmooth surface data function)).continuous.aestronglyMeasurable bound
    (Eventually.of_forall fun point => hbound point (mem_univ point))

def valueLp (function : EnergyGenerator surface data) : Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (value_memLp surface data function).toLp (toSmooth surface data function)

theorem valueLp_ae (function : EnergyGenerator surface data) :
    (valueLp surface data function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      (toSmooth surface data function : S → ℝ) :=
  (value_memLp surface data function).coeFn_toLp

theorem valueLp_norm_sq (function : EnergyGenerator surface data) :
    ‖valueLp surface data function‖ ^ 2 =
      ∫ point, (toSmooth surface data function : S → ℝ) point ^ 2 ∂surface.inducedAreaMeasure data := by
  rw [← real_inner_self_eq_norm_sq, valueLp, EllipticPdes.H1Graph.inner_toLp_toLp]
  simp only [Real.inner_apply, pow_two]

theorem valueLp_norm_le (function : EnergyGenerator surface data) :
    ‖valueLp surface data function‖ ≤ ‖function‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [valueLp_norm_sq, norm_sq, energyPairing]
  apply integral_mono (value_memLp surface data function).integrable_sq
    (energyDensity_integrable surface data (toSmooth surface data function) (toSmooth surface data function))
  intro point
  change (toSmooth surface data function : S → ℝ) point ^ 2 ≤
    (toSmooth surface data function : S → ℝ) point * (toSmooth surface data function : S → ℝ) point +
      gradientPairing surface data (toSmooth surface data function) (toSmooth surface data function) point
  rw [pow_two]
  exact le_add_of_nonneg_right (surface.surfaceGradient_energy_nonneg data _ point)

def valueLinear : EnergyGenerator surface data →ₗ[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) where
  toFun := valueLp surface data
  map_add' first second := by
    apply Lp.ext
    filter_upwards [valueLp_ae surface data (first + second), valueLp_ae surface data first,
      valueLp_ae surface data second, Lp.coeFn_add (valueLp surface data first)
        (valueLp surface data second)] with point hsum hfirst hsecond hadd
    rw [hadd, Pi.add_apply, hsum, hfirst, hsecond]
    rfl
  map_smul' scalar function := by
    apply Lp.ext
    filter_upwards [valueLp_ae surface data (scalar • function), valueLp_ae surface data function,
      Lp.coeFn_smul scalar (valueLp surface data function)] with point hscaled hvalue hsmul
    change valueLp surface data (scalar • function) point = (scalar • valueLp surface data function) point
    rw [hsmul, Pi.smul_apply, hscaled, hvalue]
    rfl

def valueMap : EnergyGenerator surface data →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (valueLinear surface data).mkContinuous 1 (by
    intro function
    change ‖valueLp surface data function‖ ≤ 1 * ‖function‖
    simpa only [one_mul] using valueLp_norm_le surface data function)

end EnergyGenerator

/-- Completion of the smooth intrinsic surface H1 norm. -/
abbrev H1 (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :=
  UniformSpace.Completion (EnergyGenerator surface data)

namespace H1

variable (surface : EmbeddedSurface M S) (data : SmoothInitialData M)

def valueMap : H1 surface data →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (EnergyGenerator.valueMap surface data).fromCompletion

theorem valueMap_coe (function : EnergyGenerator surface data) :
    valueMap surface data function = EnergyGenerator.valueLp surface data function := by
  change (EnergyGenerator.valueMap surface data).fromCompletion function = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem valueMap_norm_le (function : H1 surface data) :
    ‖valueMap surface data function‖ ≤ ‖function‖ := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [valueMap_coe, UniformSpace.Completion.norm_coe] using
      EnergyGenerator.valueLp_norm_le surface data generator

def dirichletForm : H1 surface data →L[ℝ] H1 surface data →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (valueMap surface data) (valueMap surface data)

theorem dirichletForm_apply (first second : H1 surface data) :
    dirichletForm surface data first second = inner ℝ first second -
      inner ℝ (valueMap surface data first) (valueMap surface data second) := rfl

theorem dirichletForm_self (function : H1 surface data) :
    dirichletForm surface data function function =
      ‖function‖ ^ 2 - ‖valueMap surface data function‖ ^ 2 := by
  rw [dirichletForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem dirichletForm_nonneg (function : H1 surface data) :
    0 ≤ dirichletForm surface data function function := by
  rw [dirichletForm_self]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (valueMap_norm_le surface data function))

theorem dirichletForm_coe (first second : EnergyGenerator surface data) :
    dirichletForm surface data (first : H1 surface data) second =
      ∫ point, gradientPairing surface data (EnergyGenerator.toSmooth surface data first)
        (EnergyGenerator.toSmooth surface data second) point ∂surface.inducedAreaMeasure data := by
  rw [dirichletForm_apply, UniformSpace.Completion.inner_coe, valueMap_coe, valueMap_coe]
  change energyPairing surface data (EnergyGenerator.toSmooth surface data first)
      (EnergyGenerator.toSmooth surface data second) -
    inner ℝ (EnergyGenerator.valueLp surface data first) (EnergyGenerator.valueLp surface data second) = _
  rw [EnergyGenerator.valueLp, EnergyGenerator.valueLp, EllipticPdes.H1Graph.inner_toLp_toLp]
  have hvalue : Integrable
      (fun point : S => (EnergyGenerator.toSmooth surface data first : S → ℝ) point *
        (EnergyGenerator.toSmooth surface data second : S → ℝ) point) (surface.inducedAreaMeasure data) :=
    surface.continuous_integrable_inducedArea data
      ((smoothFunctions_smooth (EnergyGenerator.toSmooth surface data first)).continuous.mul
        (smoothFunctions_smooth (EnergyGenerator.toSmooth surface data second)).continuous)
  have hgradient := gradientPairing_integrable surface data
    (EnergyGenerator.toSmooth surface data first) (EnergyGenerator.toSmooth surface data second)
  simp only [energyPairing, energyDensity, Real.inner_apply]
  rw [integral_add hvalue hgradient, add_sub_cancel_left]

end H1

end

end JSPPenrose.SurfaceEnergy
