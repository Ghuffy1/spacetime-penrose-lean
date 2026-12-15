module

public import JSPPenrose.ManifoldAEConstancy
public import JSPPenrose.IntrinsicCoordinateEnergy
public import Mathlib.Analysis.InnerProductSpace.Completion
public import EllipticPdes.Sobolev.Graph

/-!
The intrinsic H1 scalar product on the actual smooth mixed-boundary
generators. Its completion is a Hilbert space with a bounded global L2
value map. The Dirichlet form is the H1 scalar product minus its value
scalar product, so it agrees with the metric gradient integral on every
pair of smooth generators.

Compactness, a gradient Poincare inequality and nonlinear solvability on
this completion are subsequent obligations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicScalarEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicScalarEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

def scalarGradientPairingDensity (data : SmoothInitialData M)
    (first second : M → ℝ) (point : M) : ℝ :=
  data.metric.inner point (data.gradient first point) (data.gradient second point)

def scalarEnergyPairingDensity (data : SmoothInitialData M)
    (first second : M → ℝ) (point : M) : ℝ :=
  first point * second point + scalarGradientPairingDensity data first second point

theorem scalarGradientPairingDensity_continuous (data : SmoothInitialData M)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) :
    Continuous (scalarGradientPairingDensity data first second) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (scalarGradientPairingDensity data first second) := by
    intro point
    exact (data.gradient_smooth (hfirst.contMDiffAt (x := point))).inner_bundle
      (data.gradient_smooth (hsecond.contMDiffAt (x := point)))
  exact hsmooth.continuous

theorem scalarGradientPairingDensity_support (data : SmoothInitialData M)
    (first second : M → ℝ) :
    tsupport (scalarGradientPairingDensity data first second) ⊆ tsupport first := by
  apply closure_minimal
  · intro point hpoint
    by_contra houtside
    have hgerm : first =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp houtside
    have hgradient : data.gradient first point = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) :=
        ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    exact hpoint (by simp only [scalarGradientPairingDensity, hgradient, map_zero, zero_apply])
  · exact isClosed_tsupport first

theorem scalarGradientPairingDensity_integrable (data : SmoothInitialData M)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    (hsupport : HasCompactSupport first) :
    Integrable (scalarGradientPairingDensity data first second) data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (scalarGradientPairingDensity_continuous data first second hfirst hsecond).integrable_of_hasCompactSupport
      (hsupport.of_isClosed_subset (isClosed_tsupport _)
        (scalarGradientPairingDensity_support data first second))

theorem scalarEnergyPairingDensity_integrable (data : SmoothInitialData M)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    (hsupport : HasCompactSupport first) :
    Integrable (scalarEnergyPairingDensity data first second) data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  have hvalue : Integrable (fun point => first point * second point) data.volume :=
    (hfirst.continuous.mul hsecond.continuous).integrable_of_hasCompactSupport
      hsupport.mul_right
  exact hvalue.add (scalarGradientPairingDensity_integrable data first second hfirst hsecond hsupport)

def scalarEnergyPairing (data : SmoothInitialData M)
    (first second : M → ℝ) : ℝ :=
  ∫ point, scalarEnergyPairingDensity data first second point ∂data.volume

theorem scalarEnergyPairing_self (data : SmoothInitialData M) (function : M → ℝ) :
    scalarEnergyPairing data function function = data.scalarH1Energy function := by
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    simp only [scalarEnergyPairingDensity, scalarGradientPairingDensity,
      SmoothInitialData.scalarH1Density, ← data.tangentNorm_sq, pow_two]

theorem scalarEnergyPairing_comm (data : SmoothInitialData M) (first second : M → ℝ) :
    scalarEnergyPairing data first second = scalarEnergyPairing data second first := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change first point * second point +
      inner ℝ (data.gradient first point) (data.gradient second point) = _
    rw [real_inner_comm, mul_comm (first point)]
    rfl

variable {domain : Set M}

theorem scalarEnergyPairing_add_left (data : SmoothInitialData M)
    (hcompact : IsCompact (closure domain)) (first second third : smoothGenerators domain) :
    scalarEnergyPairing data (first + second) third =
      scalarEnergyPairing data first third + scalarEnergyPairing data second third := by
  have hgradient (point : M) :
      data.gradient (first + second : smoothGenerators domain) point =
        data.gradient first point + data.gradient second point := by
    let : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    change data.gradient ((first : M → ℝ) + (second : M → ℝ)) point = _
    unfold SmoothInitialData.gradient
    rw [mvfderiv_add (first.property.1.mdifferentiableAt (by simp))
      (second.property.1.mdifferentiableAt (by simp)), map_add]
  have hdensity : scalarEnergyPairingDensity data (first + second) third =
      fun point => scalarEnergyPairingDensity data first third point +
        scalarEnergyPairingDensity data second third point := by
    funext point
    change ((first : M → ℝ) point + (second : M → ℝ) point) * (third : M → ℝ) point +
      data.metric.inner point (data.gradient (first + second : smoothGenerators domain) point)
        (data.gradient third point) = _
    rw [hgradient]
    simp only [map_add, add_apply, scalarEnergyPairingDensity, scalarGradientPairingDensity]
    ring
  rw [scalarEnergyPairing, hdensity,
    integral_add
      (scalarEnergyPairingDensity_integrable data first third first.property.1 third.property.1
        (generator_compact_support hcompact first))
      (scalarEnergyPairingDensity_integrable data second third second.property.1 third.property.1
        (generator_compact_support hcompact second))]
  rfl

theorem scalarEnergyPairing_smul_left (data : SmoothInitialData M)
    (scalar : ℝ) (first second : smoothGenerators domain) :
    scalarEnergyPairing data (scalar • first) second = scalar * scalarEnergyPairing data first second := by
  have hgradient (point : M) : data.gradient (scalar • first : smoothGenerators domain) point =
      scalar • data.gradient first point := by
    change data.gradient (fun point => scalar * (first : M → ℝ) point) point = _
    simpa only [zero_add] using
      data.gradient_affine (first.property.1.mdifferentiableAt (by simp)) 0 scalar
  have hdensity : scalarEnergyPairingDensity data (scalar • first) second =
      fun point => scalar * scalarEnergyPairingDensity data first second point := by
    funext point
    change (scalar * (first : M → ℝ) point) * (second : M → ℝ) point +
      data.metric.inner point (data.gradient (scalar • first : smoothGenerators domain) point)
        (data.gradient second point) = _
    rw [hgradient]
    simp only [map_smul, smul_apply, smul_eq_mul, scalarEnergyPairingDensity,
      scalarGradientPairingDensity]
    ring
  rw [scalarEnergyPairing, hdensity, integral_const_mul]
  rfl

theorem scalarEnergyPairing_nonneg (data : SmoothInitialData M) (function : M → ℝ) :
    0 ≤ scalarEnergyPairing data function function := by
  rw [scalarEnergyPairing_self, SmoothInitialData.scalarH1Energy]
  exact integral_nonneg fun point => data.scalarH1Density_nonneg function point

theorem scalarEnergyPairing_definite (data : SmoothInitialData M)
    (hcompact : IsCompact (closure domain)) (function : smoothGenerators domain)
    (hzero : scalarEnergyPairing data function function = 0) : function = 0 := by
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have hintegrable := data.scalarH1Density_integrable function function.property.1
    (generator_compact_support hcompact function)
  have henergy : (data.scalarH1Density function) =ᵐ[data.volume] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun point => data.scalarH1Density_nonneg function point) hintegrable).mp
        (by simpa only [scalarEnergyPairing_self, SmoothInitialData.scalarH1Energy] using hzero)
  have hfunction : (function : M → ℝ) =ᵐ[data.volume] 0 := by
    filter_upwards [henergy] with point hpoint
    have hsquare : (function : M → ℝ) point ^ 2 = 0 := by
      have hnonnegative := sq_nonneg (data.tangentNorm point (data.gradient function point))
      change (function : M → ℝ) point ^ 2 +
        data.tangentNorm point (data.gradient function point) ^ 2 = 0 at hpoint
      nlinarith [sq_nonneg ((function : M → ℝ) point)]
    exact sq_eq_zero_iff.mp hsquare
  exact Subtype.ext (MeasureTheory.Measure.eq_of_ae_eq hfunction function.property.1.continuous continuous_const)

/-- The type synonym equips the smooth generators with their intrinsic H1 norm. -/
def EnergyGenerator (data : SmoothInitialData M) (domain : Set M)
    (_hcompact : IsCompact (closure domain)) : Type _ := ↥(smoothGenerators domain)
deriving AddCommGroup, Module ℝ

namespace EnergyGenerator

variable (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))

def toSmooth (function : EnergyGenerator data domain hcompact) : smoothGenerators domain := function

instance energyCore : InnerProductSpace.Core ℝ (EnergyGenerator data domain hcompact) where
  inner first second := scalarEnergyPairing data (toSmooth data hcompact first) (toSmooth data hcompact second)
  conj_inner_symm first second := by
    simpa using scalarEnergyPairing_comm data (toSmooth data hcompact second) (toSmooth data hcompact first)
  re_inner_nonneg function := scalarEnergyPairing_nonneg data (toSmooth data hcompact function)
  add_left first second third := scalarEnergyPairing_add_left data hcompact
    (toSmooth data hcompact first) (toSmooth data hcompact second) (toSmooth data hcompact third)
  smul_left first second scalar := by
    change scalarEnergyPairing data
      (scalar • (toSmooth data hcompact first : M → ℝ)) (toSmooth data hcompact second) = _
    exact scalarEnergyPairing_smul_left data scalar
      (toSmooth data hcompact first) (toSmooth data hcompact second)
  definite function hzero := scalarEnergyPairing_definite data hcompact (toSmooth data hcompact function) hzero

instance energyNormedAddCommGroup : NormedAddCommGroup (EnergyGenerator data domain hcompact) :=
  (energyCore data hcompact).toNormedAddCommGroup

instance energyInnerProductSpace : InnerProductSpace ℝ (EnergyGenerator data domain hcompact) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (EnergyGenerator data domain hcompact))

theorem norm_sq (function : EnergyGenerator data domain hcompact) :
    ‖function‖ ^ 2 = data.scalarH1Energy (toSmooth data hcompact function) := by
  rw [← real_inner_self_eq_norm_sq]
  change scalarEnergyPairing data (toSmooth data hcompact function)
    (toSmooth data hcompact function) = _
  exact scalarEnergyPairing_self data (toSmooth data hcompact function)

theorem value_memLp (function : EnergyGenerator data domain hcompact) :
    MemLp (toSmooth data hcompact function : M → ℝ) 2 data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (toSmooth data hcompact function).property.1.continuous.memLp_of_hasCompactSupport
    (generator_compact_support hcompact (toSmooth data hcompact function))

def valueLp (function : EnergyGenerator data domain hcompact) : Lp ℝ 2 data.volume :=
  (value_memLp data hcompact function).toLp (toSmooth data hcompact function)

theorem valueLp_ae (function : EnergyGenerator data domain hcompact) :
    (valueLp data hcompact function : M → ℝ) =ᵐ[data.volume]
      (toSmooth data hcompact function : M → ℝ) :=
  (value_memLp data hcompact function).coeFn_toLp

theorem valueLp_norm_sq (function : EnergyGenerator data domain hcompact) :
    ‖valueLp data hcompact function‖ ^ 2 =
      ∫ point, (toSmooth data hcompact function : M → ℝ) point ^ 2 ∂data.volume := by
  rw [← real_inner_self_eq_norm_sq, valueLp, EllipticPdes.H1Graph.inner_toLp_toLp]
  simp only [Real.inner_apply, pow_two]

theorem valueLp_norm_le (function : EnergyGenerator data domain hcompact) :
    ‖valueLp data hcompact function‖ ≤ ‖function‖ := by
  let hfunction := toSmooth data hcompact function
  have hvalueIntegrable : Integrable (fun point => (hfunction : M → ℝ) point ^ 2)
      data.volume := by
    exact (value_memLp data hcompact function).integrable_sq
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [valueLp_norm_sq, norm_sq, SmoothInitialData.scalarH1Energy]
  exact integral_mono hvalueIntegrable
    (data.scalarH1Density_integrable hfunction hfunction.property.1
      (generator_compact_support hcompact hfunction))
    (fun point => le_add_of_nonneg_right (sq_nonneg _))

def valueLinear : EnergyGenerator data domain hcompact →ₗ[ℝ] Lp ℝ 2 data.volume where
  toFun := valueLp data hcompact
  map_add' first second := by
    apply Lp.ext
    filter_upwards [valueLp_ae data hcompact (first + second), valueLp_ae data hcompact first,
      valueLp_ae data hcompact second, Lp.coeFn_add (valueLp data hcompact first)
        (valueLp data hcompact second)] with point hsum hfirst hsecond hadd
    rw [hadd, Pi.add_apply, hsum, hfirst, hsecond]
    rfl
  map_smul' scalar function := by
    apply Lp.ext
    filter_upwards [valueLp_ae data hcompact (scalar • function),
      valueLp_ae data hcompact function, Lp.coeFn_smul scalar (valueLp data hcompact function)]
      with point hscaled hvalue hsmul
    change valueLp data hcompact (scalar • function) point =
      (scalar • valueLp data hcompact function) point
    rw [hsmul, Pi.smul_apply, hscaled, hvalue]
    rfl

def valueMap : EnergyGenerator data domain hcompact →L[ℝ] Lp ℝ 2 data.volume :=
  (valueLinear data hcompact).mkContinuous 1 (fun function => by
    change ‖valueLp data hcompact function‖ ≤ 1 * ‖function‖
    rw [one_mul]
    exact valueLp_norm_le data hcompact function)

theorem valueMap_norm_le (function : EnergyGenerator data domain hcompact) :
    ‖valueMap data hcompact function‖ ≤ ‖function‖ := by
  change ‖valueLp data hcompact function‖ ≤ ‖function‖
  exact valueLp_norm_le data hcompact function

theorem inner_eq_integral (first second : EnergyGenerator data domain hcompact) :
    inner ℝ first second = scalarEnergyPairing data
      (toSmooth data hcompact first) (toSmooth data hcompact second) := by
  change scalarEnergyPairing data (toSmooth data hcompact first)
    (toSmooth data hcompact second) = _
  rfl

end EnergyGenerator

/-- Completion with respect to the intrinsic metric H1 energy. -/
abbrev IntrinsicH1 (data : SmoothInitialData M) (domain : Set M)
    (hcompact : IsCompact (closure domain)) :=
  UniformSpace.Completion (EnergyGenerator data domain hcompact)

namespace IntrinsicH1

variable (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))

def valueMap : IntrinsicH1 data domain hcompact →L[ℝ] Lp ℝ 2 data.volume :=
  (EnergyGenerator.valueMap data hcompact).fromCompletion

theorem valueMap_coe (function : EnergyGenerator data domain hcompact) :
    valueMap data hcompact function = EnergyGenerator.valueLp data hcompact function := by
  change (EnergyGenerator.valueMap data hcompact).fromCompletion function = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem valueMap_norm_le (function : IntrinsicH1 data domain hcompact) :
    ‖valueMap data hcompact function‖ ≤ ‖function‖ := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [valueMap_coe, UniformSpace.Completion.norm_coe] using
      EnergyGenerator.valueLp_norm_le data hcompact generator

def dirichletForm : IntrinsicH1 data domain hcompact →L[ℝ]
    IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (valueMap data hcompact) (valueMap data hcompact)

theorem dirichletForm_apply (first second : IntrinsicH1 data domain hcompact) :
    dirichletForm data hcompact first second = inner ℝ first second -
      inner ℝ (valueMap data hcompact first) (valueMap data hcompact second) := rfl

theorem dirichletForm_self (function : IntrinsicH1 data domain hcompact) :
    dirichletForm data hcompact function function =
      ‖function‖ ^ 2 - ‖valueMap data hcompact function‖ ^ 2 := by
  rw [dirichletForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem dirichletForm_nonneg (function : IntrinsicH1 data domain hcompact) :
    0 ≤ dirichletForm data hcompact function function := by
  rw [dirichletForm_self]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (valueMap_norm_le data hcompact function))

theorem dirichletForm_coe (first second : EnergyGenerator data domain hcompact) :
    dirichletForm data hcompact (first : IntrinsicH1 data domain hcompact) second =
      ∫ point, scalarGradientPairingDensity data (EnergyGenerator.toSmooth data hcompact first)
        (EnergyGenerator.toSmooth data hcompact second) point ∂data.volume := by
  rw [dirichletForm_apply, UniformSpace.Completion.inner_coe, valueMap_coe, valueMap_coe,
    EnergyGenerator.inner_eq_integral, EnergyGenerator.valueLp,
    EnergyGenerator.valueLp, EllipticPdes.H1Graph.inner_toLp_toLp]
  let hfirst := EnergyGenerator.toSmooth data hcompact first
  let hsecond := EnergyGenerator.toSmooth data hcompact second
  have hvalue : Integrable (fun point => (hfirst : M → ℝ) point * (hsecond : M → ℝ) point) data.volume := by
    let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
    exact (hfirst.property.1.continuous.mul hsecond.property.1.continuous).integrable_of_hasCompactSupport
      (generator_compact_support hcompact hfirst).mul_right
  have hgradient := scalarGradientPairingDensity_integrable data hfirst hsecond
    hfirst.property.1 hsecond.property.1 (generator_compact_support hcompact hfirst)
  simp only [scalarEnergyPairing, scalarEnergyPairingDensity, Real.inner_apply]
  change (∫ point, (hfirst : M → ℝ) point * (hsecond : M → ℝ) point +
    scalarGradientPairingDensity data hfirst (hsecond : M → ℝ) point ∂data.volume) -
    (∫ point, (hfirst : M → ℝ) point * (hsecond : M → ℝ) point ∂data.volume) = _
  rw [integral_add hvalue hgradient, add_sub_cancel_left]

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
