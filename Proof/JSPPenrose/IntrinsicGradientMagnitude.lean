module

public import JSPPenrose.IntrinsicScalarSource
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Analysis.Normed.Order.Lattice

/-!
The homogeneous source with coefficient one is the scalar gradient
magnitude on the intrinsic H1 completion. Its squared L2 norm is the
Dirichlet energy. The identities follow from the actual smooth generators
and continuity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicMagnitudeMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicMagnitudeBorelSpace : BorelSpace M := ⟨rfl⟩

namespace IntrinsicH1

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def gradientMagnitude : IntrinsicH1 data domain hcompact → Lp ℝ 2 data.volume :=
  homogeneousSource data hcompact (fun _ => 1) continuous_const

theorem gradientMagnitude_continuous : Continuous (gradientMagnitude data hcompact) :=
  homogeneousSource_continuous data hcompact (fun _ => 1) continuous_const

theorem gradientMagnitude_coe (function : EnergyGenerator data domain hcompact) :
    gradientMagnitude data hcompact function = EnergyGenerator.gradientSizeLp data hcompact function := by
  apply Lp.ext
  filter_upwards [homogeneousSource_coe_ae data hcompact (fun _ => 1) continuous_const function,
    EnergyGenerator.gradientSizeLp_ae data hcompact function] with point hsource hgradient
  change homogeneousSource data hcompact (fun _ => 1) continuous_const function point = _
  rw [hsource, hgradient]
  by_cases hpoint : point ∈ closure domain
  · simp only [indicator_of_mem hpoint, one_mul]
  · rw [indicator_of_notMem hpoint]
    have hgerm : (EnergyGenerator.toSmooth data hcompact function : M → ℝ) =ᶠ[𝓝 point] 0 :=
      generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hcompact function)
        (fun hmember => hpoint (subset_closure hmember))
    have hzero : data.gradient (EnergyGenerator.toSmooth data hcompact function) point = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    change 0 = data.tangentNorm point (data.gradient (EnergyGenerator.toSmooth data hcompact function) point)
    rw [hzero, data.tangentNorm_zero]

theorem gradientMagnitude_norm_sq (function : IntrinsicH1 data domain hcompact) :
    ‖gradientMagnitude data hcompact function‖ ^ 2 = dirichletForm data hcompact function function := by
  refine UniformSpace.Completion.induction_on function
    (isClosed_eq ((gradientMagnitude_continuous data hcompact).norm.pow 2) (by fun_prop)) ?_
  intro generator
  rw [gradientMagnitude_coe, EnergyGenerator.gradientSizeLp_norm_sq, dirichletForm_coe]
  apply integral_congr_ae
  dsimp only [EnergyGenerator.gradientSize, scalarGradientPairingDensity]
  exact Eventually.of_forall fun point =>
    data.tangentNorm_sq point (data.gradient (EnergyGenerator.toSmooth data hcompact generator) point)

theorem gradientMagnitude_nonneg (function : IntrinsicH1 data domain hcompact) :
    ∀ᵐ point ∂data.volume, 0 ≤ gradientMagnitude data hcompact function point := by
  apply (Lp.coeFn_nonneg _).mpr
  refine UniformSpace.Completion.induction_on function
    (isClosed_le continuous_const (gradientMagnitude_continuous data hcompact)) ?_
  intro generator
  apply (Lp.coeFn_nonneg _).mp
  rw [gradientMagnitude_coe]
  filter_upwards [EnergyGenerator.gradientSizeLp_ae data hcompact generator] with point hpoint
  rw [hpoint]
  exact data.tangentNorm_nonneg _ _

theorem gradientMagnitude_zero_off_closure (function : IntrinsicH1 data domain hcompact) :
    ∀ᵐ point ∂data.volume, point ∉ closure domain → gradientMagnitude data hcompact function point = 0 := by
  let restriction : Lp ℝ 2 data.volume →L[ℝ] Lp ℝ 2 (data.volume.restrict (closure domain)ᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (show (1 : ℝ≥0∞) ≠ ⊤ by norm_num)
      (show data.volume.restrict (closure domain)ᶜ ≤ (1 : ℝ≥0∞) • data.volume by
        simpa only [one_smul] using Measure.restrict_le_self)
  have hrestriction (value : Lp ℝ 2 data.volume) :
      (restriction value : M → ℝ) =ᵐ[data.volume.restrict (closure domain)ᶜ] value :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ value
  have hzero : restriction (gradientMagnitude data hcompact function) = 0 := by
    refine UniformSpace.Completion.induction_on function
      (isClosed_eq (restriction.continuous.comp (gradientMagnitude_continuous data hcompact))
        continuous_const) ?_
    intro generator
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hrestriction (gradientMagnitude data hcompact generator),
      ae_restrict_of_ae (homogeneousSource_coe_ae data hcompact (fun _ => 1) continuous_const generator),
      ae_restrict_mem isClosed_closure.measurableSet.compl] with point hrestrict hsource hpoint
    change restriction (gradientMagnitude data hcompact generator) point = 0
    rw [hrestrict]
    change homogeneousSource data hcompact (fun _ => 1) continuous_const generator point = 0
    rw [hsource, indicator_of_notMem hpoint]
  have hvanish : (gradientMagnitude data hcompact function : M → ℝ)
      =ᵐ[data.volume.restrict (closure domain)ᶜ] 0 :=
    (hrestriction (gradientMagnitude data hcompact function)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
  exact (ae_restrict_iff' isClosed_closure.measurableSet.compl).mp hvanish

theorem gradientMagnitude_neg (function : IntrinsicH1 data domain hcompact) :
    gradientMagnitude data hcompact (-function) = gradientMagnitude data hcompact function := by
  refine UniformSpace.Completion.induction_on function
    (isClosed_eq ((gradientMagnitude_continuous data hcompact).comp continuous_neg)
      (gradientMagnitude_continuous data hcompact)) ?_
  intro generator
  rw [← UniformSpace.Completion.coe_neg, gradientMagnitude_coe, gradientMagnitude_coe]
  apply Lp.ext
  filter_upwards [EnergyGenerator.gradientSizeLp_ae data hcompact (-generator),
    EnergyGenerator.gradientSizeLp_ae data hcompact generator] with point hnegative hpositive
  rw [hnegative, hpositive]
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hfunction : (fun other => 0 + (-1 : ℝ) * (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) other) =
      (EnergyGenerator.toSmooth data hcompact (-generator) : M → ℝ) := by
    funext other
    change 0 + (-1 : ℝ) * (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) other =
      -(EnergyGenerator.toSmooth data hcompact generator : M → ℝ) other
    ring
  have hgradient := data.gradient_affine
    ((EnergyGenerator.toSmooth data hcompact generator).property.1.mdifferentiableAt
      (x := point) (by simp)) 0 (-1)
  rw [hfunction] at hgradient
  change data.tangentNorm point (data.gradient (EnergyGenerator.toSmooth data hcompact (-generator)) point) = _
  rw [hgradient, data.tangentNorm_smul]
  norm_num [EnergyGenerator.gradientSize]

theorem gradientMagnitude_smul (scalar : ℝ) (function : IntrinsicH1 data domain hcompact) :
    gradientMagnitude data hcompact (scalar • function) = |scalar| • gradientMagnitude data hcompact function := by
  by_cases hscalar : 0 ≤ scalar
  · simpa only [gradientMagnitude, abs_of_nonneg hscalar] using
      homogeneousSource_nonnegative_smul data hcompact (fun _ => 1) continuous_const scalar hscalar function
  · have hnegative : 0 ≤ -scalar := neg_nonneg.mpr (le_of_not_ge hscalar)
    have hscaled : scalar • function = (-scalar) • (-function) := by simp
    rw [hscaled]
    change homogeneousSource data hcompact (fun _ => 1) continuous_const ((-scalar) • (-function)) = _
    rw [homogeneousSource_nonnegative_smul data hcompact (fun _ => 1) continuous_const
      (-scalar) hnegative (-function)]
    change (-scalar) • gradientMagnitude data hcompact (-function) = _
    rw [gradientMagnitude_neg, abs_of_neg (lt_of_not_ge hscalar)]

theorem homogeneousSource_abs_le_gradientMagnitude
    (drift : M → ℝ) (hdrift : Continuous drift) (bound : ℝ)
    (hdriftBound : ∀ point ∈ closure domain, |drift point| ≤ bound)
    (function : IntrinsicH1 data domain hcompact) :
    ∀ᵐ point ∂data.volume,
      |homogeneousSource data hcompact drift hdrift function point| ≤
        bound * gradientMagnitude data hcompact function point := by
  have horder : |homogeneousSource data hcompact drift hdrift function| ≤
      bound • gradientMagnitude data hcompact function := by
    refine UniformSpace.Completion.induction_on function
      (isClosed_le ((homogeneousSource_continuous data hcompact drift hdrift).sup
        (homogeneousSource_continuous data hcompact drift hdrift).neg)
        ((gradientMagnitude_continuous data hcompact).const_smul bound)) ?_
    intro generator
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_abs (homogeneousSource data hcompact drift hdrift generator),
      Lp.coeFn_smul bound (gradientMagnitude data hcompact generator),
      homogeneousSource_coe_ae data hcompact drift hdrift generator,
      homogeneousSource_coe_ae data hcompact (fun _ => 1) continuous_const generator]
      with point habsolute hscaled hsource hmagnitude
    change |homogeneousSource data hcompact drift hdrift generator| point ≤
      (bound • gradientMagnitude data hcompact generator) point
    rw [habsolute, hscaled, Pi.smul_apply, smul_eq_mul, hsource]
    change |(closure domain).indicator (fun point => drift point *
      EnergyGenerator.gradientSize data hcompact generator point) point| ≤
      bound * homogeneousSource data hcompact (fun _ => 1) continuous_const generator point
    rw [hmagnitude]
    by_cases hpoint : point ∈ closure domain
    · simp only [indicator_of_mem hpoint, one_mul, abs_mul, EnergyGenerator.gradientSize,
        abs_of_nonneg (data.tangentNorm_nonneg point
          (data.gradient (EnergyGenerator.toSmooth data hcompact generator) point))]
      exact mul_le_mul_of_nonneg_right (hdriftBound point hpoint) (data.tangentNorm_nonneg _ _)
    · simp only [indicator_of_notMem hpoint, abs_zero, mul_zero, le_refl]
  filter_upwards [(Lp.coeFn_le _ _).mpr horder,
    Lp.coeFn_abs (homogeneousSource data hcompact drift hdrift function),
    Lp.coeFn_smul bound (gradientMagnitude data hcompact function)] with point hpoint habsolute hscaled
  rw [habsolute, hscaled, Pi.smul_apply, smul_eq_mul] at hpoint
  exact hpoint

theorem exists_homogeneousSource_gradient_bound (drift : M → ℝ) (hdrift : Continuous drift) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ function : IntrinsicH1 data domain hcompact,
      ∀ᵐ point ∂data.volume,
        |homogeneousSource data hcompact drift hdrift function point| ≤
          bound * gradientMagnitude data hcompact function point := by
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hdrift.continuousOn
  refine ⟨max 0 bound, le_max_left _ _, fun function => ?_⟩
  apply homogeneousSource_abs_le_gradientMagnitude data hcompact drift hdrift (max 0 bound)
  intro point hpoint
  have hpointBound : |drift point| ≤ bound := by
    simpa only [Real.norm_eq_abs] using hbound point hpoint
  exact hpointBound.trans (le_max_right _ _)

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
