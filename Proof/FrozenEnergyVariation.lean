import FrozenVariationalStability
import JSPPenrose.ContinuousIntrinsicCompactLoad

/-! Variation estimates for the physical bulk, drift and principal tensor on one cut. -/
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance weightedStabilityMeasurableSpace : MeasurableSpace M := borel M
local instance weightedStabilityBorelSpace : BorelSpace M := ⟨rfl⟩

namespace ContinuousIntrinsicWeightedCoefficient

variable {data : SmoothInitialData M} {domain : Set M} (hcompact : IsCompact (closure domain))

private theorem pairing_sub_bound
    (first second : ContinuousIntrinsicWeightedCoefficient data domain)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hvariation : ∀ point ∈ domain, ∀ left right : SpatialTangent point,
      |4 * first.weight point * first.tensor point left right -
        4 * second.weight point * second.tensor point left right| ≤
          bound * data.tangentNorm point left * data.tangentNorm point right)
    (left right : EnergyGenerator data domain hcompact) :
    |first.pairing hcompact left right - second.pairing hcompact left right| ≤
      bound * ‖left‖ * ‖right‖ := by
  let difference := fun point => first.density (EnergyGenerator.toSmooth data hcompact left)
      (EnergyGenerator.toSmooth data hcompact right) point -
    second.density (EnergyGenerator.toSmooth data hcompact left)
      (EnergyGenerator.toSmooth data hcompact right) point
  have hdifference := (first.density_integrable hcompact left right).sub
    (second.density_integrable hcompact left right)
  have hproduct := (EnergyGenerator.gradientSize_memLp data hcompact left).integrable_mul
    (EnergyGenerator.gradientSize_memLp data hcompact right)
  have hpointwise (point : M) : |difference point| ≤
      bound * EnergyGenerator.gradientSize data hcompact left point *
        EnergyGenerator.gradientSize data hcompact right point := by
    by_cases hp : point ∈ domain
    · exact hvariation point hp _ _
    · have hgerm := generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hcompact left) hp
      have hzero : data.gradient (EnergyGenerator.toSmooth data hcompact left) point = 0 := by
        rw [data.gradient_eq_of_eventuallyEq hgerm]
        let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
        unfold SmoothInitialData.gradient
        simp only [mvfderiv_zero, map_zero]
      simp only [difference, density, hzero, map_zero, zero_apply,
        mul_zero, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hbound (data.tangentNorm_nonneg _ _)) (data.tangentNorm_nonneg _ _)
  have hproductIntegral : (∫ point,
      EnergyGenerator.gradientSize data hcompact left point *
        EnergyGenerator.gradientSize data hcompact right point ∂data.volume) =
      inner ℝ (EnergyGenerator.gradientSizeLp data hcompact left)
        (EnergyGenerator.gradientSizeLp data hcompact right) := by
    simpa only [EnergyGenerator.gradientSizeLp, Real.inner_apply] using
      (EllipticPdes.H1Graph.inner_toLp_toLp
        (EnergyGenerator.gradientSize_memLp data hcompact left)
        (EnergyGenerator.gradientSize_memLp data hcompact right)).symm
  have hpairing : first.pairing hcompact left right - second.pairing hcompact left right =
      ∫ point, difference point ∂data.volume :=
    (integral_sub (first.density_integrable hcompact left right)
      (second.density_integrable hcompact left right)).symm
  rw [hpairing]
  calc
    _ ≤ ∫ point, |difference point| ∂data.volume := abs_integral_le_integral_abs
    _ ≤ ∫ point, bound * EnergyGenerator.gradientSize data hcompact left point *
        EnergyGenerator.gradientSize data hcompact right point ∂data.volume := by
      apply integral_mono (by simpa only [difference,Pi.sub_apply,Real.norm_eq_abs] using hdifference.norm)
        (by simpa only [Pi.mul_apply, mul_assoc] using hproduct.const_mul bound)
      exact hpointwise
    _ = bound * inner ℝ (EnergyGenerator.gradientSizeLp data hcompact left)
        (EnergyGenerator.gradientSizeLp data hcompact right) := by
      rw [← hproductIntegral, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by ring
    _ ≤ bound * (‖EnergyGenerator.gradientSizeLp data hcompact left‖ *
        ‖EnergyGenerator.gradientSizeLp data hcompact right‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hbound
    _ ≤ bound * (‖left‖ * ‖right‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (EnergyGenerator.gradientSizeLp_norm_le data hcompact left)
          (EnergyGenerator.gradientSizeLp_norm_le data hcompact right) (norm_nonneg _) (norm_nonneg _)) hbound
    _ = bound * ‖left‖ * ‖right‖ := (mul_assoc _ _ _).symm

theorem form_difference_le
    (first second : ContinuousIntrinsicWeightedCoefficient data domain)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hvariation : ∀ point ∈ domain, ∀ left right : SpatialTangent point,
      |4 * first.weight point * first.tensor point left right -
        4 * second.weight point * second.tensor point left right| ≤
          bound * data.tangentNorm point left * data.tangentNorm point right) :
    ∀ left right : IntrinsicH1 data domain hcompact,
      |first.form hcompact left right - second.form hcompact left right| ≤ bound * ‖left‖ * ‖right‖ := by
    intro left right
    revert right
    refine UniformSpace.Completion.induction_on left ?_ ?_
    · rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro right
      exact isClosed_le (by fun_prop) (by fun_prop)
    · intro leftGenerator right
      refine UniformSpace.Completion.induction_on right ?_ ?_
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · intro rightGenerator
        simpa only [form_coe, UniformSpace.Completion.norm_coe] using
          pairing_sub_bound hcompact first second bound hbound hvariation leftGenerator rightGenerator

theorem norm_solutions_sub_le
    (first second : ContinuousIntrinsicWeightedCoefficient data domain)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hpoincareBound : ∀ function : IntrinsicH1 data domain hcompact,
      ‖IntrinsicH1.valueMap data hcompact function‖ ^ 2 ≤
        poincare * IntrinsicH1.dirichletForm data hcompact function function)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hvariation : ∀ point ∈ domain, ∀ left right : SpatialTangent point,
      |4 * second.weight point * second.tensor point left right -
        4 * first.weight point * first.tensor point left right| ≤
          bound * data.tangentNorm point left * data.tangentNorm point right)
    (firstLoad secondLoad : IntrinsicH1 data domain hcompact →L[ℝ] ℝ)
    (firstSolution secondSolution : IntrinsicH1 data domain hcompact)
    (hfirst : ∀ test, first.form hcompact firstSolution test = firstLoad test)
    (hsecond : ∀ test, second.form hcompact secondSolution test = secondLoad test) :
    ‖firstSolution - secondSolution‖ ≤ (poincare + 1) / first.lower *
      (‖firstLoad - secondLoad‖ + bound * ‖secondSolution‖) := by
  have hcoercivity : 0 < first.lower / (poincare + 1) := div_pos first.lower_pos (by linarith)
  simpa only [inv_div] using ClosedGraphVariational.norm_solution_difference_of_actions
    (first.form hcompact) (second.form hcompact) firstLoad secondLoad firstSolution secondSolution
    (first.lower / (poincare + 1)) bound hcoercivity hbound
    (first.form_coercive_bound hcompact poincare hpoincare hpoincareBound) hfirst hsecond
    (form_difference_le hcompact second first bound hbound hvariation)

end ContinuousIntrinsicWeightedCoefficient

end

end JSPPenrose.ManifoldMixedGraph

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance loadVariationMeasurableSpace : MeasurableSpace M := borel M
local instance loadVariationBorelSpace : BorelSpace M := ⟨rfl⟩

namespace ContinuousIntrinsicMixedLoad

variable {data : SmoothInitialData M} {domain : Set M}

theorem difference_magnitude_memLp (hopen : IsOpen domain)
    (first second : ContinuousIntrinsicMixedLoad data domain) :
    MemLp (domain.indicator (fun point =>
      data.tangentNorm point (first.drift point - second.drift point))) 2 data.volume := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hcontinuous : ContinuousOn (fun point =>
      data.tangentNorm point (first.drift point - second.drift point)) domain := by
    intro point hp
    have hfield := (first.drift_continuous point hp).sub_section (second.drift_continuous point hp)
    exact (hfield.inner_bundle hfield).continuousAt.sqrt.continuousWithinAt
  have hmeasurable : AEStronglyMeasurable (domain.indicator (fun point =>
      data.tangentNorm point (first.drift point - second.drift point))) data.volume :=
    (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
      (hcontinuous.aestronglyMeasurable hopen.measurableSet)
  apply (first.drift_memLp.add second.drift_memLp).mono hmeasurable
  exact Eventually.of_forall fun point => by
    by_cases hp : point ∈ domain
    · have htriangle : data.tangentNorm point (first.drift point - second.drift point) ≤
          data.tangentNorm point (first.drift point) + data.tangentNorm point (second.drift point) := by
        simp only [data.tangentNorm_eq_bundle_norm]
        exact norm_sub_le _ _
      simpa only [magnitude, indicator_of_mem hp, Pi.add_apply, Real.norm_eq_abs,
        abs_of_nonneg (data.tangentNorm_nonneg _ _),
        abs_of_nonneg (add_nonneg (data.tangentNorm_nonneg _ _) (data.tangentNorm_nonneg _ _))] using htriangle
    · simp only [indicator_of_notMem hp, Pi.add_apply, zero_add, norm_zero, le_refl]

def difference (first second : ContinuousIntrinsicMixedLoad data domain)
    (hmagnitude : MemLp (domain.indicator (fun point =>
      data.tangentNorm point (first.drift point - second.drift point))) 2 data.volume) :
    ContinuousIntrinsicMixedLoad data domain where
  bulk := first.bulk - second.bulk
  bulk_memLp := first.bulk_memLp.sub second.bulk_memLp
  drift := fun point => first.drift point - second.drift point
  drift_continuous := fun point hp => (first.drift_continuous point hp).sub_section (second.drift_continuous point hp)
  drift_memLp := hmagnitude

theorem difference_bulkLp (first second : ContinuousIntrinsicMixedLoad data domain)
    (hmagnitude : MemLp (domain.indicator (fun point =>
      data.tangentNorm point (first.drift point - second.drift point))) 2 data.volume) :
    (difference first second hmagnitude).bulkLp = first.bulkLp - second.bulkLp := by
  exact MemLp.toLp_sub first.bulk_memLp second.bulk_memLp

theorem difference_functional (hcompact : IsCompact (closure domain))
    (first second : ContinuousIntrinsicMixedLoad data domain)
    (hmagnitude : MemLp (domain.indicator (fun point =>
      data.tangentNorm point (first.drift point - second.drift point))) 2 data.volume) :
    (difference first second hmagnitude).functional hcompact =
      first.functional hcompact - second.functional hcompact := by
  apply ContinuousLinearMap.ext
  intro function
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    rw [sub_apply, functional_coe, functional_coe, functional_coe]
    have hbulk := integral_sub (first.bulkDensity_integrable hcompact generator)
      (second.bulkDensity_integrable hcompact generator)
    have hdrift := integral_sub (first.driftDensity_integrable hcompact generator)
      (second.driftDensity_integrable hcompact generator)
    have hbulkPointwise : (fun point => (difference first second hmagnitude).bulk point *
        (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) point) =
        (fun point => first.bulk point * (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) point -
          second.bulk point * (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) point) := by
      funext point
      exact sub_mul _ _ _
    have hdriftPointwise : (difference first second hmagnitude).driftDensity
        (EnergyGenerator.toSmooth data hcompact generator) =
        (fun point => first.driftDensity (EnergyGenerator.toSmooth data hcompact generator) point -
          second.driftDensity (EnergyGenerator.toSmooth data hcompact generator) point) := by
      funext point
      simp only [difference, driftDensity, map_sub, sub_apply]
    rw [hbulkPointwise, hbulk, hdriftPointwise, hdrift]
    ring

theorem norm_functional_sub_le (hcompact : IsCompact (closure domain))
    (first second : ContinuousIntrinsicMixedLoad data domain)
    (hmagnitude : MemLp (domain.indicator (fun point =>
      data.tangentNorm point (first.drift point - second.drift point))) 2 data.volume) :
    ‖first.functional hcompact - second.functional hcompact‖ ≤
      ‖first.bulkLp - second.bulkLp‖ +
        ‖hmagnitude.toLp (domain.indicator (fun point =>
          data.tangentNorm point (first.drift point - second.drift point)))‖ := by
  rw [← difference_functional hcompact first second hmagnitude]
  have h := (difference first second hmagnitude).functional_norm_le hcompact
  rwa [difference_bulkLp first second hmagnitude] at h

end ContinuousIntrinsicMixedLoad
end
end JSPPenrose.ManifoldMixedGraph
