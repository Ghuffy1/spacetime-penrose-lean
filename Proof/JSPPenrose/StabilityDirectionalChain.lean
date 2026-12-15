import JSPPenrose.StabilityPositivePart
import JSPPenrose.SurfaceDirectionalL2
import JSPPenrose.StabilityValueInjective

/-!
The actual completed directional derivative obeys the scalar chain
rule and the positive-part superlevel identity.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.SurfaceEnergy.H1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal NNReal RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDirectionalChainMeasurableSpaceM : MeasurableSpace M := borel M
local instance surfaceDirectionalChainBorelSpaceM : BorelSpace M := ⟨rfl⟩
local instance surfaceDirectionalChainMeasurableSpaceS : MeasurableSpace S := borel S
local instance surfaceDirectionalChainBorelSpaceS : BorelSpace S := ⟨rfl⟩

theorem directionalMap_smoothComposition
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound) (function : H1 surface data) :
    directionalMap surface data field hfield (smoothComposition surface data scalar hscalar hzero function) =
      BoundedScalarLpMultiplier.multiply (deriv scalar) (hscalar.continuous_deriv (by simp))
        bound hbound (valueMap surface data function) (directionalMap surface data field hfield function) := by
  have hcomposition := smoothComposition_continuous surface data scalar hscalar hzero
    bound hboundNonnegative hbound
  have hmultiplier := BoundedScalarLpMultiplier.continuous_multiply (measure := surface.inducedAreaMeasure data)
    (deriv scalar) (hscalar.continuous_deriv (by simp)) bound hboundNonnegative hbound
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · have hclosed := isClosed_eq ((directionalMap surface data field hfield).continuous.comp hcomposition)
      (hmultiplier.comp ((valueMap surface data).continuous.prodMk
        (directionalMap surface data field hfield).continuous))
    exact hclosed
  · intro generator
    rw [smoothComposition_coe surface data scalar hscalar hzero bound hboundNonnegative hbound,
      directionalMap_coe, valueMap_coe, directionalMap_coe]
    apply Lp.ext
    filter_upwards [directionalLp_ae surface data field hfield
      (EnergyGenerator.smoothComposition surface data scalar hscalar hzero generator),
      BoundedScalarLpMultiplier.multiply_ae (deriv scalar) (hscalar.continuous_deriv (by simp)) bound hbound
        (EnergyGenerator.valueLp surface data generator) (directionalLp surface data field hfield generator),
      EnergyGenerator.valueLp_ae surface data generator,
      directionalLp_ae surface data field hfield generator] with point hcomposed hproduct hvalue hderivative
    rw [hcomposed, hproduct, hvalue, hderivative]
    change mvfderiv (I := 𝓡 2)
      (scalar ∘ (EnergyGenerator.toSmooth surface data generator : S → ℝ)) point (field point) = _
    rw [← surface.surfaceGradient_pairing data, surface.surfaceGradient_smooth_scalar_comp data hscalar
      (EnergyGenerator.toSmooth surface data generator).property point]
    simp only [map_smul, smul_apply, smul_eq_mul, surface.surfaceGradient_pairing, directionalValue]

theorem directionalMap_smoothComposition_ae
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (scalar : ℝ → ℝ) (hscalar : ContDiff ℝ ∞ scalar) (hzero : scalar 0 = 0)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |deriv scalar value| ≤ bound) (function : H1 surface data) :
    (directionalMap surface data field hfield (smoothComposition surface data scalar hscalar hzero function) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point => deriv scalar (valueMap surface data function point) *
        directionalMap surface data field hfield function point := by
  rw [directionalMap_smoothComposition surface data field hfield scalar hscalar hzero bound hboundNonnegative hbound]
  exact BoundedScalarLpMultiplier.multiply_ae (deriv scalar) (hscalar.continuous_deriv (by simp))
    bound hbound (valueMap surface data function) (directionalMap surface data field hfield function)

theorem positivePart_sequence_tendsto (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (level : ℝ) (hlevel : 0 ≤ level) (function : H1 surface data) :
    Tendsto (smoothPositivePartSequence surface data level hlevel function) atTop
      (𝓝 (positivePart surface data level hlevel function)) := by
  obtain ⟨truncation, htendsto, hvalue, -⟩ := exists_positivePart surface data level hlevel function
  have hequal : truncation = positivePart surface data level hlevel function := by
    apply valueMap_injective surface data
    apply Lp.ext
    exact hvalue.trans (positivePart_value_ae surface data level hlevel function).symm
  rwa [hequal] at htendsto

theorem directionalMap_positivePart_ae
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (level : ℝ) (hlevel : 0 ≤ level) (function : H1 surface data) :
    (directionalMap surface data field hfield (positivePart surface data level hlevel function) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point => if level < valueMap surface data function point then
        directionalMap surface data field hfield function point else 0 := by
  classical
  let region : Set S := {point | level < valueMap surface data function point}
  have hregion : MeasurableSet region :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (valueMap surface data function)).measurable
  let targetMem := (Lp.memLp (directionalMap surface data field hfield function)).indicator hregion.nullMeasurableSet
  let target : Lp ℝ 2 (surface.inducedAreaMeasure data) :=
    targetMem.toLp (region.indicator (directionalMap surface data field hfield function : S → ℝ))
  have htarget : (target : S → ℝ) =ᵐ[surface.inducedAreaMeasure data] fun point =>
      if level < valueMap surface data function point then directionalMap surface data field hfield function point else 0 := by
    filter_upwards [targetMem.coeFn_toLp] with point hpoint
    simpa only [region, indicator_apply, mem_ofPred_eq] using hpoint
  have hchain (index : ℕ) :
      (directionalMap surface data field hfield
        (smoothPositivePartSequence surface data level hlevel function index) : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point =>
        deriv (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
          (valueMap surface data function point) * directionalMap surface data field hfield function point := by
    apply directionalMap_smoothComposition_ae surface data field hfield
      (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_contDiff level (1 / ((index : ℝ) + 1)))
      (SmoothPositivePartApproximation.approximation_zero hlevel (by positivity)) 1 (by norm_num)
    intro value
    obtain ⟨hpositive, hbound⟩ := SmoothPositivePartApproximation.approximation_deriv_bounds
      level (1 / ((index : ℝ) + 1)) value
    rwa [abs_of_nonneg hpositive]
  have hL2 : Tendsto (fun index => directionalMap surface data field hfield
      (smoothPositivePartSequence surface data level hlevel function index)) atTop (𝓝 target) := by
    apply lp_tendsto_of_dominated_square _ target (directionalMap surface data field hfield function)
    · intro index
      filter_upwards [hchain index, htarget] with point hc ht
      rw [hc, ht]
      have hslope := SmoothPositivePartApproximation.approximation_deriv_bounds
        level (1 / ((index : ℝ) + 1)) (valueMap surface data function point)
      have hfirst : |deriv (SmoothPositivePartApproximation.approximation level (1 / ((index : ℝ) + 1)))
          (valueMap surface data function point) * directionalMap surface data field hfield function point| ≤
          |directionalMap surface data field hfield function point| := by
        rw [abs_mul, abs_of_nonneg hslope.1]
        exact (mul_le_mul_of_nonneg_right hslope.2 (abs_nonneg _)).trans_eq (one_mul _)
      have hsecond : |if level < valueMap surface data function point then
          directionalMap surface data field hfield function point else 0| ≤
          |directionalMap surface data field hfield function point| := by split_ifs <;> simp
      have hdiff := (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans_eq (two_mul _).symm)
      exact hdiff
    · filter_upwards [ae_all_iff.mpr hchain, htarget] with point hc ht
      have hslope := (SmoothPositivePartApproximation.approximation_deriv_tendsto_indicator level
        (valueMap surface data function point)).mul_const (directionalMap surface data field hfield function point)
      simpa only [hc, ht, ite_mul, one_mul, zero_mul] using hslope
  have hequal : directionalMap surface data field hfield (positivePart surface data level hlevel function) = target :=
    tendsto_nhds_unique (((directionalMap surface data field hfield).continuous.tendsto _).comp
      (positivePart_sequence_tendsto surface data level hlevel function)) hL2
  rw [hequal]
  exact htarget

end

end JSPPenrose.SurfaceEnergy.H1
