import JSPPenrose.StabilityDirectionalChain
import JSPPenrose.SurfaceDriftForm

/-!
Positive-part testing for the actual nonsymmetric surface drift form.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy.H1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal NNReal RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDriftPositivePartInstance0 : MeasurableSpace M := borel M
local instance surfaceDriftPositivePartInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceDriftPositivePartInstance2 : MeasurableSpace S := borel S
local instance surfaceDriftPositivePartInstance3 : BorelSpace S := ⟨rfl⟩

theorem value_inner_positivePart (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : H1 surface data) :
    inner ℝ (valueMap surface data function) (valueMap surface data (positivePart surface data 0 (by norm_num) function)) =
      inner ℝ (valueMap surface data (positivePart surface data 0 (by norm_num) function))
        (valueMap surface data (positivePart surface data 0 (by norm_num) function)) := by
  rw [JSPPenrose.SurfaceEnergy.surface_real_inner, JSPPenrose.SurfaceEnergy.surface_real_inner]
  apply integral_congr_ae
  filter_upwards [positivePart_value_ae surface data 0 (by norm_num) function] with point hpoint
  rw [hpoint, sub_zero]
  by_cases hpositive : 0 ≤ valueMap surface data function point
  · rw [max_eq_left hpositive]
  · rw [max_eq_right (le_of_not_ge hpositive), mul_zero, zero_mul]

theorem coefficient_inner_positivePart (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) (function : H1 surface data) :
    inner ℝ (coefficientMap surface data coefficient hcoefficient (valueMap surface data function))
        (valueMap surface data (positivePart surface data 0 (by norm_num) function)) =
      inner ℝ (coefficientMap surface data coefficient hcoefficient
        (valueMap surface data (positivePart surface data 0 (by norm_num) function)))
        (valueMap surface data (positivePart surface data 0 (by norm_num) function)) := by
  rw [coefficientMap_inner, coefficientMap_inner]
  apply integral_congr_ae
  filter_upwards [positivePart_value_ae surface data 0 (by norm_num) function] with point hpoint
  rw [hpoint, sub_zero]
  by_cases hpositive : 0 ≤ valueMap surface data function point
  · rw [max_eq_left hpositive]
  · rw [max_eq_right (le_of_not_ge hpositive), mul_zero, mul_zero]

theorem directional_inner_positivePart (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : H1 surface data) :
    inner ℝ (directionalMap surface data field hfield function)
        (valueMap surface data (positivePart surface data 0 (by norm_num) function)) =
      inner ℝ (directionalMap surface data field hfield (positivePart surface data 0 (by norm_num) function))
        (valueMap surface data (positivePart surface data 0 (by norm_num) function)) := by
  rw [JSPPenrose.SurfaceEnergy.surface_real_inner, JSPPenrose.SurfaceEnergy.surface_real_inner]
  apply integral_congr_ae
  filter_upwards [positivePart_value_ae surface data 0 (by norm_num) function,
    directionalMap_positivePart_ae surface data field hfield 0 (by norm_num) function]
    with point hvalue hderivative
  rw [hvalue, sub_zero, hderivative]
  by_cases hpositive : 0 < valueMap surface data function point
  · rw [ite_eq_left hpositive]
  · rw [ite_eq_right hpositive, max_eq_right (le_of_not_gt hpositive), mul_zero, zero_mul]

theorem shiftedDriftForm_positivePart (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (function : H1 surface data) :
    shiftedDriftForm surface data potential hpotential field hfield shift function
        (positivePart surface data 0 (by norm_num) function) =
      shiftedDriftForm surface data potential hpotential field hfield shift
        (positivePart surface data 0 (by norm_num) function)
        (positivePart surface data 0 (by norm_num) function) := by
  rw [shiftedDriftForm_apply, shiftedDriftForm_apply, driftForm_apply, driftForm_apply,
    dirichletForm_positivePart, directional_inner_positivePart, coefficient_inner_positivePart,
    value_inner_positivePart]

theorem value_nonpos_of_shiftedDriftForm_nonpos
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (hcoercive : IsCoercive (shiftedDriftForm surface data potential hpotential field hfield shift))
    (function : H1 surface data)
    (hnonpos : shiftedDriftForm surface data potential hpotential field hfield shift function
      (positivePart surface data 0 (by norm_num) function) ≤ 0) :
    ∀ᵐ point ∂surface.inducedAreaMeasure data, valueMap surface data function point ≤ 0 := by
  let truncation := positivePart surface data 0 (by norm_num) function
  obtain ⟨constant, hconstant, hbound⟩ := hcoercive
  have henergy : shiftedDriftForm surface data potential hpotential field hfield shift truncation truncation ≤ 0 := by
    rwa [← shiftedDriftForm_positivePart surface data potential hpotential field hfield shift function]
  have htruncationZero : truncation = 0 := by
    have hnorm := hbound truncation
    have hsquare : ‖truncation‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg truncation])
  have hzeroValue : valueMap surface data truncation = 0 := by rw [htruncationZero, map_zero]
  filter_upwards [positivePart_value_ae surface data 0 (by norm_num) function,
    Lp.coeFn_zero ℝ 2 (surface.inducedAreaMeasure data)] with point hpositive hzero
  change valueMap surface data truncation point = _ at hpositive
  rw [hzeroValue, hzero, Pi.zero_apply, sub_zero] at hpositive
  exact (le_max_left (valueMap surface data function point) 0).trans (le_of_eq hpositive.symm)

theorem value_nonpos_of_shiftedDrift_weak_subsolution
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (hcoercive : IsCoercive (shiftedDriftForm surface data potential hpotential field hfield shift))
    (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (hsource : ∀ᵐ point ∂surface.inducedAreaMeasure data, source point ≤ 0)
    (function : H1 surface data)
    (hequation : ∀ test, shiftedDriftForm surface data potential hpotential field hfield shift function test =
      inner ℝ source (valueMap surface data test)) :
    ∀ᵐ point ∂surface.inducedAreaMeasure data, valueMap surface data function point ≤ 0 := by
  apply value_nonpos_of_shiftedDriftForm_nonpos surface data potential hpotential field hfield shift hcoercive function
  rw [hequation, JSPPenrose.SurfaceEnergy.surface_real_inner]
  apply integral_nonpos_of_ae
  filter_upwards [hsource, positivePart_value_ae surface data 0 (by norm_num) function] with point hs ht
  rw [ht]
  exact mul_nonpos_of_nonpos_of_nonneg hs (le_max_right _ _)

theorem value_nonneg_of_shiftedDrift_weak_solution
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (hcoercive : IsCoercive (shiftedDriftForm surface data potential hpotential field hfield shift))
    (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (hsource : ∀ᵐ point ∂surface.inducedAreaMeasure data, 0 ≤ source point)
    (function : H1 surface data)
    (hequation : ∀ test, shiftedDriftForm surface data potential hpotential field hfield shift function test =
      inner ℝ source (valueMap surface data test)) :
    ∀ᵐ point ∂surface.inducedAreaMeasure data, 0 ≤ valueMap surface data function point := by
  have hnegativeSource : ∀ᵐ point ∂surface.inducedAreaMeasure data, (-source) point ≤ 0 := by
    filter_upwards [hsource, Lp.coeFn_neg source] with point hpoint hneg
    rw [hneg, Pi.neg_apply]
    exact neg_nonpos.mpr hpoint
  have hnegativeEquation : ∀ test,
      shiftedDriftForm surface data potential hpotential field hfield shift (-function) test =
        inner ℝ (-source) (valueMap surface data test) := by
    intro test
    rw [map_neg, neg_apply, hequation, inner_neg_left]
  have hnonpos := value_nonpos_of_shiftedDrift_weak_subsolution surface data potential hpotential field hfield
    shift hcoercive (-source) hnegativeSource (-function) hnegativeEquation
  filter_upwards [hnonpos, Lp.coeFn_neg (valueMap surface data function)] with point hpoint hneg
  rw [map_neg, hneg, Pi.neg_apply] at hpoint
  exact neg_nonpos.mp hpoint

theorem value_le_of_shiftedDrift_weak_solutions
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (hcoercive : IsCoercive (shiftedDriftForm surface data potential hpotential field hfield shift))
    (firstSource secondSource : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (hsources : ∀ᵐ point ∂surface.inducedAreaMeasure data, firstSource point ≤ secondSource point)
    (first second : H1 surface data)
    (hfirst : ∀ test, shiftedDriftForm surface data potential hpotential field hfield shift first test =
      inner ℝ firstSource (valueMap surface data test))
    (hsecond : ∀ test, shiftedDriftForm surface data potential hpotential field hfield shift second test =
      inner ℝ secondSource (valueMap surface data test)) :
    ∀ᵐ point ∂surface.inducedAreaMeasure data,
      valueMap surface data first point ≤ valueMap surface data second point := by
  have hdifferenceSource : ∀ᵐ point ∂surface.inducedAreaMeasure data,
      (firstSource - secondSource) point ≤ 0 := by
    filter_upwards [hsources, Lp.coeFn_sub firstSource secondSource] with point hpoint hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonpos.mpr hpoint
  have hdifferenceEquation : ∀ test,
      shiftedDriftForm surface data potential hpotential field hfield shift (first - second) test =
        inner ℝ (firstSource - secondSource) (valueMap surface data test) := by
    intro test
    rw [map_sub, sub_apply, hfirst, hsecond, inner_sub_left]
  have hnonpos := value_nonpos_of_shiftedDrift_weak_subsolution surface data potential hpotential field hfield
    shift hcoercive (firstSource - secondSource) hdifferenceSource (first - second) hdifferenceEquation
  filter_upwards [hnonpos, Lp.coeFn_sub (valueMap surface data first) (valueMap surface data second)]
    with point hpoint hsub
  rw [map_sub, hsub, Pi.sub_apply] at hpoint
  exact sub_nonpos.mp hpoint

end

end JSPPenrose.SurfaceEnergy.H1
