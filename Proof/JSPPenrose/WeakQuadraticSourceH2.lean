module

public import JSPPenrose.WeakScalarSecondChain
public import JSPPenrose.CoordinateWeakSourceH1
public import JSPPenrose.C1SemilinearInteriorH3

/-!
Finite algebra for the second weak derivatives of the regularized source.
The data structure records actual weak derivatives, L6 first derivatives,
and L2 second derivatives. Boundedness belongs only to the value field.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Embedding

/-- Scalar H2 data adapted to the dimension-three source bootstrap. -/
structure ScalarH2Data (region : Set SpatialPoint) (hregion : IsOpen region)
    (function : SpatialPoint → ℝ) where
  derivative : SpatialIndex → SpatialPoint → ℝ
  secondDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ
  value_top : MemLp function ∞ (volume.restrict region)
  weak_derivative : EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩ function (gradCLM derivative) volume
  derivative_six : ∀ index, MemLp (derivative index) 6 (volume.restrict region)
  weak_second : ∀ index, EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
    (derivative index) (secondDerivative index) volume
  second_two : ∀ index, MemLp (secondDerivative index) 2 (volume.restrict region)

namespace ScalarH2Data

variable {region : Set SpatialPoint} {hregion : IsOpen region}
  [IsFiniteMeasure (volume.restrict region)]

def add {first second : SpatialPoint → ℝ}
    (firstData : ScalarH2Data region hregion first)
    (secondData : ScalarH2Data region hregion second) :
    ScalarH2Data region hregion (fun point => first point + second point) where
  derivative index point := firstData.derivative index point + secondData.derivative index point
  secondDerivative index point := firstData.secondDerivative index point + secondData.secondDerivative index point
  value_top := firstData.value_top.add secondData.value_top
  weak_derivative := by
    have h := firstData.weak_derivative.add secondData.weak_derivative
    refine h.congr_ae (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun point => ?_)
    ext direction
    simp only [gradCLM, _root_.sum_apply, Finset.sum_apply, _root_.smul_apply, _root_.add_apply,
      Pi.add_apply, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  derivative_six index := (firstData.derivative_six index).add (secondData.derivative_six index)
  weak_second index := (firstData.weak_second index).add (secondData.weak_second index)
  second_two index := (firstData.second_two index).add (secondData.second_two index)

def const (value : ℝ) : ScalarH2Data region hregion (fun _ => value) where
  derivative _ _ := 0
  secondDerivative _ _ := 0
  value_top := memLp_const value
  weak_derivative := by
    have hconstant := EllipticPdes.hasWeakFDerivOn_fderiv
      (Ω := (⟨region, hregion⟩ : Opens SpatialPoint)) (μ := volume)
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : SpatialPoint => value) region)
    apply hconstant.congr_ae EventuallyEq.rfl
    exact Eventually.of_forall fun point => by
      rw [fderiv_const_apply]
      simp only [gradCLM, zero_smul, Finset.sum_const_zero]
  derivative_six _ := by
    change MemLp (0 : SpatialPoint → ℝ) 6 (volume.restrict region)
    exact MemLp.zero (α := SpatialPoint) (ε := ℝ) (p := (6 : ℝ≥0∞))
      (μ := volume.restrict region)
  weak_second _ := by
    change EllipticPdes.HasWeakFDerivOn (⟨region, hregion⟩ : Opens SpatialPoint)
      (0 : SpatialPoint → ℝ) (0 : SpatialPoint → SpatialPoint →L[ℝ] ℝ) volume
    exact EllipticPdes.hasWeakFDerivOn_zero
  second_two _ := by
    change MemLp (0 : SpatialPoint → SpatialPoint →L[ℝ] ℝ) 2 (volume.restrict region)
    exact MemLp.zero (α := SpatialPoint) (ε := SpatialPoint →L[ℝ] ℝ) (p := (2 : ℝ≥0∞))
      (μ := volume.restrict region)

def mul {first second : SpatialPoint → ℝ}
    (firstData : ScalarH2Data region hregion first)
    (secondData : ScalarH2Data region hregion second) :
    ScalarH2Data region hregion (fun point => first point * second point) where
  derivative index point := first point * secondData.derivative index point +
    second point * firstData.derivative index point
  secondDerivative index point :=
    first point • secondData.secondDerivative index point +
      secondData.derivative index point • gradCLM firstData.derivative point +
    (second point • firstData.secondDerivative index point +
      firstData.derivative index point • gradCLM secondData.derivative point)
  value_top := firstData.value_top.fun_mul secondData.value_top
  weak_derivative := by
    have hfirstSix := (memLp_gradCLM_of_forall (by norm_num) firstData.derivative_six).1
    have hsecondSix := (memLp_gradCLM_of_forall (by norm_num) secondData.derivative_six).1
    obtain ⟨hweak, -, -⟩ := weak_mul_bounded_W16_H1_L6
      firstData.weak_derivative secondData.weak_derivative firstData.value_top hfirstSix
      (secondData.value_top.mono_exponent (by simp)) (hsecondSix.mono_exponent (by norm_num))
    refine hweak.congr_ae (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun point => ?_)
    ext direction
    simp only [gradCLM, _root_.sum_apply, Finset.sum_apply, _root_.smul_apply, _root_.add_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    <;> ring
  derivative_six index := by
    exact (firstData.value_top.fun_mul (secondData.derivative_six index)).add
      (secondData.value_top.fun_mul (firstData.derivative_six index))
  weak_second index := by
    obtain ⟨hfirst, -, -⟩ := weak_mul_bounded_W16_H1_L6 firstData.weak_derivative
      (secondData.weak_second index) firstData.value_top
      (memLp_gradCLM_of_forall (by norm_num) firstData.derivative_six).1
      (secondData.derivative_six index) (secondData.second_two index)
    obtain ⟨hsecond, -, -⟩ := weak_mul_bounded_W16_H1_L6 secondData.weak_derivative
      (firstData.weak_second index) secondData.value_top
      (memLp_gradCLM_of_forall (by norm_num) secondData.derivative_six).1
      (firstData.derivative_six index) (firstData.second_two index)
    exact hfirst.add hsecond
  second_two index := by
    obtain ⟨-, -, hfirst⟩ := weak_mul_bounded_W16_H1_L6 firstData.weak_derivative
      (secondData.weak_second index) firstData.value_top
      (memLp_gradCLM_of_forall (by norm_num) firstData.derivative_six).1
      (secondData.derivative_six index) (secondData.second_two index)
    obtain ⟨-, -, hsecond⟩ := weak_mul_bounded_W16_H1_L6 secondData.weak_derivative
      (firstData.weak_second index) secondData.value_top
      (memLp_gradCLM_of_forall (by norm_num) secondData.derivative_six).1
      (firstData.derivative_six index) (firstData.second_two index)
    exact hfirst.add hsecond

def ofEq {first second : SpatialPoint → ℝ} (hequal : first = second)
    (firstData : ScalarH2Data region hregion first) : ScalarH2Data region hregion second :=
  hequal ▸ firstData

theorem nonempty_sum {ι : Type*} (indices : Finset ι) (function : ι → SpatialPoint → ℝ)
    (data : ∀ index ∈ indices, ScalarH2Data region hregion (function index)) :
    Nonempty (ScalarH2Data region hregion (fun point => ∑ index ∈ indices, function index point)) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    exact ⟨by simpa only [Finset.sum_empty] using (ScalarH2Data.const (region := region) (hregion := hregion) 0)⟩
  | @insert index indices hnotmem ih =>
    have hfirst := data index (Finset.mem_insert_self index indices)
    obtain ⟨hrest⟩ := ih (fun other hp => data other (Finset.mem_insert_of_mem hp))
    exact ⟨ScalarH2Data.ofEq (funext fun point => by rw [Finset.sum_insert hnotmem]) (hfirst.add hrest)⟩

def sum {ι : Type*} (indices : Finset ι) (function : ι → SpatialPoint → ℝ)
    (data : ∀ index ∈ indices, ScalarH2Data region hregion (function index)) :
    ScalarH2Data region hregion (fun point => ∑ index ∈ indices, function index point) :=
  Classical.choice (nonempty_sum indices function data)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
theorem nonempty_sqrt {function : SpatialPoint → ℝ} (data : ScalarH2Data region hregion function)
    {lower upper : ℝ} (hlower : 0 < lower)
    (hvalues : ∀ᵐ point ∂volume.restrict region, function point ∈ Icc lower upper) :
    Nonempty (ScalarH2Data region hregion (fun point => Real.sqrt (function point))) := by
  let derivative (index : SpatialIndex) (point : SpatialPoint) : ℝ :=
    sqrtFirstDerivative (function point) * data.derivative index point
  let secondDerivative (index : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
    sqrtFirstDerivative (function point) • data.secondDerivative index point +
      data.derivative index point •
        (sqrtSecondDerivative (function point) • gradCLM data.derivative point)
  have hfirstSix : MemLp (gradCLM data.derivative) 6 (volume.restrict region) :=
    (memLp_gradCLM_of_forall (by norm_num) data.derivative_six).1
  have hsecond (direction : SpatialPoint) : EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
      (fun point => gradCLM data.derivative point direction)
      (fun point => ∑ index : SpatialIndex, direction index • data.secondDerivative index point) volume := by
    have h : EllipticPdes.HasWeakFDerivOn (⟨region, hregion⟩ : Opens SpatialPoint)
        (∑ index : SpatialIndex, direction index • data.derivative index)
        (∑ index : SpatialIndex, direction index • data.secondDerivative index) volume :=
      EllipticPdes.HasWeakFDerivOn.sum (E := SpatialPoint) (F := ℝ)
        (Ω := (⟨region, hregion⟩ : Opens SpatialPoint)) (μ := volume)
        (u := fun index => direction index • data.derivative index)
        (G := fun index => direction index • data.secondDerivative index) Finset.univ
        (fun index _ => (data.weak_second index).const_smul (direction index))
    refine h.congr_ae (Eventually.of_forall fun point => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [Pi.smul_apply, Finset.sum_apply, gradCLM,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro index _
    change direction index * data.derivative index point = data.derivative index point * direction index
    ring
  have hsecondMem (direction : SpatialPoint) : MemLp
      (fun point => ∑ index : SpatialIndex, direction index • data.secondDerivative index point)
      2 (volume.restrict region) :=
    memLp_finsetSum (μ := volume.restrict region) (p := (2 : ℝ≥0∞))
      (f := fun index point => direction index • data.secondDerivative index point) Finset.univ
      (fun index _ => (data.second_two index).const_smul (direction index))
  obtain ⟨hweak, hvalue, hgradient, hsecondChain⟩ := positive_sqrt_weak_H2
    data.weak_derivative hfirstSix
    (fun direction point => ∑ index : SpatialIndex, direction index • data.secondDerivative index point)
    hsecond hsecondMem hlower hvalues
  have hsqrtBound : ∀ᵐ point ∂volume.restrict region,
      Real.sqrt (function point) ∈ Icc 0 (Real.sqrt upper) := by
    filter_upwards [hvalues] with point hp
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hp.2⟩
  have hvalueTop := memLp_top_of_weak_compact_range hweak isCompact_Icc hsqrtBound
  have hgradientEq : (fun point => sqrtFirstDerivative (function point) • gradCLM data.derivative point) =
      gradCLM derivative := by
    funext point
    ext direction
    simp only [derivative, gradCLM, _root_.sum_apply, Finset.sum_apply, _root_.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    ring
  have hsecondBasis (index : SpatialIndex) (point : SpatialPoint) :
      (∑ next : SpatialIndex, (spatialDirection index) next • data.secondDerivative next point) =
        data.secondDerivative index point := by
    simp [spatialDirection, PiLp.single_apply]
  have hsecondField (index : SpatialIndex) :
      (fun point => sqrtFirstDerivative (function point) •
          (∑ next : SpatialIndex, (spatialDirection index) next • data.secondDerivative next point) +
        gradCLM data.derivative point (spatialDirection index) •
          (sqrtSecondDerivative (function point) • gradCLM data.derivative point)) =
        secondDerivative index := by
    funext point
    rw [hsecondBasis]
    change sqrtFirstDerivative (function point) • data.secondDerivative index point +
        gradCLM data.derivative point (EuclideanSpace.single index 1) •
          (sqrtSecondDerivative (function point) • gradCLM data.derivative point) = _
    rw [gradCLM_apply_single]
  refine ⟨⟨derivative, secondDerivative, hvalueTop, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [hgradientEq] using hweak
  · intro index
    have h := memLp_eval_clm hgradient (spatialDirection index)
    simpa only [_root_.smul_apply, smul_eq_mul, gradCLM_apply_single, derivative,
      spatialDirection, TopologicalSpace.Opens.coe_mk] using h
  · intro index
    have h := (hsecondChain (spatialDirection index)).1
    rw [hsecondField] at h
    simpa only [spatialDirection, gradCLM_apply_single, derivative] using h
  · intro index
    have h := (hsecondChain (spatialDirection index)).2
    rw [hsecondField] at h
    simpa only [TopologicalSpace.Opens.coe_mk] using h

def sqrt {function : SpatialPoint → ℝ} (data : ScalarH2Data region hregion function)
    {lower upper : ℝ} (hlower : 0 < lower)
    (hvalues : ∀ᵐ point ∂volume.restrict region, function point ∈ Icc lower upper) :
    ScalarH2Data region hregion (fun point => Real.sqrt (function point)) :=
  Classical.choice (nonempty_sqrt data hlower hvalues)

end ScalarH2Data

/-- Fixed C2 scalar data provide their H2 fields on a compact subregion. -/
theorem exists_scalarH2Data_of_contDiffAt_two
    (region compact : Set SpatialPoint) (hregion : IsOpen region)
    (hcompact : IsCompact compact) (hsubset : region ⊆ compact)
    (function : SpatialPoint → ℝ)
    (hsmooth : ∀ point ∈ compact, ContDiffAt ℝ 2 function point) :
    Nonempty (ScalarH2Data region hregion function) := by
  let derivative := fun index => partialD index function
  let secondDerivative := fun index => fderiv ℝ (partialD index function)
  have hfunctionOn : ContDiffOn ℝ 1 function region :=
    fun point hp => ((hsmooth point (hsubset hp)).of_le (by norm_num)).contDiffWithinAt
  have hpartial (index : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 1 (partialD index function) point :=
    ((hsmooth point hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hvalueMeasurable : AEStronglyMeasurable function (volume.restrict region) :=
    hfunctionOn.continuousOn.aestronglyMeasurable hregion.measurableSet
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hsmooth point hp).continuousAt.continuousWithinAt)
  have hvalueTop := memLp_top_of_bound hvalueMeasurable bound
    ((ae_restrict_mem hregion.measurableSet).mono fun point hp => hbound point (hsubset hp))
  have hpartialContinuous (index : SpatialIndex) : ContinuousOn (derivative index) region :=
    (hfunctionOn.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const
  have hpartialLocal (index : SpatialIndex) : LocallyIntegrableOn (derivative index) region volume :=
    (hpartialContinuous index).locallyIntegrableOn hregion.measurableSet
  have hweak := (hasWeakGradOn_iff_hasWeakFDerivOn hregion
    (hfunctionOn.continuousOn.locallyIntegrableOn hregion.measurableSet) hpartialLocal).mp
      (hasWeakGradOn_of_coordinate_contDiffOn hregion hfunctionOn)
  refine ⟨⟨derivative, secondDerivative, hvalueTop, hweak, ?_, ?_, ?_⟩⟩
  · intro index
    exact memLp_of_continuousOn_compact hregion.measurableSet hcompact hsubset
      (fun point hp => (hpartial index point hp).continuousAt.continuousWithinAt) 6
  · intro index
    exact EllipticPdes.hasWeakFDerivOn_fderiv
      (fun point hp => (hpartial index point (hsubset hp)).contDiffWithinAt)
  · intro index
    exact memLp_of_continuousOn_compact hregion.measurableSet hcompact hsubset
      (fun point hp => ((hpartial index point hp).continuousAt_fderiv one_ne_zero).continuousWithinAt) 2

/-- The weak H3 data supply the L6 Hessian needed for the second source
derivative after restricting to a smaller ball. -/
theorem exists_scalarH2Data_of_first_partial_with_weak_H3
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (function : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 function point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (ball base outerRadius) (partialD first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (ball base outerRadius) (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2 (volume.restrict (ball base outerRadius)))
    (hthirdL2 : ∀ first second direction,
      MemLp (third first second direction) 2 (volume.restrict (ball base outerRadius)))
    (index : SpatialIndex) :
    Nonempty (ScalarH2Data (ball base radius) isOpen_ball (partialD index function)) := by
  have hsubset : ball base radius ⊆ ball base outerRadius := ball_subset_ball hradii.le
  have hpartialContinuous : ContinuousOn (partialD index function) (closedBall base outerRadius) := by
    intro point hp
    exact (((hfunction point hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨bound, hbound⟩ := (isCompact_closedBall base outerRadius).exists_bound_of_continuousOn hpartialContinuous
  have hvalueTop : MemLp (partialD index function) ∞ (volume.restrict (ball base radius)) :=
    memLp_top_of_bound ((hpartialContinuous.mono (hsubset.trans ball_subset_closedBall)).aestronglyMeasurable
      isOpen_ball.measurableSet) bound
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp =>
        hbound point (ball_subset_closedBall (hsubset hp)))
  obtain ⟨constant, hsix⟩ := exists_eLpNorm_six_le base hradius hradii
  have hhessianSix (second : SpatialIndex) :
      MemLp (hessian index second) 6 (volume.restrict (ball base radius)) :=
    (hsix _ _ (hhessianL2 index second) (hthirdL2 index second) (hthird index second)).1
  have hhessianLocal (second : SpatialIndex) :
      LocallyIntegrableOn (hessian index second) (ball base radius) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hhessianSix second).integrable (by norm_num)).locallyIntegrable
  have hvalueLocal : LocallyIntegrableOn (partialD index function) (ball base radius) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hvalueTop.mono_exponent (p := 2) (by simp)).integrable (by norm_num)).locallyIntegrable
  have hweak := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball hvalueLocal hhessianLocal).mp
    ((hhessian index).mono hsubset)
  let secondDerivative := fun second => gradCLM (third index second)
  refine ⟨⟨hessian index, secondDerivative, hvalueTop, hweak, hhessianSix, ?_, ?_⟩⟩
  · intro second
    apply (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball (hhessianLocal second)
      (fun direction => locallyIntegrableOn_of_locallyIntegrable_restrict
        (((hthirdL2 index second direction).mono_measure
          (Measure.restrict_mono hsubset le_rfl)).integrable (by norm_num)).locallyIntegrable)).mp
    exact (hthird index second).mono hsubset
  · intro second
    exact (memLp_gradCLM_of_forall (by norm_num) (fun direction =>
      (hthirdL2 index second direction).mono_measure (Measure.restrict_mono hsubset le_rfl))).1

/-- Finite quadratic regularized source H2 follows from bounded H2 input
fields whose first derivatives are L6. All products and square roots are
derived inside the proof. -/
def regularized_quadratic_source_H2
    (region : Set SpatialPoint) (hregion : IsOpen region)
    [IsFiniteMeasure (volume.restrict region)]
    {ι : Type*} [Fintype ι]
    (coefficient : ι → ι → SpatialPoint → ℝ) (vector : ι → SpatialPoint → ℝ)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (coefficientData : ∀ first second, ScalarH2Data region hregion (coefficient first second))
    (vectorData : ∀ index, ScalarH2Data region hregion (vector index))
    (regularizerData : ScalarH2Data region hregion regularizer)
    (weightData : ScalarH2Data region hregion weight)
    (forcingData : ScalarH2Data region hregion forcing)
    {lower upper : ℝ} (hlower : 0 < lower)
    (hvalues : ∀ᵐ point ∂volume.restrict region,
      ((∑ first, ∑ second, coefficient first second point * vector first point * vector second point) +
        regularizer point ^ 2) ∈ Icc lower upper) :
    ScalarH2Data region hregion
      (fun point => weight point * Real.sqrt
        ((∑ first, ∑ second, coefficient first second point * vector first point * vector second point) +
          regularizer point ^ 2) + forcing point) := by
  classical
  let term (first second : ι) (point : SpatialPoint) :=
    coefficient first second point * vector first point * vector second point
  have hterm (first second : ι) : ScalarH2Data region hregion (term first second) :=
    ((coefficientData first second).mul (vectorData first)).mul (vectorData second)
  have hsum := ScalarH2Data.sum Finset.univ
    (fun first point => ∑ second : ι, term first second point)
    (fun first _ => ScalarH2Data.sum Finset.univ (term first) (fun second _ => hterm first second))
  have hsquare : ScalarH2Data region hregion (fun point => regularizer point ^ 2) :=
    ScalarH2Data.ofEq (funext fun point => (pow_two (regularizer point)).symm)
      (regularizerData.mul regularizerData)
  exact (weightData.mul ((hsum.add hsquare).sqrt hlower hvalues)).add forcingData

/-- The C1 scalar and its actual weak H3 fields produce H2 data for the
regularized coordinate source on a smaller ball. Positivity and all fixed
coefficient bounds are obtained on the outer compact ball. -/
theorem coordinate_source_H2_of_C1_and_weak_H3
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 forcing point)
    (hfunction : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 function point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (ball base outerRadius) (partialD first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (ball base outerRadius) (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2 (volume.restrict (ball base outerRadius)))
    (hthirdL2 : ∀ first second direction,
      MemLp (third first second direction) 2 (volume.restrict (ball base outerRadius)))
    (hcoercive : ∀ point ∈ closedBall base outerRadius, ∀ value : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    Nonempty (ScalarH2Data (ball base radius) isOpen_ball
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)) := by
  let region := ball base radius
  let compact := closedBall base outerRadius
  let entry (first second : SpatialIndex) (point : SpatialPoint) := coefficient point first second
  let vector (index : SpatialIndex) := partialD index function
  let scaledRegularizer (point : SpatialPoint) := scale * regularizer point
  let scaledForcing (point : SpatialPoint) := scale * forcing point
  let radicand (point : SpatialPoint) :=
    (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      entry first second point * vector first point * vector second point) + scaledRegularizer point ^ 2
  have hsubset : region ⊆ compact :=
    (ball_subset_ball hradii.le).trans ball_subset_closedBall
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsubset).trans_lt (isCompact_closedBall base outerRadius).measure_lt_top⟩
  have hentry (first second : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 2 (entry first second) point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp point (hcoefficient point hp)
  have hscaledRegularizer (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 2 scaledRegularizer point := contDiffAt_const.mul (hregularizer point hp)
  have hscaledForcing (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 2 scaledForcing point := contDiffAt_const.mul (hforcing point hp)
  let hcoefficientData (first second : SpatialIndex) : ScalarH2Data region isOpen_ball (entry first second) :=
    Classical.choice (exists_scalarH2Data_of_contDiffAt_two region compact isOpen_ball
      (isCompact_closedBall base outerRadius) hsubset (entry first second) (hentry first second))
  let hvectorData (index : SpatialIndex) : ScalarH2Data region isOpen_ball (vector index) :=
    Classical.choice (exists_scalarH2Data_of_first_partial_with_weak_H3 base hradius hradii function hfunction
      hessian third hhessian hthird hhessianL2 hthirdL2 index)
  obtain ⟨hregularizerData⟩ := exists_scalarH2Data_of_contDiffAt_two region compact isOpen_ball
    (isCompact_closedBall base outerRadius) hsubset scaledRegularizer hscaledRegularizer
  obtain ⟨hweightData⟩ := exists_scalarH2Data_of_contDiffAt_two region compact isOpen_ball
    (isCompact_closedBall base outerRadius) hsubset weight hweight
  obtain ⟨hforcingData⟩ := exists_scalarH2Data_of_contDiffAt_two region compact isOpen_ball
    (isCompact_closedBall base outerRadius) hsubset scaledForcing hscaledForcing
  have hgradient : ContinuousOn (gradient function) compact := by
    unfold gradient
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    exact fun point hp => ((hfunction point hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hoperator : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousAt.continuousWithinAt)
  have hradicandEq (point : SpatialPoint) : radicand point =
      ⟪Elliptic.matrixCLM (coefficient point) (gradient function point), gradient function point⟫ +
        scaledRegularizer point ^ 2 := by
    have hcoordinates : (fun index => vector index point) =
        (fun index => gradient function point index) := by
      funext index
      exact (gradient_coordinate_apply function point index).symm
    change (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      coefficient point first second * vector first point * vector second point) +
      scaledRegularizer point ^ 2 = _
    simp_rw [show ∀ index, vector index point = gradient function point index from fun index =>
      congrFun hcoordinates index]
    rw [coordinate_quadratic_eq_inner]
  have hradicandContinuous : ContinuousOn radicand compact := by
    have hregularizerContinuous : ContinuousOn scaledRegularizer compact :=
      fun point hp => (hscaledRegularizer point hp).continuousAt.continuousWithinAt
    have h := ((hoperator.clm_apply hgradient).inner hgradient).add
      (hregularizerContinuous.pow 2)
    exact h.congr (fun point _ => hradicandEq point)
  have hradicandPositive (point : SpatialPoint) (hp : point ∈ compact) : 0 < radicand point := by
    rw [hradicandEq]
    exact add_pos_of_nonneg_of_pos (hcoercive point hp _) (sq_pos_of_ne_zero
      (mul_ne_zero hscale (hregularizerNonzero point hp)))
  obtain ⟨lower, hlower, hlowerBound⟩ :=
    (isCompact_closedBall base outerRadius).exists_forall_le' hradicandContinuous hradicandPositive
  obtain ⟨upper, hupper⟩ := (isCompact_closedBall base outerRadius).exists_bound_of_continuousOn hradicandContinuous
  have hvalues : ∀ᵐ point ∂volume.restrict region, radicand point ∈ Icc lower upper := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    exact ⟨hlowerBound point (hsubset hp),
      (le_abs_self (radicand point)).trans (hupper point (hsubset hp))⟩
  have hresult := regularized_quadratic_source_H2 region isOpen_ball entry vector
    scaledRegularizer weight scaledForcing hcoefficientData hvectorData hregularizerData
    hweightData hforcingData hlower hvalues
  refine ⟨ScalarH2Data.ofEq ?_ hresult⟩
  funext point
  change weight point * Real.sqrt (radicand point) + scaledForcing point = _
  rw [hradicandEq]
  rfl

end JSPPenrose.WeakRegularizedSource
