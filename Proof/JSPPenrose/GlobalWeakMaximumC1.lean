module

public import JSPPenrose.WeakHopfC1
public import JSPPenrose.ScalarMinimum

/-!
Global constancy and vanishing from coordinate neighborhoods carrying
actual weak divergence equations. A coordinate representative may cover
a doubled boundary neighborhood, with a continuous pullback to the original
space. The local conclusion is derived by the C1 weak strong maximum theorem.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {X : Type*} [TopologicalSpace X]

/-- The coordinate data needed to invoke the weak strong maximum theorem
near a point, including a parametrization for each point of a doubled patch. -/
structure LocalWeakCoordinateModel (function : X → ℝ) (center : X) where
  region : Set SpatialPoint
  isOpen_region : IsOpen region
  isPreconnected_region : IsPreconnected region
  base : SpatialPoint
  base_mem : base ∈ region
  coordinate : X → SpatialPoint
  continuousAt_coordinate : ContinuousAt coordinate center
  coordinate_center : coordinate center = base
  parametrization : SpatialPoint → X
  representative : SpatialPoint → ℝ
  contDiff_representative : ContDiffOn ℝ 1 representative region
  representative_parametrization : ∀ point ∈ region, representative point = function (parametrization point)
  representative_base : representative base = function center
  represents_near_center : ∀ᶠ point in 𝓝 center, representative (coordinate point) = function point
  operator : FullEllipticOp 3
  lip : IsLipCoeff operator.toEllipticCoeff
  zero_potential : operator.c = fun _ => 0
  value : H1amb region
  source : L2D region
  solution : IsLocalWeakSolution operator region value source
  source_nonpos : ∀ᵐ point ∂volume.restrict region, (source point : ℝ) ≤ 0
  value_representative : (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] representative

theorem pairL_neg_left (operator : FullEllipticOp 3) {region : Set SpatialPoint}
    (value test : H1amb region) :
    pairL operator region (-value) test = -pairL operator region value test := by
  simp only [pairL_apply, PiLp.neg_apply, map_neg, inner_neg_left, Finset.sum_neg_distrib]
  ring

theorem isLocalWeakSolution_neg {operator : FullEllipticOp 3} {region : Set SpatialPoint}
    {value : H1amb region} {source : L2D region}
    (hsolution : IsLocalWeakSolution operator region value source) :
    IsLocalWeakSolution operator region (-value) (-source) := by
  refine ⟨(W12 region).neg_mem hsolution.1, fun test htest => ?_⟩
  rw [pairL_neg_left, hsolution.2 test htest, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_neg source] with point hpoint
  rw [hpoint]
  simp

def LocalWeakCoordinateModel.neg {function : X → ℝ} {center : X}
    (model : LocalWeakCoordinateModel function center) (hsource : model.source = 0) :
    LocalWeakCoordinateModel (fun point => -function point) center where
  region := model.region
  isOpen_region := model.isOpen_region
  isPreconnected_region := model.isPreconnected_region
  base := model.base
  base_mem := model.base_mem
  coordinate := model.coordinate
  continuousAt_coordinate := model.continuousAt_coordinate
  coordinate_center := model.coordinate_center
  parametrization := model.parametrization
  representative := fun point => -model.representative point
  contDiff_representative := model.contDiff_representative.neg
  representative_parametrization := fun point hpoint =>
    congrArg Neg.neg (model.representative_parametrization point hpoint)
  representative_base := congrArg Neg.neg model.representative_base
  represents_near_center := model.represents_near_center.mono fun _ hpoint => congrArg Neg.neg hpoint
  operator := model.operator
  lip := model.lip
  zero_potential := model.zero_potential
  value := -model.value
  source := -model.source
  solution := isLocalWeakSolution_neg model.solution
  source_nonpos := by
    rw [hsource, neg_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict model.region)] with point hpoint
    rw [hpoint]
    exact le_rfl
  value_representative := by
    filter_upwards [model.value_representative, Lp.coeFn_neg (model.value 0)]
      with point hfirst hsecond
    change ((-model.value 0) point : ℝ) = -model.representative point
    rw [hsecond]
    change -(model.value 0 point : ℝ) = -model.representative point
    rw [hfirst]

theorem LocalWeakCoordinateModel.eventually_eq_of_global_maximum
    {function : X → ℝ} {center : X} (model : LocalWeakCoordinateModel function center)
    (hmaximum : ∀ point, function point ≤ function center) :
    ∀ᶠ point in 𝓝 center, function point = function center := by
  have hconstant := weak_strong_maximum model.isOpen_region model.isPreconnected_region
    model.operator model.lip model.zero_potential model.contDiff_representative
    model.solution model.source_nonpos model.value_representative model.base_mem
    (fun point hpoint => by
      rw [model.representative_parametrization point hpoint, model.representative_base]
      exact hmaximum _)
  have hcoordinates : ∀ᶠ point in 𝓝 center, model.coordinate point ∈ model.region := by
    apply model.continuousAt_coordinate
    rw [model.coordinate_center]
    exact model.isOpen_region.mem_nhds model.base_mem
  filter_upwards [hcoordinates, model.represents_near_center] with point hregion hrep
  rw [← hrep, hconstant _ hregion, model.representative_base]

theorem constant_of_local_weak_coordinate_models [PreconnectedSpace X]
    {function : X → ℝ} (hcontinuous : Continuous function)
    (models : ∀ point, Nonempty (LocalWeakCoordinateModel function point))
    (maximum : X) (hmaximum : ∀ point, function point ≤ function maximum) :
    ∀ point, function point = function maximum := by
  let level : Set X := {point | function point = function maximum}
  have hopen : IsOpen level := by
    apply isOpen_iff_mem_nhds.mpr
    intro point hpoint
    obtain ⟨model⟩ := models point
    have hequal := model.eventually_eq_of_global_maximum (fun other => by
      rw [hpoint]
      exact hmaximum other)
    filter_upwards [hequal] with other hother
    exact hother.trans hpoint
  have hclosed : IsClosed level := isClosed_eq hcontinuous continuous_const
  have huniv : level = univ := (show IsClopen level from ⟨hclosed, hopen⟩).eq_univ ⟨maximum, rfl⟩
  intro point
  have : point ∈ level := by rw [huniv]; trivial
  exact this

/-- A noncompact connected space with local weak subsolution models has
no positive value if the continuous function tends to zero at infinity. -/
theorem nonpos_of_local_weak_coordinate_models_tendsto_zero
    [PreconnectedSpace X] [NoncompactSpace X]
    {function : X → ℝ} (hcontinuous : Continuous function)
    (models : ∀ point, Nonempty (LocalWeakCoordinateModel function point))
    (hlimit : Tendsto function (cocompact X) (𝓝 0)) :
    ∀ point, function point ≤ 0 := by
  intro point
  by_contra hnonpos
  have hpositive : 0 < function point := lt_of_not_ge hnonpos
  obtain ⟨maximum, hmaximal, -⟩ := exists_negative_global_minimum
    (fun other => -function other) hcontinuous.neg
    (by
      change Tendsto (fun other => -function other) (cocompact X) (𝓝 (0 : ℝ))
      simpa only [neg_zero] using hlimit.neg) point (neg_neg_of_pos hpositive)
  have hmaximum : ∀ other, function other ≤ function maximum := by
    intro other
    exact neg_le_neg_iff.mp (hmaximal (mem_univ other))
  have hconstant := constant_of_local_weak_coordinate_models hcontinuous models maximum hmaximum
  have hfunction : function = fun _ => function maximum := funext hconstant
  have hconstantLimit : Tendsto (fun _ : X => function maximum) (cocompact X) (𝓝 0) := by
    rwa [hfunction] at hlimit
  have hzero : function maximum = 0 := tendsto_nhds_unique tendsto_const_nhds hconstantLimit
  have hbound := hmaximum point
  rw [hzero] at hbound
  linarith

theorem zero_of_local_weak_coordinate_models_tendsto_zero
    [PreconnectedSpace X] [NoncompactSpace X]
    {function : X → ℝ} (hcontinuous : Continuous function)
    (positiveModels : ∀ point, Nonempty (LocalWeakCoordinateModel function point))
    (negativeModels : ∀ point, Nonempty (LocalWeakCoordinateModel (fun location => -function location) point))
    (hlimit : Tendsto function (cocompact X) (𝓝 0)) :
    ∀ point, function point = 0 := by
  have hnonpos := nonpos_of_local_weak_coordinate_models_tendsto_zero hcontinuous positiveModels hlimit
  have hnonneg := nonpos_of_local_weak_coordinate_models_tendsto_zero hcontinuous.neg negativeModels
    (by
      change Tendsto (fun other => -function other) (cocompact X) (𝓝 (0 : ℝ))
      simpa only [neg_zero] using hlimit.neg)
  intro point
  exact le_antisymm (hnonpos point) (neg_nonpos.mp (hnonneg point))

/-- Zero-source models supply the negative models by linearity of the same
fixed local operator. -/
theorem zero_of_homogeneous_local_weak_coordinate_models_tendsto_zero
    [PreconnectedSpace X] [NoncompactSpace X]
    {function : X → ℝ} (hcontinuous : Continuous function)
    (models : ∀ point, ∃ model : LocalWeakCoordinateModel function point, model.source = 0)
    (hlimit : Tendsto function (cocompact X) (𝓝 0)) :
    ∀ point, function point = 0 := by
  apply zero_of_local_weak_coordinate_models_tendsto_zero hcontinuous
  · intro point
    obtain ⟨model, -⟩ := models point
    exact ⟨model⟩
  · intro point
    obtain ⟨model, hsource⟩ := models point
    exact ⟨model.neg hsource⟩
  · exact hlimit

end JSPPenrose.WeakComparison
