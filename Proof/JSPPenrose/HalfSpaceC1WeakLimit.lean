module

public import JSPPenrose.WeakScalarEquationLimit
public import JSPPenrose.LiftedShearedSourceIdentity
public import JSPPenrose.ShearedScalarWeakForm
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
The half-space weak equation passes to a compact C1 limit, including
tests whose support meets the flat boundary. Integrals use continuous
within-derivative representatives on a closed half-ball. The spherical
boundary and flat face are null sets for volume.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity
open NeumannReflection

theorem tendstoUniformlyOn_continuous_family
    {E V : Type*} [MetricSpace E] [NormedAddCommGroup V] [ProperSpace V]
    {compact : Set E} (hcompact : IsCompact compact)
    (family : E → V → ℝ)
    (hfamily : ContinuousOn (fun pair : E × V => family pair.1 pair.2) (compact ×ˢ univ))
    {sequence : ℕ → E → V} {limit : E → V}
    (hlimit : ContinuousOn limit compact)
    (hconvergence : TendstoUniformlyOn sequence limit atTop compact) :
    TendstoUniformlyOn (fun index point => family point (sequence index point))
      (fun point => family point (limit point)) atTop compact := by
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hlimit
  let radius : ℝ := max 0 bound + 1
  have hlimitBound (point : E) (hpoint : point ∈ compact) : ‖limit point‖ ≤ max 0 bound :=
    (hbound point hpoint).trans (le_max_right _ _)
  have hlimitInside (point : E) (hpoint : point ∈ compact) :
      limit point ∈ Metric.closedBall (0 : V) radius := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hlimitBound point hpoint).trans (by dsimp [radius]; linarith)
  have hsequenceInside : ∀ᶠ index in atTop, ∀ point ∈ compact,
      sequence index point ∈ Metric.closedBall (0 : V) radius := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconvergence 1 zero_lt_one] with index hindex
    intro point hpoint
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdistance := hindex point hpoint
    rw [dist_comm, dist_eq_norm] at hdistance
    have htriangle := norm_sub_norm_le (sequence index point) (limit point)
    have hlast := hlimitBound point hpoint
    dsimp [radius]
    linarith
  have huniform := (hcompact.prod (isCompact_closedBall (0 : V) radius)).uniformContinuousOn_of_continuous
    (hfamily.mono (prod_mono Subset.rfl (subset_univ _)))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hclose⟩ := Metric.uniformContinuousOn_iff.mp huniform epsilon hepsilon
  filter_upwards [hsequenceInside, Metric.tendstoUniformlyOn_iff.mp hconvergence delta hdelta]
    with index hinside hindex
  intro point hpoint
  exact hclose (point, limit point) ⟨hpoint, hlimitInside point hpoint⟩
    (point, sequence index point) ⟨hpoint, hinside point hpoint⟩
    (by simpa only [dist_prod_same_left] using hindex point hpoint)

def coordinateWeakResidual
    (coefficient : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (derivative : SpatialIndex → SpatialPoint → ℝ)
    (source test : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  (∑ column, (∑ row, coefficient point row column * derivative row point) *
    partialD column test point) - source point * test point

theorem coordinateWeakResidual_eq_zero_off_support
    (coefficient : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (derivative : SpatialIndex → SpatialPoint → ℝ)
    (source test : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∉ tsupport test) :
    coordinateWeakResidual coefficient derivative source test point = 0 := by
  have htest : test point = 0 := image_eq_zero_of_notMem_tsupport hpoint
  have hpartial (index : SpatialIndex) : partialD index test point = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hpoint (tsupport_partialD_subset index test h))
  simp only [coordinateWeakResidual, htest, hpartial, mul_zero, Finset.sum_const_zero, sub_self]

theorem halfSpace_residual_eq_closedHalfBall
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficient : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (function source : SpatialPoint → ℝ)
    (derivative : SpatialIndex → SpatialPoint → ℝ) (representedSource : SpatialPoint → ℝ)
    (test : SpatialPoint → ℝ) (hsupport : tsupport test ⊆ Metric.ball base radius)
    (hderivative : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace normal, ∀ index,
      derivative index point = partialD index function point)
    (hsource : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace normal,
      representedSource point = source point) :
    (∫ point in upperHalfSpace normal,
      coordinateWeakResidual coefficient (fun index => partialD index function) source test point) =
      ∫ point in Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal},
        coordinateWeakResidual coefficient derivative representedSource test point := by
  let upper := Metric.ball base radius ∩ upperHalfSpace normal
  let residual := coordinateWeakResidual coefficient (fun index => partialD index function) source test
  have houtside (point : SpatialPoint) (hpoint : point ∉ Metric.ball base radius) : residual point = 0 :=
    coordinateWeakResidual_eq_zero_off_support coefficient _ source test
      (fun h => hpoint (hsupport h))
  have hindicator : (Metric.ball base radius).indicator residual = residual := by
    funext point
    by_cases hpoint : point ∈ Metric.ball base radius
    · exact indicator_of_mem hpoint residual
    · rw [indicator_of_notMem hpoint, houtside point hpoint]
  have hshrink : (∫ point in upperHalfSpace normal, residual point) = ∫ point in upper, residual point := by
    calc
      _ = ∫ point in upperHalfSpace normal, (Metric.ball base radius).indicator residual point := by
        rw [hindicator]
      _ = _ := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
  change (∫ point in upperHalfSpace normal, residual point) = _
  rw [hshrink]
  calc
    _ = ∫ point in upper, coordinateWeakResidual coefficient derivative representedSource test point := by
      apply setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
      intro point hpoint
      simp only [residual, coordinateWeakResidual, hderivative point hpoint, hsource point hpoint]
    _ = _ := setIntegral_congr_set
      (RegularizedNorm.open_halfBall_ae_eq_closed_halfBall normal base radius)

theorem halfSpace_residual_integrable_of_closedHalfBall
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficient : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (function source : SpatialPoint → ℝ)
    (derivative : SpatialIndex → SpatialPoint → ℝ) (representedSource : SpatialPoint → ℝ)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
    (hsupport : tsupport test ⊆ Metric.ball base radius)
    (hcoefficient : ∀ row column, ContinuousOn (fun point => coefficient point row column)
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hderivativeContinuous : ∀ index, ContinuousOn (derivative index)
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hsourceContinuous : ContinuousOn representedSource
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hderivative : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace normal, ∀ index,
      derivative index point = partialD index function point)
    (hsource : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace normal,
      representedSource point = source point) :
    IntegrableOn (coordinateWeakResidual coefficient (fun index => partialD index function) source test)
      (upperHalfSpace normal) volume := by
  let compact := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}
  let upper := Metric.ball base radius ∩ upperHalfSpace normal
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hpartial (index : SpatialIndex) : Continuous (partialD index test) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcontinuous : ContinuousOn (coordinateWeakResidual coefficient derivative representedSource test) compact :=
    (continuousOn_finsetSum _ fun column _ =>
      (continuousOn_finsetSum _ fun row _ =>
        (hcoefficient row column).mul (hderivativeContinuous row)).mul
          (hpartial column).continuousOn).sub (hsourceContinuous.mul htest.continuous.continuousOn)
  have hintegrable := (hcontinuous.integrableOn_compact hcompact).congr_set_ae
    (RegularizedNorm.open_halfBall_ae_eq_closed_halfBall normal base radius)
  have hraw : IntegrableOn
      (coordinateWeakResidual coefficient (fun index => partialD index function) source test) upper volume := by
    apply hintegrable.congr_fun _ (Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
    intro point hpoint
    simp only [coordinateWeakResidual, hderivative point hpoint, hsource point hpoint]
  apply hraw.of_forall_sdiff_eq_zero (measurableSet_upperHalfSpace normal)
  intro point hpoint
  apply coordinateWeakResidual_eq_zero_off_support
  intro hsupportPoint
  exact hpoint.2 ⟨hsupport hsupportPoint, hpoint.1⟩

theorem halfSpace_weak_residual_limit
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficient : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (hcoefficient : ∀ row column, ContinuousOn (fun point => coefficient point row column)
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (sequence : ℕ → SpatialPoint → ℝ) (limit : SpatialPoint → ℝ)
    (sourceSequence : ℕ → SpatialPoint → ℝ) (source : SpatialPoint → ℝ)
    (representedSequence : ℕ → SpatialPoint → ℝ) (representedSource : SpatialPoint → ℝ)
    (hsequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index)
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hlimit : ContDiffOn ℝ 1 limit
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hunique : UniqueDiffOn ℝ
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index)
        (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
      (fderivWithin ℝ limit (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
      atTop (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hsourceSequence : ∀ᶠ index in atTop, ContinuousOn (representedSequence index)
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hsource : ContinuousOn representedSource
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hsourceConvergence : TendstoUniformlyOn representedSequence representedSource atTop
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}))
    (hsourceEquality : ∀ᶠ index in atTop,
      ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace normal,
        representedSequence index point = sourceSequence index point)
    (hlimitEquality : ∀ point ∈ Metric.ball base radius ∩ upperHalfSpace normal,
      representedSource point = source point)
    (hequation : ∀ᶠ index in atTop, ∀ test : SpatialPoint → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ Metric.ball base radius →
      (∫ point in upperHalfSpace normal,
        coordinateWeakResidual coefficient (fun direction => partialD direction (sequence index))
          (sourceSequence index) test point) = 0) :
    ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      IntegrableOn (coordinateWeakResidual coefficient (fun direction => partialD direction limit)
        source test) (upperHalfSpace normal) volume ∧
      (∫ point in upperHalfSpace normal,
        coordinateWeakResidual coefficient (fun direction => partialD direction limit) source test point) = 0 := by
  let compact := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}
  let derivative (function : SpatialPoint → ℝ) (index : SpatialIndex) (point : SpatialPoint) : ℝ :=
    fderivWithin ℝ function compact point (spatialDirection index)
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hneighborhood (point : SpatialPoint) (hpoint : point ∈ Metric.ball base radius ∩ upperHalfSpace normal) :
      compact ∈ 𝓝 point := by
    have hopen : IsOpen (Metric.ball base radius ∩ upperHalfSpace normal) :=
      Metric.isOpen_ball.inter
        (isOpen_lt (f := fun _ : SpatialPoint => (0 : ℝ))
          (g := fun other : SpatialPoint => other normal) continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
    apply Filter.mem_of_superset (hopen.mem_nhds hpoint)
    intro other hother
    refine ⟨Metric.ball_subset_closedBall hother.1, ?_⟩
    change 0 ≤ other normal
    exact (show 0 < other normal from hother.2).le
  have hderivative (function : SpatialPoint → ℝ) (point : SpatialPoint)
      (hpoint : point ∈ Metric.ball base radius ∩ upperHalfSpace normal) (index : SpatialIndex) :
      derivative function index point = partialD index function point := by
    dsimp only [derivative, partialD]
    rw [fderivWithin_of_mem_nhds (hneighborhood point hpoint)]
    rfl
  have hderivativeContinuous (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function compact)
      (index : SpatialIndex) : ContinuousOn (derivative function index) compact :=
    (hfunction.continuousOn_fderivWithin hunique le_rfl).clm_apply continuousOn_const
  intro test htest hsupport hsupportBall
  have htestDerivative (direction : SpatialIndex) : Continuous (partialD direction test) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have htermContinuous (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function compact)
      (row column : SpatialIndex) : ContinuousOn
      (fun point => coefficient point row column * derivative function row point * partialD column test point)
      compact :=
    ((hcoefficient row column).mul (hderivativeContinuous function hfunction row)).mul
      (htestDerivative column).continuousOn
  have htermLimit (row column : SpatialIndex) : Tendsto
      (fun index => ∫ point in compact,
        coefficient point row column * derivative (sequence index) row point * partialD column test point)
      atTop (𝓝 (∫ point in compact,
        coefficient point row column * derivative limit row point * partialD column test point)) := by
    let evaluation : (SpatialPoint →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (spatialDirection row)
    have hpartialConvergence := evaluation.uniformContinuous.comp_tendstoUniformlyOn hderivatives
    have hweight := (hcoefficient row column).mul (htestDerivative column).continuousOn
    simpa only [derivative, Pi.mul_apply, Function.comp_apply,
      mul_left_comm, mul_comm, mul_assoc] using
      tendsto_compact_integral_mul_of_uniform hcompact
        (hsequence.mono fun _ h => hderivativeContinuous _ h row)
        (hderivativeContinuous limit hlimit row) hweight hpartialConvergence
  have hsourceLimit := tendsto_compact_integral_mul_of_uniform hcompact
    hsourceSequence hsource htest.continuous.continuousOn hsourceConvergence
  have hintegral (function rhs : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function compact)
      (hrhs : ContinuousOn rhs compact) :
      (∫ point in compact, coordinateWeakResidual coefficient (derivative function) rhs test point) =
        (∑ column, ∑ row, ∫ point in compact,
          coefficient point row column * derivative function row point * partialD column test point) -
        ∫ point in compact, rhs point * test point := by
    have hterm (row column : SpatialIndex) :=
      (htermContinuous function hfunction row column).integrableOn_compact (μ := volume) hcompact
    have hsourceIntegrable : IntegrableOn (fun point => rhs point * test point) compact volume :=
      (hrhs.mul htest.continuous.continuousOn).integrableOn_compact (μ := volume) hcompact
    simp only [coordinateWeakResidual, Finset.sum_mul]
    rw [integral_sub (integrable_finsetSum _ fun column _ =>
      integrable_finsetSum _ fun row _ => hterm row column) hsourceIntegrable]
    congr 1
    rw [integral_finsetSum _ fun column _ => integrable_finsetSum _ fun row _ => hterm row column]
    apply Finset.sum_congr rfl
    intro column _
    exact integral_finsetSum _ fun row _ => hterm row column
  have hsumLimit := tendsto_finsetSum Finset.univ fun column _ =>
    tendsto_finsetSum Finset.univ fun row _ => htermLimit row column
  have hresidualLimit : Tendsto
      (fun index => ∫ point in compact,
        coordinateWeakResidual coefficient (derivative (sequence index)) (representedSequence index) test point)
      atTop (𝓝 (∫ point in compact,
        coordinateWeakResidual coefficient (derivative limit) representedSource test point)) := by
    rw [hintegral limit representedSource hlimit hsource]
    apply (hsumLimit.sub hsourceLimit).congr'
    filter_upwards [hsequence, hsourceSequence] with index hindex hsourceIndex
    exact (hintegral (sequence index) (representedSequence index) hindex hsourceIndex).symm
  have hequal : ∀ᶠ index in atTop,
      (∫ point in compact,
        coordinateWeakResidual coefficient (derivative (sequence index)) (representedSequence index) test point) = 0 := by
    filter_upwards [hequation, hsourceEquality] with index hindex hsourceIndex
    rw [← halfSpace_residual_eq_closedHalfBall normal base radius coefficient (sequence index)
      (sourceSequence index) (derivative (sequence index)) (representedSequence index) test
        hsupportBall (hderivative (sequence index)) hsourceIndex]
    exact hindex test htest hsupport hsupportBall
  have hzero : (∫ point in compact,
      coordinateWeakResidual coefficient (derivative limit) representedSource test point) = 0 :=
    tendsto_nhds_unique hresidualLimit (tendsto_const_nhds.congr' (hequal.mono fun _ h => h.symm))
  refine ⟨halfSpace_residual_integrable_of_closedHalfBall normal base radius coefficient limit source
    (derivative limit) representedSource test htest hsupportBall hcoefficient
      (hderivativeContinuous limit hlimit) hsource (hderivative limit) hlimitEquality, ?_⟩
  rw [halfSpace_residual_eq_closedHalfBall normal base radius coefficient limit source
    (derivative limit) representedSource test hsupportBall (hderivative limit) hlimitEquality]
  exact hzero

namespace RegularizedNorm

theorem shiftedWeightedCoordinateSourceWithin_tendstoUniformlyOn_zero
    {compact : Set SpatialPoint} (hcompact : IsCompact compact) (hunique : UniqueDiffOn ℝ compact)
    (coefficient : TensorField) (weight regularizer forcing lift : SpatialPoint → ℝ)
    (hcoefficient : ContinuousOn coefficient compact)
    (hweight : ContinuousOn weight compact) (hregularizer : ContinuousOn regularizer compact)
    (hforcing : ContinuousOn forcing compact) (hlift : ContDiffOn ℝ 1 lift compact)
    (sequence : ℕ → SpatialPoint → ℝ) (limit : SpatialPoint → ℝ)
    (hsequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index) compact)
    (hlimit : ContDiffOn ℝ 1 limit compact)
    (scales : ℕ → ℝ) (hscales : Tendsto scales atTop (𝓝 0))
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index) compact)
      (fderivWithin ℝ limit compact) atTop compact) :
    TendstoUniformlyOn
      (fun index => shiftedWeightedCoordinateSourceWithin compact coefficient weight regularizer forcing
        lift (sequence index) (scales index))
      (fun point => weight point * Real.sqrt
        (⟪Elliptic.matrixCLM (coefficient point) (gradientWithin limit compact point),
          gradientWithin limit compact point⟫)) atTop compact := by
  let family (point : SpatialPoint) (jet : (SpatialPoint →L[ℝ] ℝ) × ℝ) : ℝ :=
    weight point * Real.sqrt
      (⟪Elliptic.matrixCLM (coefficient point)
          ((InnerProductSpace.toDual ℝ SpatialPoint).symm
            (jet.1 + jet.2 • fderivWithin ℝ lift compact point)),
        (InnerProductSpace.toDual ℝ SpatialPoint).symm
          (jet.1 + jet.2 • fderivWithin ℝ lift compact point)⟫ +
        (jet.2 * regularizer point) ^ 2) + jet.2 * forcing point
  have hliftDerivative : ContinuousOn (fderivWithin ℝ lift compact) compact :=
    hlift.continuousOn_fderivWithin hunique le_rfl
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hmatrixOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) =>
        Elliptic.matrixCLM (coefficient pair.1)) (compact ×ˢ univ) :=
    hmatrix.comp_continuousOn (hcoefficient.comp continuousOn_fst (fun _ h => h.1))
  have hliftOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => fderivWithin ℝ lift compact pair.1)
      (compact ×ˢ univ) := hliftDerivative.comp continuousOn_fst (fun _ h => h.1)
  have hjet : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) =>
        pair.2.1 + pair.2.2 • fderivWithin ℝ lift compact pair.1) (compact ×ˢ univ) :=
    ((continuous_fst.comp continuous_snd).continuousOn).add
      (((continuous_snd.comp continuous_snd).continuousOn).smul hliftOn)
  have hvector := (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn hjet
  have hweightOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => weight pair.1)
      (compact ×ˢ univ) := hweight.comp continuousOn_fst (fun _ h => h.1)
  have hregularizerOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => regularizer pair.1)
      (compact ×ˢ univ) := hregularizer.comp continuousOn_fst (fun _ h => h.1)
  have hforcingOn : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => forcing pair.1)
      (compact ×ˢ univ) := hforcing.comp continuousOn_fst (fun _ h => h.1)
  have hfamily : ContinuousOn
      (fun pair : SpatialPoint × ((SpatialPoint →L[ℝ] ℝ) × ℝ) => family pair.1 pair.2)
      (compact ×ˢ univ) := by
    exact (hweightOn.mul
      ((((hmatrixOn.clm_apply hvector).inner hvector).add
        ((((continuous_snd.comp continuous_snd).continuousOn).mul
          hregularizerOn).pow 2)).sqrt)).add
      (((continuous_snd.comp continuous_snd).continuousOn).mul
        hforcingOn)
  have hjets : TendstoUniformlyOn
      (fun index point => (fderivWithin ℝ (sequence index) compact point, scales index))
      (fun point => (fderivWithin ℝ limit compact point, (0 : ℝ))) atTop compact := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hderivatives epsilon hepsilon,
      Metric.tendsto_nhds.mp hscales epsilon hepsilon] with index hderivative hscale
    intro point hpoint
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hderivative point hpoint, by rwa [dist_comm]⟩
  have hlimitJet : ContinuousOn
      (fun point => (fderivWithin ℝ limit compact point, (0 : ℝ))) compact :=
    (hlimit.continuousOn_fderivWithin hunique le_rfl).prodMk continuousOn_const
  have hfamilyLimit := tendstoUniformlyOn_continuous_family hcompact family hfamily hlimitJet hjets
  have hshiftedDerivative (index : ℕ) (hindex : ContDiffOn ℝ 1 (sequence index) compact)
      (point : SpatialPoint) (hpoint : point ∈ compact) :
      fderivWithin ℝ (fun other => sequence index other + scales index * lift other) compact point =
        fderivWithin ℝ (sequence index) compact point + scales index • fderivWithin ℝ lift compact point := by
    rw [fderivWithin_fun_add (hunique point hpoint)
      (hindex.differentiableOn one_ne_zero point hpoint)
      ((hlift.differentiableOn one_ne_zero point hpoint).const_mul (scales index)),
      fderivWithin_const_mul (hunique point hpoint)
        (hlift.differentiableOn one_ne_zero point hpoint)]
  apply (hfamilyLimit.congr_right (fun point _ => by
    simp only [family, zero_smul, add_zero, zero_mul, zero_pow two_ne_zero, gradientWithin])).congr
  filter_upwards [hsequence] with index hindex
  intro point hpoint
  simp only [shiftedWeightedCoordinateSourceWithin, weightedCoordinateSourceWithin, metricValue,
    gradientWithin, hshiftedDerivative index hindex point hpoint, family]

end RegularizedNorm

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem corrected_regularized_equation_at
    (data : SmoothInitialData M) (raw lift drift regularizer forcing : M → ℝ)
    (scale : ℝ) (point : M)
    (hraw : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 raw point)
    (hlift : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift point)
    (hequation : -data.laplacian raw point =
      data.regularizedLaplacianSource raw drift
        (fun other => scale * regularizer other) (fun other => scale * forcing other) point) :
    -data.laplacian (fun other => raw other - scale * lift other) point =
      data.regularizedLaplacianSource
        (fun other => (raw other - scale * lift other) + scale * lift other) drift
        (fun other => scale * regularizer other) (fun other => scale * forcing other) point +
      scale * data.laplacian lift point := by
  have hscaled : data.laplacian (fun other => scale * lift other) point =
      scale * data.laplacian lift point := by
    simpa only [zero_add] using data.laplacian_affine_at lift hlift 0 scale
  have hequal : (fun other => (raw other - scale * lift other) + scale * lift other) = raw := by
    funext other
    exact sub_add_cancel _ _
  rw [hequal, data.laplacian_sub_at raw (fun other => scale * lift other) point hraw
    (contMDiffAt_const.mul hlift), hscaled]
  linarith

theorem corrected_neumann_at
    (data : SmoothInitialData M) (raw lift : M → ℝ) (scale : ℝ) (point : BoundaryPoint M)
    (hraw : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) raw point.val)
    (hlift : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) lift point.val)
    (hrawNeumann : mvfderiv (I := 𝓡∂ 3) raw point.val (data.boundaryUnitNormal.value point) = -scale)
    (hliftNeumann : mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    mvfderiv (I := 𝓡∂ 3) (fun other => raw other - scale * lift other) point.val
      (data.boundaryUnitNormal.value point) = 0 := by
  have hscaled := congrArg
    (fun differential : SpatialTangent point.val →L[ℝ] ℝ => differential (data.boundaryUnitNormal.value point))
    (affine_mvfderiv hlift 0 scale)
  have hscaled' : mvfderiv (I := 𝓡∂ 3) (fun other => scale * lift other) point.val
      (data.boundaryUnitNormal.value point) = -scale := by
    simpa only [zero_add, smul_apply, smul_eq_mul, hliftNeumann, mul_neg, mul_one] using hscaled
  let normal : SpatialTangent point.val := data.boundaryUnitNormal.value point
  have hderivative := mvfderiv_fun_sub (g := raw) (g' := fun other => scale * lift other)
    hraw (mdifferentiableAt_const.mul hlift)
  have hvalue := congrArg (fun differential : SpatialTangent point.val →L[ℝ] ℝ =>
    differential normal) hderivative
  change mvfderiv (I := 𝓡∂ 3) (fun other => raw other - scale * lift other) point.val normal =
    mvfderiv (I := 𝓡∂ 3) raw point.val normal -
      mvfderiv (I := 𝓡∂ 3) (fun other => scale * lift other) point.val normal at hvalue
  exact hvalue.trans (sub_eq_zero.mpr (hrawNeumann.trans hscaled'.symm))

theorem integral_lifted_sheared_scalar_equation_test
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (function drift regularizer forcing lift : M → ℝ) (scale : ℝ)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hsource : ∀ point ∈ tsupport test, 0 ≤ point 0 → point ∈ change.source)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -data.laplacian function (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        data.regularizedLaplacianSource (fun other => function other + scale * lift other)
          drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
          (shearParametrization center (BoundaryShear.boundaryCoefficient 0
            (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) +
        scale * data.laplacian lift (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport test →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let scalar := function ∘ shearParametrization center coefficient
    IntegrableOn
        (coordinateWeakResidual (fun point row column => weightedInverseMetric metric point column row)
          (fun direction => partialD direction scalar)
          (liftedShearedSource center data coefficient function drift regularizer forcing lift scale) test)
        (upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in upperHalfSpace (0 : SpatialIndex),
        coordinateWeakResidual (fun point row column => weightedInverseMetric metric point column row)
          (fun direction => partialD direction scalar)
          (liftedShearedSource center data coefficient function drift regularizer forcing lift scale) test point) = 0 := by
  let rhs : M → ℝ := fun point =>
    data.regularizedLaplacianSource (fun other => function other + scale * lift other)
      drift (fun other => scale * regularizer other) (fun other => scale * forcing other) point +
      scale * data.laplacian lift point
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let scalar := function ∘ shearParametrization center coefficient
  let residual : SpatialPoint → ℝ := fun point =>
    (∑ column, (∑ row, weightedInverseMetric metric point column row *
      partialDerivative row scalar point) * partialDerivative column test point) -
      Real.sqrt (metric point).det * rhs (shearParametrization center coefficient point) * test point
  change IntegrableOn residual (upperHalfSpace (0 : SpatialIndex)) volume ∧
    (∫ point in upperHalfSpace (0 : SpatialIndex), residual point) = 0
  simpa only [residual, coefficient, metric, scalar, upperHalfSpace, Function.comp_apply] using
    integral_sheared_scalar_equation_test center data change hformula hforward hinverse hcoefficient
      hmaps function rhs test htest hsupport hsource hfunction hequation hneumann

theorem lifted_sheared_halfSpace_residual_of_C1_limit
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius : ℝ} (hradius : 0 < radius)
    (hpatch : Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0} ⊆ change.source)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (scales : ℕ → ℝ) (hscales : Tendsto scales atTop (𝓝 0))
    (hsequence : ∀ᶠ index in atTop, ∀ point ∈
      Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index)
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hlimit : ContDiffOn ℝ 1
      (limit ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ
        (sequence index ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
      (fderivWithin ℝ
        (limit ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
      atTop (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hequation : ∀ᶠ index in atTop, ∀ point ∈ Metric.ball base radius, 0 < point 0 →
      -data.laplacian (sequence index) (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        data.regularizedLaplacianSource (fun other => sequence index other + scales index * lift other)
          drift (fun other => scales index * regularizer other) (fun other => scales index * forcing other)
          (shearParametrization center (BoundaryShear.boundaryCoefficient 0
            (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) +
        scales index * data.laplacian lift (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ᶠ index in atTop, ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ Metric.ball base radius →
        mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let parametrization := shearParametrization center coefficient
    let scalar := limit ∘ parametrization
    let source := fun point => Real.sqrt (metric point).det * drift (parametrization point) *
      Real.sqrt (⟪coordinatePrincipal metric point (gradient scalar point), gradient scalar point⟫)
    ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      IntegrableOn (coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction scalar) source test) (upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction scalar) source test point) = 0 := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let parametrization := shearParametrization center coefficient
  let compact := Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let scalarSequence := fun index => sequence index ∘ parametrization
  let scalar := limit ∘ parametrization
  let weight := fun point => Real.sqrt (metric point).det * drift (parametrization point)
  let zeta := regularizer ∘ parametrization
  let beta := fun point => Real.sqrt (metric point).det *
    (forcing (parametrization point) + data.laplacian lift (parametrization point))
  let liftCoordinate := lift ∘ parametrization
  let representedSequence := fun index => RegularizedNorm.shiftedWeightedCoordinateSourceWithin compact
    (fun point => (metric point)⁻¹) weight zeta beta liftCoordinate (scalarSequence index) (scales index)
  let representedSource := fun point => weight point * Real.sqrt
    (⟪coordinatePrincipal metric point (gradientWithin scalar compact point),
      gradientWithin scalar compact point⟫)
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hupper : compact ⊆ range (𝓡∂ 3) := by
    intro point hpoint
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hunique : UniqueDiffOn ℝ compact := by
    have hbaseRange : base ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hbase.ge
    simpa only [compact, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ ∞ coefficient point :=
    (hcoefficient point (hpatch hpoint)).contDiffAt (change.open_source.mem_nhds (hpatch hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    exact hmaps ⟨hpatch hpoint, hupper hpoint⟩
  have hmetric : ContinuousOn metric compact := fun point hpoint =>
    (pulledBackBoundaryMetric_contDiffWithinAt center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint) (htarget point hpoint)).continuousWithinAt.mono hupper
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data coefficient (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart coefficient change hformula hforward hinverse
        (hpatch hpoint) ((hregular point hpoint).differentiableAt (by simp)))
  have hinverseMetric := tensorInverse_continuousOn hmetric
    (fun point hpoint => (hpositive point hpoint).det_pos.ne')
  have hparametrization : ContinuousOn parametrization compact := fun point hpoint =>
    (shearParametrization_continuousWithinAt center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint) (htarget point hpoint)).mono hupper
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) compact :=
    (((continuous_id : Continuous (fun value : CovariantTensor => value)).matrix_det).comp_continuousOn hmetric).sqrt
  have hweight : ContinuousOn weight compact := hdensity.mul (hdrift.comp_continuousOn hparametrization)
  have hzeta : ContinuousOn zeta compact := hregularizer.comp_continuousOn hparametrization
  have hbeta : ContinuousOn beta compact := hdensity.mul
    ((hforcing.comp_continuousOn hparametrization).add
      (((show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) from
        fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))).continuous).comp_continuousOn hparametrization))
  have hliftCoordinate : ContDiffOn ℝ 1 liftCoordinate compact := by
    intro point hpoint
    exact ((shearScalar_contDiffWithinAt_two center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) lift (hregular point hpoint) (htarget point hpoint)
      ((hlift.contMDiffAt (x := parametrization point)).of_le (by simp))).of_le (by norm_num)).mono hupper
  have hscalarSequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (scalarSequence index) compact := by
    filter_upwards [hsequence] with index hindex
    intro point hpoint
    exact ((shearScalar_contDiffWithinAt_two center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (sequence index) (hregular point hpoint)
      (htarget point hpoint) (hindex point hpoint)).of_le (by norm_num)).mono hupper
  have hrepresentedSequence : ∀ᶠ index in atTop, ContinuousOn (representedSequence index) compact := by
    filter_upwards [hscalarSequence] with index hindex
    have hshifted : ContDiffOn ℝ 1
        (fun point => scalarSequence index point + scales index * liftCoordinate point) compact :=
      hindex.add (contDiffOn_const.mul hliftCoordinate)
    have hgradient := (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hshifted.continuousOn_fderivWithin hunique le_rfl)
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact (hweight.mul ((((hmatrix.comp_continuousOn hinverseMetric).clm_apply hgradient).inner hgradient).add
      ((continuousOn_const.mul hzeta).pow 2)).sqrt).add (continuousOn_const.mul hbeta)
  have hgradientLimit := (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    (hlimit.continuousOn_fderivWithin hunique le_rfl)
  have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hrepresentedSource : ContinuousOn representedSource compact :=
    hweight.mul (((hmatrix.comp_continuousOn hinverseMetric).clm_apply hgradientLimit).inner hgradientLimit).sqrt
  have hsourceConvergence : TendstoUniformlyOn representedSequence representedSource atTop compact :=
    RegularizedNorm.shiftedWeightedCoordinateSourceWithin_tendstoUniformlyOn_zero hcompact hunique
      (fun point => (metric point)⁻¹) weight zeta beta liftCoordinate hinverseMetric hweight hzeta hbeta
      hliftCoordinate scalarSequence scalar hscalarSequence hlimit scales hscales hderivatives
  have hneighborhood (point : SpatialPoint) (hpoint : point ∈ Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex)) :
      compact ∈ 𝓝 point := by
    have hopen : IsOpen (Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex)) :=
      Metric.isOpen_ball.inter
        (isOpen_lt (f := fun _ : SpatialPoint => (0 : ℝ))
          (g := fun other : SpatialPoint => other (0 : SpatialIndex)) continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
    apply Filter.mem_of_superset (hopen.mem_nhds hpoint)
    intro other hother
    refine ⟨Metric.ball_subset_closedBall hother.1, ?_⟩
    change 0 ≤ other (0 : SpatialIndex)
    exact (show 0 < other (0 : SpatialIndex) from hother.2).le
  have hsourceEquality : ∀ᶠ index in atTop, ∀ point ∈
      Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex),
      representedSequence index point =
        liftedShearedSource center data coefficient (sequence index) drift regularizer forcing lift (scales index) point := by
    filter_upwards [hsequence] with index hindex
    intro point hpoint
    have hpointPositive : 0 < point (0 : SpatialIndex) := hpoint.2
    have hpointCompact : point ∈ compact := by
      change point ∈ Metric.closedBall base radius ∧ 0 ≤ point (0 : SpatialIndex)
      exact ⟨Metric.ball_subset_closedBall hpoint.1, hpointPositive.le⟩
    symm
    exact liftedShearedSource_eq_shiftedWeightedCoordinateSourceWithin center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) change hformula hforward hinverse
      (hneighborhood point hpoint) (hpatch hpointCompact) hpoint.2
      ((hregular point hpointCompact).differentiableAt (by simp))
      (by rw [hformula]; exact htarget point hpointCompact)
      (sequence index) drift regularizer forcing lift (scales index)
      ((hindex point hpointCompact).mdifferentiableAt (by norm_num))
      (hlift.mdifferentiableAt (by simp))
  have hlimitEquality (point : SpatialPoint)
      (hpoint : point ∈ Metric.ball base radius ∩ upperHalfSpace (0 : SpatialIndex)) :
      representedSource point = weight point * Real.sqrt
        (⟪coordinatePrincipal metric point (gradient scalar point), gradient scalar point⟫) := by
    dsimp only [representedSource, gradientWithin, gradient]
    rw [fderivWithin_of_mem_nhds (hneighborhood point hpoint)]
  have hprincipal (row column : SpatialIndex) : ContinuousOn
      (fun point => weightedInverseMetric metric point column row) compact := by
    change ContinuousOn (fun point => Real.sqrt (metric point).det *
      (metric point)⁻¹ column row) compact
    have hentry : ContinuousOn (fun point => (metric point)⁻¹ column row) compact := by
      change ContinuousOn ((tensorEntryMap column row) ∘ (fun point => (metric point)⁻¹)) compact
      exact (tensorEntryMap column row).continuous.comp_continuousOn hinverseMetric
    exact hdensity.mul hentry
  apply halfSpace_weak_residual_limit 0 base radius
    (fun point row column => weightedInverseMetric metric point column row) hprincipal
    scalarSequence scalar
    (fun index => liftedShearedSource center data coefficient (sequence index)
      drift regularizer forcing lift (scales index))
    (fun point => weight point * Real.sqrt
      (⟪coordinatePrincipal metric point (gradient scalar point), gradient scalar point⟫))
    representedSequence representedSource hscalarSequence hlimit hunique hderivatives
    hrepresentedSequence hrepresentedSource hsourceConvergence hsourceEquality hlimitEquality
  filter_upwards [hsequence, hequation, hneumann] with index hindex hequationIndex hneumannIndex
  intro test htest hsupport hsupportBall
  exact (integral_lifted_sheared_scalar_equation_test center data change hformula hforward hinverse
    hcoefficient hmaps (sequence index) drift regularizer forcing lift (scales index) test
    (htest.of_le (by simp)) hsupport
    (fun point hpoint hnonnegative => hpatch ⟨Metric.ball_subset_closedBall (hsupportBall hpoint), hnonnegative⟩)
    (fun point hpoint hnonnegative => hindex point
      ⟨Metric.ball_subset_closedBall (hsupportBall hpoint), hnonnegative⟩)
    (fun point hpoint hpositive => hequationIndex point (hsupportBall hpoint) hpositive)
    (fun point hchart htestPoint => hneumannIndex point hchart (hsupportBall htestPoint))).2

end BoundaryPoint

end

end JSPPenrose
