module

public import JSPPenrose.ReflectedTangentialCoefficient
public import JSPPenrose.TangentialDifferentiatedWeakSolution
public import EllipticPdes.Regularity.Boundary.WeakQuotientRule

/-!
Weak division by a positive coefficient that is C1 from the upper side.
The reciprocal has a bounded Lipschitz extension from a compact half-ball.
The weak product rule then gives the quotient on its open upper half-ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff NNReal

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ}

def openUpperHalfBall (normal : Fin dimension) (base : CoordinateSpace dimension) (radius : ℝ) :
    Set (CoordinateSpace dimension) :=
  Metric.ball base radius ∩ upperHalfSpace normal

theorem isOpen_openUpperHalfBall (normal : Fin dimension) (base : CoordinateSpace dimension)
    (radius : ℝ) : IsOpen (openUpperHalfBall normal base radius) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous)

theorem upperHalfBallProjection_eventually_eq_id
    (normal : Fin dimension) (base : CoordinateSpace dimension) (radius : ℝ)
    (hradius : 0 ≤ radius) {point : CoordinateSpace dimension}
    (hpoint : point ∈ openUpperHalfBall normal base radius) :
    upperHalfBallProjection normal base radius hradius =ᶠ[𝓝 point] id := by
  filter_upwards [(isOpen_openUpperHalfBall normal base radius).mem_nhds hpoint] with other hother
  exact upperHalfBallProjection_eq_self normal base radius hradius
    ⟨Metric.ball_subset_closedBall hother.1, by
      change 0 ≤ other normal
      exact (show 0 < other normal from hother.2).le⟩

theorem exists_withinPartial_bound_halfBall
    (normal direction : Fin dimension) (base : CoordinateSpace dimension) (radius : ℝ)
    (coefficient : CoordinateSpace dimension → ℝ)
    (hcoefficient : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal direction coefficient point| ≤ bound := by
  have hcompact : IsCompact (Metric.closedBall base radius ∩ closedUpperHalfSpace normal) :=
    (isCompact_closedBall base radius).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hcontinuous : ContinuousOn (withinPartial normal direction coefficient)
      (Metric.closedBall base radius ∩ closedUpperHalfSpace normal) := by
    intro point hpoint
    exact (((hcoefficient point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hpoint.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  refine ⟨max bound 0, le_max_right _ _, ?_⟩
  intro point hpoint
  calc
    |withinPartial normal direction coefficient point| ≤ bound := by
      simpa only [Real.norm_eq_abs] using hbound point hpoint
    _ ≤ max bound 0 := le_max_left _ _

theorem exists_lipschitz_positive_reciprocal_extension
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (coefficient : CoordinateSpace dimension → ℝ)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficient : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ coefficient point) :
    ∃ reciprocal : CoordinateSpace dimension → ℝ, ∃ constant : ℝ≥0,
      LipschitzWith constant reciprocal ∧ (∀ point, |reciprocal point| ≤ ellipticity⁻¹) ∧
      ∀ point ∈ openUpperHalfBall normal base radius,
        reciprocal =ᶠ[𝓝 point] (fun other => (coefficient other)⁻¹) := by
  let region := Metric.closedBall base radius ∩ closedUpperHalfSpace normal
  let projection := upperHalfBallProjection normal base radius hradius
  let reciprocal := (fun point => (coefficient point)⁻¹) ∘ projection
  have hcompact : IsCompact region := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hconvex : Convex ℝ region := (convex_closedBall base radius).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  have hprojection (point : CoordinateSpace dimension) : projection point ∈ region :=
    upperHalfBallProjection_mem normal base hbase radius hradius point
  have hsmooth : ContDiffOn ℝ 1 (fun point => (coefficient point)⁻¹) region := by
    intro point hpoint
    exact ((hcoefficient point hpoint).inv
      (lt_of_lt_of_le hellipticity (hpositive point hpoint)).ne').mono inter_subset_right
  obtain ⟨constant, hconstant⟩ := hsmooth.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  have hreciprocal : LipschitzWith constant reciprocal := by
    have h := hconstant.comp
      ((upperHalfBallProjection_lipschitzWith normal base radius hradius).lipschitzOnWith (s := univ))
      (fun point _ => hprojection point)
    simpa only [reciprocal, projection, mul_one] using lipschitzOnWith_univ.mp h
  refine ⟨reciprocal, constant, hreciprocal, ?_, ?_⟩
  · intro point
    change |(coefficient (projection point))⁻¹| ≤ ellipticity⁻¹
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hellipticity (hpositive _ (hprojection point))))]
    exact inv_anti₀ hellipticity (hpositive _ (hprojection point))
  · intro point hpoint
    filter_upwards [upperHalfBallProjection_eventually_eq_id normal base radius hradius hpoint]
      with other hother
    change (coefficient (projection other))⁻¹ = (coefficient other)⁻¹
    rw [show projection other = other from hother]

theorem exists_hasWeakDerivOn_of_mul_upperHalfBall
    (normal direction : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (coefficient : CoordinateSpace dimension → ℝ)
    (ellipticity derivativeBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficient : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ coefficient point)
    (hderivativeBound : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal direction coefficient point| ≤ derivativeBound)
    {unknown weighted weightedDerivative : L2D (openUpperHalfBall normal base radius)}
    (hweighted : weighted =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      fun point => coefficient point * unknown point)
    (hweak : HasWeakDerivOn (openUpperHalfBall normal base radius) direction weighted weightedDerivative) :
    ∃ recovered : L2D (openUpperHalfBall normal base radius),
      HasWeakDerivOn (openUpperHalfBall normal base radius) direction unknown recovered ∧
      recovered =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] (fun point =>
        (weightedDerivative point - partialD direction coefficient point * unknown point) /
          coefficient point) ∧
      ‖recovered‖ ≤ ellipticity⁻¹ * ‖weightedDerivative‖ +
        derivativeBound / ellipticity * ‖unknown‖ := by
  let region := Metric.closedBall base radius ∩ closedUpperHalfSpace normal
  let domain := openUpperHalfBall normal base radius
  let projection := upperHalfBallProjection normal base radius hradius
  have hdomainRegion (point : CoordinateSpace dimension) (hpoint : point ∈ domain) : point ∈ region := by
    refine ⟨Metric.ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hprojection (point : CoordinateSpace dimension) : projection point ∈ region :=
    upperHalfBallProjection_mem normal base hbase radius hradius point
  have hnonzero (point : CoordinateSpace dimension) (hpoint : point ∈ region) : coefficient point ≠ 0 :=
    (lt_of_lt_of_le hellipticity (hpositive point hpoint)).ne'
  obtain ⟨reciprocal, constant, hlipschitz, hbound, hreciprocal⟩ :=
    exists_lipschitz_positive_reciprocal_extension normal base hbase radius hradius
      coefficient ellipticity hellipticity hcoefficient hpositive
  have hpair := BoundaryH3.weakBddPair_of_lipschitz direction hlipschitz
    ⟨ellipticity⁻¹, Eventually.of_forall hbound⟩
  have hpartialContinuous : ContinuousOn (withinPartial normal direction coefficient) region := by
    intro point hpoint
    exact (((hcoefficient point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hpoint.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hcoefficientContinuous : ContinuousOn coefficient region :=
    fun point hpoint => ((hcoefficient point hpoint).continuousWithinAt).mono inter_subset_right
  let ratio := (fun point => -(withinPartial normal direction coefficient point / coefficient point)) ∘ projection
  have hratioContinuous : Continuous ratio :=
    ((hpartialContinuous.div hcoefficientContinuous hnonzero).neg).comp_continuous
      (upperHalfBallProjection_lipschitzWith normal base radius hradius).continuous hprojection
  have hratioBound : ∀ point, |ratio point| ≤ derivativeBound / ellipticity := by
    intro point
    change |-(withinPartial normal direction coefficient (projection point) /
      coefficient (projection point))| ≤ derivativeBound / ellipticity
    rw [abs_neg, abs_div,
      abs_of_pos (lt_of_lt_of_le hellipticity (hpositive _ (hprojection point))),
      div_eq_mul_inv, div_eq_mul_inv]
    have hbound := hderivativeBound _ (hprojection point)
    exact mul_le_mul hbound (inv_anti₀ hellipticity (hpositive _ (hprojection point)))
      (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le hellipticity (hpositive _ (hprojection point)))))
      ((abs_nonneg _).trans hbound)
  have hpartialReciprocal (point : CoordinateSpace dimension) (hpoint : point ∈ domain) :
      partialD direction reciprocal point =
        -(coefficient point ^ 2)⁻¹ * partialD direction coefficient point := by
    have hregion : point ∈ region := hdomainRegion point hpoint
    have hdifferentiable : DifferentiableAt ℝ coefficient point :=
      ((hcoefficient point hregion).differentiableWithinAt one_ne_zero).differentiableAt
        (closedUpperHalfSpace_mem_nhds normal hpoint.2)
    have hderivative : HasFDerivAt (fun other => (coefficient other)⁻¹)
        (-(coefficient point ^ 2)⁻¹ • fderiv ℝ coefficient point) point := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv (hnonzero point hregion)).comp_hasFDerivAt point hdifferentiable.hasFDerivAt
    change fderiv ℝ reciprocal point (EuclideanSpace.single direction 1) = _
    rw [(hreciprocal point hpoint).fderiv_eq, hderivative.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, partialD]
  have hratio (point : CoordinateSpace dimension) (hpoint : point ∈ domain) :
      ratio point = -(partialD direction coefficient point / coefficient point) := by
    change -(withinPartial normal direction coefficient (projection point) /
      coefficient (projection point)) = _
    rw [show projection point = point from
      upperHalfBallProjection_eq_self normal base radius hradius
        (hdomainRegion point hpoint),
      withinPartial_eq_partialDerivative normal direction coefficient hpoint.2]
    rfl
  have hreciprocalBound : ∀ᵐ point ∂(volume.restrict domain), |reciprocal point| ≤ ellipticity⁻¹ :=
    Eventually.of_forall hbound
  have hratioBoundAE : ∀ᵐ point ∂(volume.restrict domain), |ratio point| ≤ derivativeBound / ellipticity :=
    Eventually.of_forall hratioBound
  let recovered : L2D domain :=
    mulCoeffL hlipschitz.continuous.measurable hreciprocalBound weightedDerivative +
      mulCoeffL hratioContinuous.measurable hratioBoundAE unknown
  have hrepresentation : recovered =ᵐ[volume.restrict domain] (fun point =>
      (weightedDerivative point - partialD direction coefficient point * unknown point) /
        coefficient point) := by
    filter_upwards [Lp.coeFn_add
      (mulCoeffL hlipschitz.continuous.measurable hreciprocalBound weightedDerivative)
      (mulCoeffL hratioContinuous.measurable hratioBoundAE unknown),
      mulCoeffL_coeFn hlipschitz.continuous.measurable hreciprocalBound weightedDerivative,
      mulCoeffL_coeFn hratioContinuous.measurable hratioBoundAE unknown,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet] with point hadd hfirst hsecond hpoint
    change recovered point = _
    dsimp only [recovered]
    rw [hadd, Pi.add_apply, hfirst, hsecond,
      (hreciprocal point hpoint).eq_of_nhds, hratio point hpoint]
    ring
  have hunknown : unknown =ᵐ[volume.restrict domain] fun point => reciprocal point * weighted point := by
    filter_upwards [hweighted,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet] with point hweighted hpoint
    rw [hweighted, (hreciprocal point hpoint).eq_of_nhds, ← mul_assoc,
      inv_mul_cancel₀ (hnonzero point (hdomainRegion point hpoint)), one_mul]
  have hrecovered : recovered =ᵐ[volume.restrict domain] fun point =>
      partialD direction reciprocal point * weighted point + reciprocal point * weightedDerivative point := by
    filter_upwards [hrepresentation, hweighted,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet] with point hrep hweighted hpoint
    rw [hrep, hweighted, hpartialReciprocal point hpoint, (hreciprocal point hpoint).eq_of_nhds]
    field_simp [hnonzero point (hdomainRegion point hpoint)]
    ring
  obtain ⟨reciprocalDerivativeBound, hreciprocalDerivativeBound⟩ := hpair.bdd_deriv
  have hweakRecovered : HasWeakDerivOn domain direction unknown recovered :=
    HasWeakDerivOn.mul_isWkInfty_left direction hweak hpair.measurable hpair.measurable_deriv
      hpair.hasWeakPartial (Eventually.of_forall hbound) hreciprocalDerivativeBound
      unknown hunknown recovered hrecovered
  refine ⟨recovered, hweakRecovered, hrepresentation, ?_⟩
  exact (norm_add_le _ _).trans (add_le_add
    (norm_mulCoeffL_le hlipschitz.continuous.measurable hreciprocalBound weightedDerivative)
    (norm_mulCoeffL_le hratioContinuous.measurable hratioBoundAE unknown))

end JSPPenrose.NeumannReflection
