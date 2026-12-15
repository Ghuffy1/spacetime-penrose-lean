module

public import JSPPenrose.ScalarHalfBallH4C2
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
Three genuine upper-half-ball weak derivatives in dimension three give
a C1 representative up to the flat boundary. Continuous representatives
of the scalar and its first derivatives come from the existing half-ball
H2 theorem. The weak derivative identity identifies the derivative in the
interior, and its continuous limit supplies the boundary derivative.

The closure argument follows the one-sided H4-to-C2 construction in
`ScalarHalfBallH4C2`. The initial scalar need only be an L2 representative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection

namespace HalfBallWeakH3C1

private theorem closure_subset
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ) :
    closure (openUpperHalfBall normal base radius) ⊆
      closedBall base radius ∩ closedUpperHalfSpace normal := by
  apply closure_minimal
  · intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  · exact isClosed_closedBall.inter
      (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)

private theorem closed_subset_closure
    (normal : SpatialIndex) (base : SpatialPoint) {radius larger : ℝ} (hradii : radius < larger) :
    closedBall base radius ∩ closedUpperHalfSpace normal ⊆
      closure (openUpperHalfBall normal base larger) := by
  intro point hpoint
  have hclosed : point ∈ closure (upperHalfSpace normal) := by
    simpa only [upperHalfSpace, closure_open_halfSpace, closedUpperHalfSpace, mem_setOf_eq] using hpoint.2
  have hball := closedBall_subset_ball hradii hpoint.1
  have hclosure := isOpen_ball.closure_inter ⟨hclosed, hball⟩
  simpa only [openUpperHalfBall, inter_comm] using hclosure

private theorem uniqueDiffOn_closed_halfBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius : ℝ} (hradius : 0 < radius) :
    UniqueDiffOn ℝ (closedBall base radius ∩ closedUpperHalfSpace normal) := by
  have hconvex : Convex ℝ (closedBall base radius ∩ closedUpperHalfSpace normal) :=
    (convex_closedBall base radius).inter
      ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  apply uniqueDiffOn_convex hconvex
  let point := base + (radius / 2) • EuclideanSpace.single normal (1 : ℝ)
  have hpointBall : point ∈ ball base radius := by
    rw [mem_ball, dist_eq_norm]
    simp only [point, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hradius)]
    exact half_lt_self hradius
  have hpointNormal : 0 < point normal := by
    simp only [point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ite_eq_left True.intro, mul_one, hbase, zero_add]
    exact half_pos hradius
  refine ⟨point, ?_⟩
  rw [interior_inter]
  exact ⟨mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (isOpen_ball.mem_nhds hpointBall) ball_subset_closedBall),
      mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpointNormal)
        (fun _ h => h.le))⟩

private theorem boundary_derivative
    (normal : SpatialIndex) (base : SpatialPoint)
    {radius middleRadius outerRadius : ℝ}
    (hradiusMiddle : radius < middleRadius) (hmiddleOuter : middleRadius < outerRadius)
    (function : SpatialPoint → ℝ) (derivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hfunction : ContinuousOn function (ball base outerRadius))
    (hderivative : ContinuousOn derivative (ball base outerRadius))
    (hinterior : ∀ point ∈ openUpperHalfBall normal base outerRadius,
      HasFDerivAt function (derivative point) point)
    {point : SpatialPoint} (hpoint : point ∈ closedBall base radius ∩ closedUpperHalfSpace normal) :
    HasFDerivWithinAt function (derivative point)
      (closedBall base radius ∩ closedUpperHalfSpace normal) point := by
  let upper := openUpperHalfBall normal base middleRadius
  have hupperSubset : upper ⊆ ball base outerRadius := fun _ h =>
    ball_subset_ball hmiddleOuter.le h.1
  have hclosureSubset : closure upper ⊆ ball base outerRadius :=
    fun _ h => closedBall_subset_ball hmiddleOuter ((closure_subset normal base middleRadius h).1)
  have hdiff : DifferentiableOn ℝ function upper := by
    intro other hother
    exact (hinterior other ⟨hupperSubset hother, hother.2⟩).differentiableAt.differentiableWithinAt
  have hcontinuous : ∀ other ∈ closure upper, ContinuousWithinAt function upper other :=
    fun other hother => (hfunction other (hclosureSubset hother)).mono hupperSubset
  have htendsto : Tendsto (fun other => fderiv ℝ function other) (𝓝[upper] point)
      (𝓝 (derivative point)) := by
    apply ((hderivative point (closedBall_subset_ball (hradiusMiddle.trans hmiddleOuter) hpoint.1)).mono
      hupperSubset).congr'
    filter_upwards [self_mem_nhdsWithin] with other hother
    exact (hinterior other ⟨hupperSubset hother, hother.2⟩).fderiv.symm
  have hconvex : Convex ℝ upper := (convex_ball base middleRadius).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  exact (hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hconvex
    (isOpen_openUpperHalfBall normal base middleRadius) hcontinuous htendsto).mono
    (closed_subset_closure normal base hradiusMiddle)

end HalfBallWeakH3C1

theorem exists_C1_representative_of_halfBall_weakH3
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hweak : HasWeakGradOn (openUpperHalfBall normal base outerRadius) function first)
    (hfirstWeak : ∀ i, HasWeakGradOn (openUpperHalfBall normal base outerRadius) (first i) (second i))
    (hsecondWeak : ∀ i j, HasWeakGradOn (openUpperHalfBall normal base outerRadius) (second i j) (third i j))
    (hfunction : MemLp function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hfirst : ∀ i, MemLp (first i) 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hsecond : ∀ i j, MemLp (second i j) 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hthird : ∀ i j k, MemLp (third i j k) 2 (volume.restrict (openUpperHalfBall normal base outerRadius))) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (closedBall base radius ∩ closedUpperHalfSpace normal) ∧
      representative =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] function ∧
      (∀ i, withinPartial normal i representative
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] first i) ∧
      ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal,
        ContDiffWithinAt ℝ 1 representative (closedUpperHalfSpace normal) point := by
  classical
  let representativeRadius := (radius + outerRadius) / 2
  let middleRadius := (radius + representativeRadius) / 2
  let region := openUpperHalfBall normal base representativeRadius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  have hrepresentativePositive : 0 < representativeRadius := by dsimp only [representativeRadius]; linarith
  have hradiusRepresentative : radius < representativeRadius := by dsimp only [representativeRadius]; linarith
  have hrepresentativeOuter : representativeRadius < outerRadius := by dsimp only [representativeRadius]; linarith
  have hradiusMiddle : radius < middleRadius := by dsimp only [middleRadius]; linarith
  have hmiddleRepresentative : middleRadius < representativeRadius := by dsimp only [middleRadius, representativeRadius]; linarith
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base representativeRadius
  have hregionSubset : region ⊆ openUpperHalfBall normal base outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball hrepresentativeOuter.le)
  have hsmallSubset : openUpperHalfBall normal base radius ⊆ region :=
    inter_subset_inter_left _ (ball_subset_ball hradiusRepresentative.le)
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (inter_subset_left.trans ball_subset_closedBall :
      region ⊆ closedBall base representativeRadius)).trans_lt
        (isCompact_closedBall base representativeRadius).measure_lt_top⟩
  obtain ⟨representative, hrepresentativeEq, hrepresentativeContinuous⟩ :=
    exists_continuous_representative_of_halfBall_weakH2 normal base hbase
      hrepresentativePositive hrepresentativeOuter function first second hweak hfirstWeak hfunction hfirst hsecond
  have hfirstRepresentative (index : SpatialIndex) : ∃ value : SpatialPoint → ℝ,
      value =ᵐ[volume.restrict region] first index ∧
      ContinuousOn value (ball base representativeRadius) :=
    exists_continuous_representative_of_halfBall_weakH2 normal base hbase
      hrepresentativePositive hrepresentativeOuter (first index) (second index) (third index)
      (hfirstWeak index) (hsecondWeak index) (hfirst index) (hsecond index) (hthird index)
  choose firstRepresentative hfirstEq hfirstContinuous using hfirstRepresentative
  have hrepresentativeWeak : HasWeakGradOn region representative firstRepresentative :=
    (hweak.mono hregionSubset).congr_ae hrepresentativeEq.symm (fun i => (hfirstEq i).symm)
  have hvalueIntegrable : IntegrableOn representative region volume :=
    ((hfunction.mono_measure (Measure.restrict_mono hregionSubset le_rfl)).integrable (by norm_num)).congr
      hrepresentativeEq.symm
  have hfirstIntegrable (index : SpatialIndex) : IntegrableOn (firstRepresentative index) region volume :=
    (((hfirst index).mono_measure (Measure.restrict_mono hregionSubset le_rfl)).integrable (by norm_num)).congr
      (hfirstEq index).symm
  have hinterior (point : SpatialPoint) (hp : point ∈ region) :
      HasFDerivAt representative (gradCLM firstRepresentative point) point :=
    hasFDerivAt_of_continuous_weak_gradient hopen representative firstRepresentative hvalueIntegrable
      hfirstIntegrable (hrepresentativeContinuous.mono inter_subset_left)
      (fun i => (hfirstContinuous i).mono inter_subset_left) hrepresentativeWeak hp
  have hcompactBall : compact ⊆ ball base representativeRadius :=
    fun _ hp => closedBall_subset_ball hradiusRepresentative hp.1
  have hclosed (point : SpatialPoint) (hp : point ∈ compact) :
      HasFDerivWithinAt representative (gradCLM firstRepresentative point) compact point :=
    HalfBallWeakH3C1.boundary_derivative normal base hradiusMiddle hmiddleRepresentative
      representative (gradCLM firstRepresentative) hrepresentativeContinuous
      (continuousOn_gradCLM hfirstContinuous) hinterior hp
  have hC1 : ContDiffOn ℝ 1 representative compact := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (HalfBallWeakH3C1.uniqueDiffOn_closed_halfBall normal base hbase hradius)]
    exact ⟨by simp, gradCLM firstRepresentative,
      contDiffOn_zero.mpr ((continuousOn_gradCLM hfirstContinuous).mono hcompactBall), hclosed⟩
  refine ⟨representative, hC1,
    ae_restrict_of_ae_restrict_of_subset hsmallSubset hrepresentativeEq, ?_, ?_⟩
  · intro index
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmallSubset (hfirstEq index),
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet] with point heq hp
    rw [withinPartial_eq_partialDerivative normal index representative
      (show 0 < point normal from hp.2)]
    change fderiv ℝ representative point (EuclideanSpace.single index 1) = first index point
    rw [(hinterior point (hsmallSubset hp)).fderiv]
    simpa only [gradCLM_apply_single] using heq
  · intro point hp
    have hsmooth := hC1 point ⟨ball_subset_closedBall hp.1, hp.2⟩
    exact hsmooth.mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem
        (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hp.1)) self_mem_nhdsWithin)
        (fun _ hother => ⟨ball_subset_closedBall hother.1, hother.2⟩))

end JSPPenrose
