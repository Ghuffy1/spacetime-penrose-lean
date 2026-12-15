module

public import JSPPenrose.ScalarH4C2
public import JSPPenrose.ScalarHalfBallFirstJetBound
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
Four genuine L2 weak derivatives on an open upper half-ball give C2
regularity up to its flat boundary on smaller closed half-balls.

Each scalar derivative field is extended only for the H1-to-L6 and Morrey
steps. The resulting continuous representatives are differentiated on the
open upper half-ball and extended to the boundary using the limiting
Fréchet derivative theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators NNReal ENNReal Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

theorem exists_continuous_representative_of_halfBall_weakH2
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hweak : HasWeakGradOn (openUpperHalfBall normal base outerRadius) function first)
    (hweakFirst : ∀ i, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (first i) (second i))
    (hfunction : MemLp function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hfirst : ∀ i, MemLp (first i) 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hsecond : ∀ i j, MemLp (second i j) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius))) :
    ∃ representative : SpatialPoint → ℝ,
      representative =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] function ∧
      ContinuousOn representative (ball base radius) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : 0 < middle := by dsimp only [middle]; linarith
  have hradiusMiddle : radius < middle := by dsimp only [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
  have hsubsetMiddle : openUpperHalfBall normal base middle ⊆
      openUpperHalfBall normal base outerRadius := by
    intro point hpoint
    exact ⟨ball_subset_ball hmiddleOuter.le hpoint.1, hpoint.2⟩
  have hsubset : openUpperHalfBall normal base radius ⊆
      openUpperHalfBall normal base outerRadius := by
    intro point hpoint
    exact ⟨ball_subset_ball hradii.le hpoint.1, hpoint.2⟩
  have hextension (value : SpatialPoint → ℝ)
      (hvalue : MemLp value 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
      (sign : ℝ) (hsign : |sign| = 1) :
      MemLp (signedExtension normal sign value) 2 (volume.restrict (ball base middle)) :=
    (memLp_signedExtension_eLpNorm_le_on_ball normal sign middle hsign base hbase 2
      (by norm_num) (hvalue.mono_measure (Measure.restrict_mono hsubsetMiddle le_rfl))).1
  obtain ⟨_sobolevConstant, hsobolev⟩ := exists_eLpNorm_six_le base hradius hradiusMiddle
  have hfirstSix (i : SpatialIndex) :
      MemLp (first i) 6 (volume.restrict (openUpperHalfBall normal base radius)) := by
    have hweakExtended := hasWeakGradOn_evenExtension_on_innerBall normal base hbase
      outerRadius middle hmiddle hmiddleOuter (hfirst i) (hsecond i) (hweakFirst i)
    have hfirstExtended := hextension (first i) (hfirst i) 1 (by norm_num)
    have hsecondExtended (j : SpatialIndex) := hextension (second i j) (hsecond i j)
      (reflectionSign normal j) (abs_reflectionSign normal j)
    have hfullSix := (hsobolev (evenExtension normal (first i))
      (gradientExtension normal (second i)) hfirstExtended hsecondExtended hweakExtended).1
    have hrestrict := hfullSix.mono_measure (Measure.restrict_mono
      (show openUpperHalfBall normal base radius ⊆ ball base radius from inter_subset_left) le_rfl)
    apply hrestrict.ae_eq
    filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hpoint
    exact signedExtension_of_nonneg normal 1 (first i)
      (show 0 < point normal from hpoint.2).le
  have hgradientSix (i : SpatialIndex) :
      MemLp (gradientExtension normal first i) 6 (volume.restrict (ball base radius)) :=
    (memLp_signedExtension_eLpNorm_le_on_ball normal (reflectionSign normal i) radius
      (abs_reflectionSign normal i) base hbase 6 (by norm_num) (hfirstSix i)).1
  have hevenL2 : MemLp (evenExtension normal function) 2 (volume.restrict (ball base radius)) :=
    (memLp_signedExtension_eLpNorm_le_on_ball normal 1 radius (by norm_num) base hbase 2
      (by norm_num) (hfunction.mono_measure (Measure.restrict_mono hsubset le_rfl))).1
  obtain ⟨_morreyConstant, hmorrey⟩ := morrey_ball (d := 3) (p := 6) (by norm_num)
    (by norm_num) base hradius
  obtain ⟨representative, hae, hholder⟩ := hmorrey (evenExtension normal function)
    (gradientExtension normal first) (hevenL2.integrable (by norm_num))
    (fun i => by simpa using hgradientSix i)
    (hasWeakGradOn_evenExtension_on_innerBall normal base hbase outerRadius radius
      hradius hradii hfunction hfirst hweak)
  have hexponent : morreyExponent 3 6 = (1 / 2 : ℝ≥0) := by
    convert morreyExponent_two_mul (d := 3) (by norm_num) using 1; norm_num
  rw [hexponent] at hholder
  refine ⟨representative, ?_, hholder.continuousOn (by norm_num)⟩
  have haeUpper := hae.filter_mono (ae_mono (Measure.restrict_mono
    (show openUpperHalfBall normal base radius ⊆ ball base radius from inter_subset_left) le_rfl))
  filter_upwards [haeUpper,
    ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
    with point hpoint hupper
  exact hpoint.trans (signedExtension_of_nonneg normal 1 function
    (show 0 < point normal from hupper.2).le)

private theorem convex_openUpperHalfBall (normal : SpatialIndex) (base : SpatialPoint)
    (radius : ℝ) : Convex ℝ (openUpperHalfBall normal base radius) :=
  (convex_ball base radius).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)

private theorem closed_halfBall_subset_closure_open_larger
    (normal : SpatialIndex) (base : SpatialPoint) {radius larger : ℝ} (hradii : radius < larger) :
    closedBall base radius ∩ closedUpperHalfSpace normal ⊆
      closure (openUpperHalfBall normal base larger) := by
  intro point hpoint
  have hclosedUpper : point ∈ closure (upperHalfSpace normal) := by
    simpa only [upperHalfSpace, closure_open_halfSpace, closedUpperHalfSpace, mem_setOf_eq] using hpoint.2
  have hball := closedBall_subset_ball hradii hpoint.1
  have hclosure := isOpen_ball.closure_inter ⟨hclosedUpper, hball⟩
  simpa only [openUpperHalfBall, inter_comm] using hclosure

private theorem closure_open_halfBall_subset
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

private theorem hasFDerivWithinAt_halfBall_of_interior_derivatives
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
    fun _ h => closedBall_subset_ball hmiddleOuter
      ((closure_open_halfBall_subset normal base middleRadius h).1)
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
  exact (hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff
    (convex_openUpperHalfBall normal base middleRadius)
    (isOpen_openUpperHalfBall normal base middleRadius) hcontinuous htendsto).mono
    (closed_halfBall_subset_closure_open_larger normal base hradiusMiddle)

theorem contDiffOn_two_of_halfBall_four_weak_derivatives
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ indices, indices.length < 4 →
      HasWeakGradOn (openUpperHalfBall normal base outerRadius)
        (family indices) (fun i => family (i :: indices)))
    (hmem : ∀ indices, indices.length ≤ 4 → MemLp (family indices) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (function : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn function
      (closedBall base outerRadius ∩ closedUpperHalfSpace normal))
    (hequal : family [] =ᵐ[volume.restrict (openUpperHalfBall normal base outerRadius)] function) :
    ContDiffOn ℝ 2 function (closedBall base radius ∩ closedUpperHalfSpace normal) := by
  let representativeRadius := (radius + outerRadius) / 2
  let middleRadius := (radius + representativeRadius) / 2
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let openRegion := openUpperHalfBall normal base representativeRadius
  have hrepresentativeRadius : 0 < representativeRadius := by
    dsimp only [representativeRadius]
    linarith
  have hradiusRepresentative : radius < representativeRadius := by
    dsimp only [representativeRadius]
    linarith
  have hrepresentativeOuter : representativeRadius < outerRadius := by
    dsimp only [representativeRadius]
    linarith
  have hradiusMiddle : radius < middleRadius := by
    dsimp only [middleRadius]
    linarith
  have hmiddleRepresentative : middleRadius < representativeRadius := by
    dsimp only [middleRadius]
    linarith
  have hopenRegion : IsOpen openRegion :=
    isOpen_openUpperHalfBall normal base representativeRadius
  have hopenSubset : openRegion ⊆ openUpperHalfBall normal base outerRadius := by
    intro point hpoint
    exact ⟨ball_subset_ball hrepresentativeOuter.le hpoint.1, hpoint.2⟩
  have hcompactBall : compact ⊆ ball base representativeRadius :=
    fun _ hpoint => closedBall_subset_ball hradiusRepresentative hpoint.1
  have hcompactOuter : compact ⊆ closedBall base outerRadius ∩ closedUpperHalfSpace normal :=
    fun _ hpoint => ⟨closedBall_subset_closedBall hradii.le hpoint.1, hpoint.2⟩
  have hunique : UniqueDiffOn ℝ compact :=
    uniqueDiffOn_closed_halfBall normal base hbase hradius
  have hrepresentative (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      ∃ representative : SpatialPoint → ℝ,
        representative =ᵐ[volume.restrict openRegion] family indices ∧
        ContinuousOn representative (ball base representativeRadius) := by
    exact exists_continuous_representative_of_halfBall_weakH2 normal base hbase
      hrepresentativeRadius hrepresentativeOuter
      (family indices) (fun i => family (i :: indices)) (fun i j => family (j :: i :: indices))
      (hweak indices (by omega)) (fun i => hweak (i :: indices) (by simp; omega))
      (hmem indices (by omega)) (fun i => hmem (i :: indices) (by simp; omega))
      (fun i j => hmem (j :: i :: indices) (by simp; omega))
  choose representatives hae hrepresentatives using hrepresentative
  let continuousFamily : List SpatialIndex → SpatialPoint → ℝ :=
    fun indices => if hindices : indices.length ≤ 2 then representatives indices hindices else fun _ => 0
  have hfamilyEqual (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      continuousFamily indices =ᵐ[volume.restrict openRegion] family indices := by
    simpa only [continuousFamily, dite_eq_left hindices] using hae indices hindices
  have hfamilyContinuous (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      ContinuousOn (continuousFamily indices) (ball base representativeRadius) := by
    simpa only [continuousFamily, dite_eq_left hindices] using hrepresentatives indices hindices
  let : IsFiniteMeasure (volume.restrict openRegion) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono
      (show openRegion ⊆ ball base representativeRadius from inter_subset_left)).trans_lt
      measure_ball_lt_top⟩
  have hfamilyIntegrable (indices : List SpatialIndex) (hindices : indices.length ≤ 2) :
      IntegrableOn (continuousFamily indices) openRegion volume := by
    have hclass := ((hmem indices (by omega)).mono_measure
      (Measure.restrict_mono hopenSubset le_rfl)).integrable (by norm_num)
    exact hclass.congr (hfamilyEqual indices hindices).symm
  have hfamilyWeak (indices : List SpatialIndex) (hindices : indices.length < 2) :
      HasWeakGradOn openRegion (continuousFamily indices)
        (fun i => continuousFamily (i :: indices)) :=
    ((hweak indices (by omega)).mono hopenSubset).congr_ae
      (hfamilyEqual indices (by omega)).symm
      (fun i => (hfamilyEqual (i :: indices) (by simp; omega)).symm)
  have hinteriorDerivative (indices : List SpatialIndex) (hindices : indices.length < 2)
      (point : SpatialPoint) (hpoint : point ∈ openRegion) :
      HasFDerivAt (continuousFamily indices)
        (gradCLM (fun i => continuousFamily (i :: indices)) point) point :=
    hasFDerivAt_of_continuous_weak_gradient hopenRegion (continuousFamily indices)
      (fun i => continuousFamily (i :: indices))
      (hfamilyIntegrable indices (by omega))
      (fun i => hfamilyIntegrable (i :: indices) (by simp; omega))
      ((hfamilyContinuous indices (by omega)).mono inter_subset_left)
      (fun i => (hfamilyContinuous (i :: indices) (by simp; omega)).mono inter_subset_left)
      (hfamilyWeak indices hindices) hpoint
  have hclosedDerivative (indices : List SpatialIndex) (hindices : indices.length < 2)
      (point : SpatialPoint) (hpoint : point ∈ compact) :
      HasFDerivWithinAt (continuousFamily indices)
        (gradCLM (fun i => continuousFamily (i :: indices)) point) compact point :=
    hasFDerivWithinAt_halfBall_of_interior_derivatives normal base
      hradiusMiddle hmiddleRepresentative (continuousFamily indices)
      (gradCLM (fun i => continuousFamily (i :: indices)))
      (hfamilyContinuous indices (by omega))
      (continuousOn_gradCLM (fun i => hfamilyContinuous (i :: indices) (by simp; omega)))
      (hinteriorDerivative indices hindices) hpoint
  have hfamilyC1 (indices : List SpatialIndex) (hindices : indices.length ≤ 1) :
      ContDiffOn ℝ 1 (continuousFamily indices) compact := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
    refine ⟨by simp, gradCLM (fun i => continuousFamily (i :: indices)),
      contDiffOn_zero.mpr ?_, ?_⟩
    · exact (continuousOn_gradCLM
        (fun i => hfamilyContinuous (i :: indices) (by simp; omega))).mono hcompactBall
    · exact hclosedDerivative indices (by omega)
  have hrootC2 : ContDiffOn ℝ 2 (continuousFamily []) compact := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
    exact ⟨by simp, gradCLM (fun i => continuousFamily [i]),
      contDiffOn_gradCLM (fun i => hfamilyC1 [i] (by simp)), hclosedDerivative [] (by simp)⟩
  have hrootEqual : continuousFamily [] =ᵐ[volume.restrict openRegion] function :=
    (hfamilyEqual [] (by simp)).trans
      (hequal.filter_mono (ae_mono (Measure.restrict_mono hopenSubset le_rfl)))
  have hopenOuter : openRegion ⊆ closedBall base outerRadius ∩ closedUpperHalfSpace normal := by
    intro point hpoint
    exact ⟨ball_subset_closedBall (hopenSubset hpoint).1, by
      change 0 ≤ point normal
      exact (show 0 < point normal from hpoint.2).le⟩
  have hrootPointwise : EqOn (continuousFamily []) function openRegion :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hrootEqual hopenRegion
      ((hfamilyContinuous [] (by simp)).mono inter_subset_left)
      (hcontinuous.mono hopenOuter)
  have hclosureSubset : closure (openUpperHalfBall normal base middleRadius) ⊆
      closedBall base outerRadius ∩ closedUpperHalfSpace normal := by
    intro point hpoint
    have hclosed := closure_open_halfBall_subset normal base middleRadius hpoint
    exact ⟨closedBall_subset_closedBall (hmiddleRepresentative.trans hrepresentativeOuter).le
      hclosed.1, hclosed.2⟩
  have hclosureBall : closure (openUpperHalfBall normal base middleRadius) ⊆
      ball base representativeRadius := fun _ hpoint =>
    closedBall_subset_ball hmiddleRepresentative
      (closure_open_halfBall_subset normal base middleRadius hpoint).1
  have hmiddleOpenSubset : openUpperHalfBall normal base middleRadius ⊆ openRegion := by
    intro point hpoint
    exact ⟨ball_subset_ball hmiddleRepresentative.le hpoint.1, hpoint.2⟩
  have hrootClosure := (hrootPointwise.mono hmiddleOpenSubset).of_subset_closure
    ((hfamilyContinuous [] (by simp)).mono hclosureBall)
    (hcontinuous.mono hclosureSubset) subset_closure (subset_refl _)
  have hrootOnCompact : EqOn (continuousFamily []) function compact :=
    hrootClosure.mono (closed_halfBall_subset_closure_open_larger normal base hradiusMiddle)
  exact hrootC2.congr hrootOnCompact.symm

theorem contDiffOn_two_of_halfBall_hasIteratedWeakDerivOn_four
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    {region : Set SpatialPoint} (classFunction : L2D region)
    (derivatives : HasIteratedWeakDerivOn region 4 classFunction)
    (hupper : openUpperHalfBall normal base outerRadius ⊆ region)
    (function : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn function
      (closedBall base outerRadius ∩ closedUpperHalfSpace normal))
    (hequal : (classFunction : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base outerRadius)] function) :
    ContDiffOn ℝ 2 function (closedBall base radius ∩ closedUpperHalfSpace normal) := by
  let family : List SpatialIndex → SpatialPoint → ℝ := fun indices => derivatives.D indices
  have hfamilyWeak (indices : List SpatialIndex) (hindices : indices.length < 4) :
      HasWeakGradOn (openUpperHalfBall normal base outerRadius)
        (family indices) (fun i => family (i :: indices)) := by
    have hweakRegion : HasWeakGradOn region (family indices) (fun i => family (i :: indices)) := by
      intro test htest hsupport hsubset direction
      exact derivatives.D_step direction indices hindices test htest hsupport hsubset
    exact hweakRegion.mono hupper
  have hfamilyMem (indices : List SpatialIndex) (_hindices : indices.length ≤ 4) :
      MemLp (family indices) 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) :=
    (Lp.memLp (derivatives.D indices)).mono_measure (Measure.restrict_mono hupper le_rfl)
  apply contDiffOn_two_of_halfBall_four_weak_derivatives normal base hbase hradius hradii
    family hfamilyWeak hfamilyMem function hcontinuous
  simpa only [family, derivatives.D_nil] using hequal

theorem contDiffWithinAt_two_of_halfBall_four_weak_derivatives
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ indices, indices.length < 4 →
      HasWeakGradOn (openUpperHalfBall normal base outerRadius)
        (family indices) (fun i => family (i :: indices)))
    (hmem : ∀ indices, indices.length ≤ 4 → MemLp (family indices) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (function : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn function
      (closedBall base outerRadius ∩ closedUpperHalfSpace normal))
    (hequal : family [] =ᵐ[volume.restrict (openUpperHalfBall normal base outerRadius)] function)
    {point : SpatialPoint} (hpoint : point ∈ ball base radius ∩ closedUpperHalfSpace normal) :
    ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point := by
  have hsmooth := contDiffOn_two_of_halfBall_four_weak_derivatives normal base hbase
    hradius hradii family hweak hmem function hcontinuous hequal point
    ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
  exact hsmooth.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hpoint.1)) self_mem_nhdsWithin)
      (fun _ hother => ⟨ball_subset_closedBall hother.1, hother.2⟩))

theorem contDiffWithinAt_two_of_halfBall_hasIteratedWeakDerivOn_four
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    {region : Set SpatialPoint} (classFunction : L2D region)
    (derivatives : HasIteratedWeakDerivOn region 4 classFunction)
    (hupper : openUpperHalfBall normal base outerRadius ⊆ region)
    (function : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn function
      (closedBall base outerRadius ∩ closedUpperHalfSpace normal))
    (hequal : (classFunction : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base outerRadius)] function)
    {point : SpatialPoint} (hpoint : point ∈ ball base radius ∩ closedUpperHalfSpace normal) :
    ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point := by
  have hsmooth := contDiffOn_two_of_halfBall_hasIteratedWeakDerivOn_four normal base hbase
    hradius hradii classFunction derivatives hupper function hcontinuous hequal point
    ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
  exact hsmooth.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hpoint.1)) self_mem_nhdsWithin)
      (fun _ hother => ⟨ball_subset_closedBall hother.1, hother.2⟩))

end

end JSPPenrose
