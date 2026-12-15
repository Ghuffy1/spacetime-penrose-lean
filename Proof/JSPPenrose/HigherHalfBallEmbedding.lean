module

public import JSPPenrose.ScalarHalfBallH4C2

/-!
Arbitrary finite-order Sobolev embedding on the three-dimensional half-ball.
The H2-to-continuous representative argument is reused for each weak
partial. The derivatives then extend to the flat face by their continuous
limits, and induction supplies the C^k conclusion from H^(k+2).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HalfBallHigherEmbedding

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators NNReal ENNReal Topology ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

private theorem convex_openUpperHalfBall (normal : SpatialIndex) (base : SpatialPoint)
    (radius : ℝ) : Convex ℝ (openUpperHalfBall normal base radius) :=
  (convex_ball base radius).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) normal).toLinearMap)

private theorem closed_halfBall_subset_closure_open_larger
    (normal : SpatialIndex) (base : SpatialPoint) {radius larger : ℝ} (hradii : radius < larger) :
    closedBall base radius ∩ closedUpperHalfSpace normal ⊆
      closure (openUpperHalfBall normal base larger) := by
  intro point hpoint
  have hclosedUpper : point ∈ closure (upperHalfSpace normal) := by
    simp only [upperHalfSpace, closure_open_halfSpace]
    change 0 ≤ point normal
    exact hpoint.2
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
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)

private theorem uniqueDiffOn_closed_halfBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius : ℝ} (hradius : 0 < radius) :
    UniqueDiffOn ℝ (closedBall base radius ∩ closedUpperHalfSpace normal) := by
  have hconvex : Convex ℝ (closedBall base radius ∩ closedUpperHalfSpace normal) :=
    (convex_closedBall base radius).inter
      ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) normal).toLinearMap)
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
  have hopen : IsOpen {other : SpatialPoint | 0 < other normal} :=
    isOpen_lt (f := fun _ : SpatialPoint => (0 : ℝ))
      (g := fun other : SpatialPoint => other normal) continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous
  exact ⟨mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (isOpen_ball.mem_nhds hpointBall) ball_subset_closedBall),
      mem_interior_iff_mem_nhds.mpr (mem_of_superset
        (hopen.mem_nhds hpointNormal) (fun other hother => by
          change 0 ≤ other normal
          exact hother.le))⟩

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


theorem contDiffOn_of_halfBall_weak_derivatives
    (order : ℕ) (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ indices, indices.length < order + 2 →
      HasWeakGradOn (openUpperHalfBall normal base outerRadius)
        (family indices) (fun i => family (i :: indices)))
    (hmem : ∀ indices, indices.length ≤ order + 2 → MemLp (family indices) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (function : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn function
      (closedBall base outerRadius ∩ closedUpperHalfSpace normal))
    (hequal : family [] =ᵐ[volume.restrict (openUpperHalfBall normal base outerRadius)] function) :
    ContDiffOn ℝ order function (closedBall base radius ∩ closedUpperHalfSpace normal) := by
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
  have hrepresentative (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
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
    fun indices => if hindices : indices.length ≤ order then representatives indices hindices else fun _ => 0
  have hfamilyEqual (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      continuousFamily indices =ᵐ[volume.restrict openRegion] family indices := by
    simpa only [continuousFamily, dite_eq_left hindices] using hae indices hindices
  have hfamilyContinuous (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      ContinuousOn (continuousFamily indices) (ball base representativeRadius) := by
    simpa only [continuousFamily, dite_eq_left hindices] using hrepresentatives indices hindices
  let : IsFiniteMeasure (volume.restrict openRegion) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono
      (show openRegion ⊆ ball base representativeRadius from inter_subset_left)).trans_lt
      measure_ball_lt_top⟩
  have hfamilyIntegrable (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      IntegrableOn (continuousFamily indices) openRegion volume := by
    have hclass := ((hmem indices (by omega)).mono_measure
      (Measure.restrict_mono hopenSubset le_rfl)).integrable (by norm_num)
    exact hclass.congr (hfamilyEqual indices hindices).symm
  have hfamilyWeak (indices : List SpatialIndex) (hindices : indices.length < order) :
      HasWeakGradOn openRegion (continuousFamily indices)
        (fun i => continuousFamily (i :: indices)) :=
    ((hweak indices (by omega)).mono hopenSubset).congr_ae
      (hfamilyEqual indices (by omega)).symm
      (fun i => (hfamilyEqual (i :: indices) (by simp; omega)).symm)
  have hinteriorDerivative (indices : List SpatialIndex) (hindices : indices.length < order)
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
  have hclosedDerivative (indices : List SpatialIndex) (hindices : indices.length < order)
      (point : SpatialPoint) (hpoint : point ∈ compact) :
      HasFDerivWithinAt (continuousFamily indices)
        (gradCLM (fun i => continuousFamily (i :: indices)) point) compact point :=
    hasFDerivWithinAt_halfBall_of_interior_derivatives normal base
      hradiusMiddle hmiddleRepresentative (continuousFamily indices)
      (gradCLM (fun i => continuousFamily (i :: indices)))
      (hfamilyContinuous indices (by omega))
      (continuousOn_gradCLM (fun i => hfamilyContinuous (i :: indices) (by simp; omega)))
      (hinteriorDerivative indices hindices) hpoint
  have hfamilyOrder (derivativeOrder : ℕ) :
      ∀ indices : List SpatialIndex, indices.length + derivativeOrder ≤ order →
        ContDiffOn ℝ derivativeOrder (continuousFamily indices) compact := by
    induction derivativeOrder with
    | zero =>
      intro indices hindices
      apply contDiffOn_zero.mpr
      exact (hfamilyContinuous indices (by omega)).mono hcompactBall
    | succ derivativeOrder ih =>
      intro indices hindices
      rw [show (↑(derivativeOrder + 1) : ℕ∞ω) = (derivativeOrder : ℕ∞ω) + 1 by simp,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
      refine ⟨by simp, gradCLM (fun i => continuousFamily (i :: indices)), ?_, ?_⟩
      · apply contDiffOn_gradCLM
        intro index
        exact ih (index :: indices) (by simp only [List.length_cons]; omega)
      · exact hclosedDerivative indices (by omega)
  have hrootOrder : ContDiffOn ℝ order (continuousFamily []) compact :=
    hfamilyOrder order [] (by simp)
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
  exact hrootOrder.congr hrootOnCompact.symm

theorem contDiffWithinAt_of_halfBall_weak_derivatives
    (order : ℕ) (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (family : List SpatialIndex → SpatialPoint → ℝ)
    (hweak : ∀ indices, indices.length < order + 2 →
      HasWeakGradOn (openUpperHalfBall normal base outerRadius)
        (family indices) (fun i => family (i :: indices)))
    (hmem : ∀ indices, indices.length ≤ order + 2 → MemLp (family indices) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (function : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn function
      (closedBall base outerRadius ∩ closedUpperHalfSpace normal))
    (hequal : family [] =ᵐ[volume.restrict (openUpperHalfBall normal base outerRadius)] function)
    {point : SpatialPoint} (hpoint : point ∈ ball base radius ∩ closedUpperHalfSpace normal) :
    ContDiffWithinAt ℝ order function (closedUpperHalfSpace normal) point := by
  have hregular := contDiffOn_of_halfBall_weak_derivatives order normal base hbase
    hradius hradii family hweak hmem function hcontinuous hequal point
    ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
  exact hregular.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hpoint.1)) self_mem_nhdsWithin)
      (fun _ hother => ⟨ball_subset_closedBall hother.1, hother.2⟩))

theorem contDiffWithinAt_of_halfBall_hasIteratedWeakDerivOn
    (order : ℕ) (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    {region : Set SpatialPoint} (classFunction : L2D region)
    (derivatives : HasIteratedWeakDerivOn region (order + 2) classFunction)
    (hupper : openUpperHalfBall normal base outerRadius ⊆ region)
    (function : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn function
      (closedBall base outerRadius ∩ closedUpperHalfSpace normal))
    (hequal : (classFunction : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base outerRadius)] function)
    {point : SpatialPoint} (hpoint : point ∈ ball base radius ∩ closedUpperHalfSpace normal) :
    ContDiffWithinAt ℝ order function (closedUpperHalfSpace normal) point := by
  let family : List SpatialIndex → SpatialPoint → ℝ := fun indices => derivatives.D indices
  have hfamilyWeak (indices : List SpatialIndex) (hindices : indices.length < order + 2) :
      HasWeakGradOn (openUpperHalfBall normal base outerRadius)
        (family indices) (fun i => family (i :: indices)) := by
    have hweakRegion : HasWeakGradOn region (family indices) (fun i => family (i :: indices)) := by
      intro test htest hsupport hsubset direction
      exact derivatives.D_step direction indices hindices test htest hsupport hsubset
    exact hweakRegion.mono hupper
  have hfamilyMem (indices : List SpatialIndex) (_hindices : indices.length ≤ order + 2) :
      MemLp (family indices) 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) :=
    (Lp.memLp (derivatives.D indices)).mono_measure (Measure.restrict_mono hupper le_rfl)
  apply contDiffWithinAt_of_halfBall_weak_derivatives order normal base hbase hradius hradii
    family hfamilyWeak hfamilyMem function hcontinuous
  · simpa only [family, derivatives.D_nil] using hequal
  · exact hpoint

/-- Arbitrary-order local weak derivatives give smoothness at the flat face.
The neighborhood and L2 representative may depend on the derivative order. -/
theorem contDiffWithinAt_infty_of_local_iteratedWeakDerivatives
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (function : SpatialPoint → ℝ)
    (horders : ∀ order : ℕ, ∃ radius : ℝ, 0 < radius ∧
      ∃ functionClass : L2D (openUpperHalfBall normal base radius),
        Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
          (order + 2) functionClass) ∧
        ContinuousOn function (closedBall base radius ∩ closedUpperHalfSpace normal) ∧
        (functionClass : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] function) :
    ContDiffWithinAt ℝ ∞ function (closedUpperHalfSpace normal) base := by
  apply contDiffWithinAt_infty.mpr
  intro order
  obtain ⟨radius, hradius, functionClass, ⟨derivatives⟩, hcontinuous, hequal⟩ := horders order
  apply contDiffWithinAt_of_halfBall_hasIteratedWeakDerivOn order normal base hbase
    (half_pos hradius) (half_lt_self hradius) functionClass derivatives
    (Subset.rfl) function hcontinuous hequal
  refine ⟨mem_ball_self (half_pos hradius), ?_⟩
  change 0 ≤ base normal
  exact hbase.ge

end

end JSPPenrose.HalfBallHigherEmbedding
