module

public import JSPPenrose.SurfaceHigherEmbedding
public import JSPPenrose.WeakHopfC1
public import EllipticPdes.Regularity.CoeffBridge
public import Mathlib.Data.Set.Finite.List

/-!
Finite smoothness on a closed two-dimensional ball gives a genuine L2
family of weak derivatives on its open ball, with a finite common bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem memLp_on_ball_of_continuousOn_closedBall {F : Type*} [NormedAddCommGroup F]
    (base : SurfacePoint) (radius : ℝ) {function : SurfacePoint → F}
    (hfunction : ContinuousOn function (closedBall base radius)) (exponent : ℝ≥0∞) :
    MemLp function exponent (volume.restrict (ball base radius)) := by
  letI : IsFiniteMeasure (volume.restrict (ball base radius)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall base radius).measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := (isCompact_closedBall base radius).exists_bound_of_continuousOn hfunction
  exact MemLp.of_bound
    ((hfunction.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)
    bound ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hpoint =>
      hbound point (ball_subset_closedBall hpoint))

theorem classical_iterPartial_contDiffAt (indices : List (Fin 2)) (order : ℕ)
    (function : SurfacePoint → ℝ) {point : SurfacePoint}
    (hfunction : ContDiffAt ℝ (order + indices.length) function point) :
    ContDiffAt ℝ order (iterPartial function indices) point := by
  induction indices generalizing order with
  | nil => simpa only [iterPartial, List.length_nil, Nat.cast_zero, add_zero] using hfunction
  | cons direction rest ih =>
    have htail : ContDiffAt ℝ (order + 1) (iterPartial function rest) point := by
      apply ih (order + 1)
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_succ, Nat.cast_one,
        Nat.cast_zero, zero_add, add_zero, add_assoc, add_comm, add_left_comm] using hfunction
    exact (htail.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem hasWeakGradOn_of_surface_contDiffOn {region : Set SurfacePoint}
    (hregion : IsOpen region) {function : SurfacePoint → ℝ}
    (hfunction : ContDiffOn ℝ 1 function region) :
    HasWeakGradOn region function (fun index => partialD index function) := by
  have hweak := EllipticPdes.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨region, hregion⟩) hfunction
  intro test htest hcompact hsupport index
  have hidentity := (hweak (EuclideanSpace.single index (1 : ℝ))).integral_eq htest hcompact hsupport
  have hleft : (∫ point in region, function point * partialD index test point) =
      ∫ point, fderiv ℝ test point (EuclideanSpace.single index (1 : ℝ)) • function point := by
    calc
      _ = ∫ point, function point * partialD index test point :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun point hpoint => by
          have hzero : partialD index test point = 0 := image_eq_zero_of_notMem_tsupport
            (fun h => hpoint (hsupport (tsupport_partialD_subset index test h)))
          rw [hzero, mul_zero]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun point => by
          change function point * partialD index test point = partialD index test point * function point
          ring
  have hright : (∫ point in region, partialD index function point * test point) =
      ∫ point, test point • fderiv ℝ function point (EuclideanSpace.single index (1 : ℝ)) := by
    calc
      _ = ∫ point, partialD index function point * test point :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun point hpoint => by
          have hzero : test point = 0 := image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h))
          rw [hzero, mul_zero]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun point => by
          change partialD index function point * test point = test point * partialD index function point
          ring
  rw [hleft, hright]
  exact hidentity

theorem hasWeakDerivOn_surface_toLp {region : Set SurfacePoint}
    {function : SurfacePoint → ℝ} {derivatives : Fin 2 → SurfacePoint → ℝ}
    (hfunction : MemLp function 2 (volume.restrict region))
    (hderivatives : ∀ index, MemLp (derivatives index) 2 (volume.restrict region))
    (hweak : HasWeakGradOn region function derivatives) (index : Fin 2) :
    HasWeakDerivOn region index (hfunction.toLp function) ((hderivatives index).toLp (derivatives index)) := by
  intro test htest hcompact hsupport
  have hleft : (∫ point in region, hfunction.toLp function point * partialD index test point) =
      ∫ point in region, function point * partialD index test point := by
    apply integral_congr_ae
    filter_upwards [hfunction.coeFn_toLp] with point hpoint
    change hfunction.toLp function point * partialD index test point = _
    rw [hpoint]
  have hright : (∫ point in region, (hderivatives index).toLp (derivatives index) point * test point) =
      ∫ point in region, derivatives index point * test point := by
    apply integral_congr_ae
    filter_upwards [(hderivatives index).coeFn_toLp] with point hpoint
    change (hderivatives index).toLp (derivatives index) point * test point = _
    rw [hpoint]
  rw [hleft, hright]
  exact hweak test htest hcompact hsupport index

theorem exists_surface_smooth_source_jets (order : ℕ) (base : SurfacePoint)
    (radius : ℝ) (function : SurfacePoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base radius, ContDiffAt ℝ order function point) :
    ∃ hmem : MemLp function 2 (volume.restrict (ball base radius)),
      ∃ family : HasIteratedWeakDerivOn (ball base radius) order (hmem.toLp function),
        ∃ bound : ℝ, 0 ≤ bound ∧ IteratedL2Bound family bound := by
  classical
  let region := ball base radius
  have hjetContinuous (indices : List (Fin 2)) (hindices : indices.length ≤ order) :
      ContinuousOn (iterPartial function indices) (closedBall base radius) := by
    intro point hpoint
    have hregular : ContDiffAt ℝ (0 + indices.length) function point :=
      (hfunction point hpoint).of_le (by exact_mod_cast (show 0 + indices.length ≤ order by omega))
    exact (classical_iterPartial_contDiffAt indices 0 function hregular).continuousAt.continuousWithinAt
  have hjetMem (indices : List (Fin 2)) (hindices : indices.length ≤ order) :
      MemLp (iterPartial function indices) 2 (volume.restrict region) :=
    memLp_on_ball_of_continuousOn_closedBall base radius (hjetContinuous indices hindices) 2
  have hjetOn (indices : List (Fin 2)) (hindices : indices.length < order) :
      ContDiffOn ℝ 1 (iterPartial function indices) region := by
    intro point hpoint
    have hregular : ContDiffAt ℝ (1 + indices.length) function point :=
      (hfunction point (ball_subset_closedBall hpoint)).of_le (by
        exact_mod_cast (show 1 + indices.length ≤ order by omega))
    exact (classical_iterPartial_contDiffAt indices 1 function hregular).contDiffWithinAt
  let values (indices : List (Fin 2)) : L2D region :=
    if hindices : indices.length ≤ order then
      (hjetMem indices hindices).toLp (iterPartial function indices) else 0
  have hstep (direction : Fin 2) (indices : List (Fin 2)) (hindices : indices.length < order) :
      HasWeakDerivOn region direction (values indices) (values (direction :: indices)) := by
    have hweak := hasWeakGradOn_of_surface_contDiffOn isOpen_ball (hjetOn indices hindices)
    have hclasses := hasWeakDerivOn_surface_toLp (hjetMem indices hindices.le)
      (fun next => hjetMem (next :: indices) (by simp only [List.length_cons]; omega)) hweak direction
    simpa only [values, dite_eq_left hindices.le,
      dite_eq_left (show (direction :: indices).length ≤ order by simp only [List.length_cons]; omega),
      iterPartial] using hclasses
  have hmem : MemLp function 2 (volume.restrict region) := hjetMem [] (by simp)
  let family : HasIteratedWeakDerivOn region order (hmem.toLp function) := {
    D := values
    D_nil := by simp only [values, List.length_nil, dite_eq_left (Nat.zero_le order), iterPartial]
    D_step := hstep
  }
  let indices := (List.finite_length_le (Fin 2) order).toFinset
  let bound : ℝ := ∑ word ∈ indices, ‖family.D word‖
  refine ⟨hmem, family, bound, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro word hword
  apply Finset.single_le_sum (fun _ _ => norm_nonneg _)
  exact (List.finite_length_le (Fin 2) order).mem_toFinset.mpr hword

end

end JSPPenrose.SurfaceCalculus
