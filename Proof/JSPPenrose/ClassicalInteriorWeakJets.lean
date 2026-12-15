module

public import JSPPenrose.LocalInteriorSourceAlgebra

/-!
Finite classical regularity on a closed ball gives actual L2 weak jets
on its open interior. Each derivative consumes one classical order.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.InteriorSobolevAlgebra

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem iterPartial_contDiffAt
    (indices : List SpatialIndex) (order : ℕ) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hfunction : ContDiffAt ℝ (order + indices.length) function point) :
    ContDiffAt ℝ order (iterPartial function indices) point := by
  induction indices generalizing order with
  | nil => simpa only [iterPartial, List.length_nil, Nat.cast_zero, add_zero] using hfunction
  | cons direction rest ih =>
    have htail : ContDiffAt ℝ (order + 1) (iterPartial function rest) point := by
      apply ih (order + 1)
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_succ, Nat.cast_one,
        Nat.cast_zero, zero_add, add_zero, add_assoc, add_comm, add_left_comm] using hfunction
    exact (htail.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem exists_iteratedWeakDerivatives_of_contDiffAt_ball
    (order : ℕ) (base : SpatialPoint) (radius : ℝ) (function : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base radius, ContDiffAt ℝ order function point) :
    ∃ hmem : MemLp function 2 (volume.restrict (ball base radius)),
      ∃ derivatives : HasIteratedWeakDerivOn (ball base radius) order (hmem.toLp function),
        ∀ indices, indices.length ≤ order →
          (derivatives.D indices : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
            iterPartial function indices := by
  let region := ball base radius
  have hjetContinuous (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      ContinuousOn (iterPartial function indices) (closedBall base radius) := by
    intro point hp
    have hregular : ContDiffAt ℝ (0 + indices.length) function point :=
      (hfunction point hp).of_le (by exact_mod_cast (show 0 + indices.length ≤ order by omega))
    exact (iterPartial_contDiffAt indices 0 function hregular).continuousAt.continuousWithinAt
  have hjetMem (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      MemLp (iterPartial function indices) 2 (volume.restrict region) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base radius)
      ball_subset_closedBall (hjetContinuous indices hindices) 2
  have hjetOn (indices : List SpatialIndex) (hindices : indices.length < order) :
      ContDiffOn ℝ 1 (iterPartial function indices) region := by
    intro point hp
    have hregular : ContDiffAt ℝ (1 + indices.length) function point :=
      (hfunction point (ball_subset_closedBall hp)).of_le (by
        exact_mod_cast (show 1 + indices.length ≤ order by omega))
    exact (iterPartial_contDiffAt indices 1 function hregular).contDiffWithinAt
  let family (indices : List SpatialIndex) : L2D region :=
    if hindices : indices.length ≤ order then
      (hjetMem indices hindices).toLp (iterPartial function indices) else 0
  have hfamilyEqual (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      (family indices : SpatialPoint → ℝ) =ᵐ[volume.restrict region] iterPartial function indices := by
    simp only [family, dite_eq_left hindices]
    exact (hjetMem indices hindices).coeFn_toLp
  have hstep (direction : SpatialIndex) (indices : List SpatialIndex) (hindices : indices.length < order) :
      HasWeakDerivOn region direction (family indices) (family (direction :: indices)) := by
    have hweak := hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (hjetOn indices hindices)
    have hweakClass := JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp
      (hjetMem indices hindices.le)
      (fun next => hjetMem (next :: indices) (by simp only [List.length_cons]; omega)) hweak direction
    simpa only [family, dite_eq_left hindices.le,
      dite_eq_left (show (direction :: indices).length ≤ order by simp only [List.length_cons]; omega),
      iterPartial] using hweakClass
  have hmem : MemLp function 2 (volume.restrict region) := hjetMem [] (by simp)
  let derivatives : HasIteratedWeakDerivOn region order (hmem.toLp function) := {
    D := family
    D_nil := by simp only [family, List.length_nil, dite_eq_left (Nat.zero_le order), iterPartial]
    D_step := hstep
  }
  exact ⟨hmem, derivatives, hfamilyEqual⟩

end

end JSPPenrose.InteriorSobolevAlgebra
