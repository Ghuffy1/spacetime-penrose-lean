module

public import JSPPenrose.HigherRegularizedSource
public import JSPPenrose.HalfBallSourceH2
public import JSPPenrose.BoundarySemilinearBootstrap
public import Mathlib.Data.Set.Finite.List
public import EllipticPdes.Regularity.HigherWeakDeriv

/-!
Classical one-sided derivatives on a compact half-ball supply actual L2
weak derivative families on its open upper part. The construction applies
to every finite order and retains the unweighted coordinate derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HalfBallHigherEmbedding

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.RegularizedNorm

/-- The outermost coordinate derivative is at the head of the list. -/
def iteratedWithinPartial (normal : SpatialIndex) :
    List SpatialIndex → (SpatialPoint → ℝ) → SpatialPoint → ℝ
  | [], function => function
  | direction :: rest, function =>
      withinPartial normal direction (iteratedWithinPartial normal rest function)

/-- Each derivative removes one order of one-sided classical regularity. -/
theorem iteratedWithinPartial_contDiffWithinAt
    (normal : SpatialIndex) (indices : List SpatialIndex) (order : ℕ)
    (function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hfunction : ContDiffWithinAt ℝ (order + indices.length) function
      (closedUpperHalfSpace normal) point) :
    ContDiffWithinAt ℝ order (iteratedWithinPartial normal indices function)
      (closedUpperHalfSpace normal) point := by
  induction indices generalizing order with
  | nil => simpa only [iteratedWithinPartial, List.length_nil, Nat.cast_zero, add_zero] using hfunction
  | cons direction rest ih =>
    have htail : ContDiffWithinAt ℝ (order + 1)
        (iteratedWithinPartial normal rest function) (closedUpperHalfSpace normal) point := by
      apply ih (order + 1)
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_succ, Nat.cast_one,
        Nat.cast_zero, zero_add, add_zero, add_assoc, add_comm, add_left_comm] using hfunction
    exact (htail.fderivWithin_right (uniqueDiffOn_closedUpperHalfSpace normal)
      (by simp) hpoint).clm_apply contDiffWithinAt_const

/-- Compact classical C^k regularity constructs every actual weak derivative through k. -/
theorem exists_iteratedWeakDerivatives_of_contDiffWithinAt_halfBall
    (order : ℕ) (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (function : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ order function (closedUpperHalfSpace normal) point) :
    ∃ hmem : MemLp function 2 (volume.restrict (openUpperHalfBall normal base radius)),
      ∃ derivatives : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius)
        order (hmem.toLp function),
          ∀ indices, indices.length ≤ order →
            (derivatives.D indices : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
                iteratedWithinPartial normal indices function := by
  let upper := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  have hopen : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hsubset : upper ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hjetContinuous (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      ContinuousOn (iteratedWithinPartial normal indices function) compact := by
    intro point hpoint
    have hregular : ContDiffWithinAt ℝ (0 + indices.length) function
        (closedUpperHalfSpace normal) point :=
      (hfunction point hpoint).of_le (by
        exact_mod_cast (show 0 + indices.length ≤ order by simpa only [zero_add] using hindices))
    exact (iteratedWithinPartial_contDiffWithinAt normal indices 0 function hpoint.2
      hregular).continuousWithinAt.mono inter_subset_right
  have hjetMem (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      MemLp (iteratedWithinPartial normal indices function) 2 (volume.restrict upper) :=
    memLp_two_of_continuousOn_compact hopen.measurableSet hcompact hsubset
      (hjetContinuous indices hindices)
  have hjetOn (indices : List SpatialIndex) (hindices : indices.length < order) :
      ContDiffOn ℝ 1 (iteratedWithinPartial normal indices function) upper := by
    intro point hpoint
    have hregular : ContDiffWithinAt ℝ (1 + indices.length) function
        (closedUpperHalfSpace normal) point :=
      (hfunction point (hsubset hpoint)).of_le (by
        exact_mod_cast (show 1 + indices.length ≤ order by omega))
    have hjet := iteratedWithinPartial_contDiffWithinAt normal indices 1 function
      (hsubset hpoint).2 hregular
    exact (hjet.contDiffAt (closedUpperHalfSpace_mem_nhds normal
      (show 0 < point normal from hpoint.2))).contDiffWithinAt
  let family (indices : List SpatialIndex) : L2D upper :=
    if hindices : indices.length ≤ order then
      (hjetMem indices hindices).toLp (iteratedWithinPartial normal indices function)
    else 0
  have hfamilyEqual (indices : List SpatialIndex) (hindices : indices.length ≤ order) :
      (family indices : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
        iteratedWithinPartial normal indices function := by
    simp only [family, dite_eq_left hindices]
    exact (hjetMem indices hindices).coeFn_toLp
  have hstep (direction : SpatialIndex) (indices : List SpatialIndex)
      (hindices : indices.length < order) :
      HasWeakDerivOn upper direction (family indices) (family (direction :: indices)) := by
    have hweak := hasWeakGradOn_of_coordinate_contDiffOn hopen (hjetOn indices hindices)
    have hwithin : HasWeakGradOn upper (iteratedWithinPartial normal indices function)
        (fun next => iteratedWithinPartial normal (next :: indices) function) := by
      apply hweak.congr_ae EventuallyEq.rfl
      intro next
      filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
      exact (withinPartial_eq_partialDerivative normal next
        (iteratedWithinPartial normal indices function)
        (show 0 < point normal from hpoint.2)).symm
    have hindicesLe : indices.length ≤ order := hindices.le
    have hconsLe (next : SpatialIndex) : (next :: indices).length ≤ order := by
      simp only [List.length_cons]
      omega
    simpa only [family, dite_eq_left hindicesLe, dite_eq_left (hconsLe direction),
      iteratedWithinPartial] using
      (JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp (hjetMem indices hindicesLe)
        (fun next => hjetMem (next :: indices) (hconsLe next)) hwithin direction)
  have hmem : MemLp function 2 (volume.restrict upper) := hjetMem [] (by simp)
  let derivatives : HasIteratedWeakDerivOn upper order (hmem.toLp function) := {
    D := family
    D_nil := by simp only [family, List.length_nil, dite_eq_left (Nat.zero_le order), iteratedWithinPartial]
    D_step := hstep
  }
  exact ⟨hmem, derivatives, hfamilyEqual⟩

/-- The norm bound exists because only finitely many derivative words have bounded length. -/
theorem exists_iteratedL2Bound
    {region : Set SpatialPoint} {order : ℕ} {function : L2D region}
    (derivatives : HasIteratedWeakDerivOn region order function) :
    ∃ bound : ℝ, 0 ≤ bound ∧ IteratedL2Bound derivatives bound := by
  classical
  let indices := (List.finite_length_le SpatialIndex order).toFinset
  let bound : ℝ := ∑ word ∈ indices, ‖derivatives.D word‖
  refine ⟨bound, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro word hword
  apply Finset.single_le_sum (fun _ _ => norm_nonneg _)
  exact (List.finite_length_le SpatialIndex order).mem_toFinset.mpr hword

/-- The source of a C^(k+1) scalar supplies an actual weak H^k datum. -/
theorem exists_iteratedWeakDerivatives_of_regularizedSource_halfBall
    (order : ℕ) (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ order coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ order weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ order regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ order forcing (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ (order + 1) function (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (scale : ℝ)
    (hnonzero : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      scale * regularizer point ≠ 0) :
    ∃ hmem : MemLp (weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
        coefficient weight regularizer forcing function scale) 2
        (volume.restrict (openUpperHalfBall normal base radius)),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order
        (hmem.toLp (weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
          coefficient weight regularizer forcing function scale))) := by
  let source := weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
    coefficient weight regularizer forcing function scale
  have hsource : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ order source (closedUpperHalfSpace normal) point := by
    intro point hpoint
    exact weightedCoordinateSourceWithin_contDiffWithinAt_order
      (uniqueDiffOn_closedUpperHalfSpace normal) hpoint.2
      (hcoefficient point hpoint) (hweight point hpoint) (hregularizer point hpoint)
      (hforcing point hpoint) (hfunction point hpoint) (hpositive point hpoint)
      scale (hnonzero point hpoint)
  obtain ⟨hmem, derivatives, _⟩ :=
    exists_iteratedWeakDerivatives_of_contDiffWithinAt_halfBall order normal base radius source hsource
  exact ⟨hmem, ⟨derivatives⟩⟩

end

end JSPPenrose.HalfBallHigherEmbedding
