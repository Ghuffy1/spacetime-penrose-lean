module

public import JSPPenrose.ClassicalInteriorWeakJets
public import JSPPenrose.HigherShiftedSource

/-!
The actual metric source inherits every available Sobolev order of the
gradient on interior balls. The scalar has a C1 representative and the
fixed coefficient fields and vector shift are smooth. Positive
regularization supplies a compact interval for square-root composition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.InteriorSobolevAlgebra

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.WeakRegularizedSource

private theorem smooth_local_family
    (base : SpatialPoint) (outerRadius : ℝ) (order : ℕ) (function : SpatialPoint → ℝ)
    (hsmooth : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ function point) :
    LocalBallHk base outerRadius order function := by
  intro radius hradius hradii
  obtain ⟨hmem, family, _⟩ := exists_iteratedWeakDerivatives_of_contDiffAt_ball
    order base radius function (fun point hp =>
      (hsmooth point (closedBall_subset_closedBall hradii.le hp)).of_le (by simp))
  exact ⟨hmem, ⟨family⟩⟩

private theorem gradient_local_family
    (base : SpatialPoint) (outerRadius : ℝ) (order : ℕ) (function : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 function point)
    (hmem : MemLp function 2 (volume.restrict (ball base outerRadius)))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) (order + 1) (hmem.toLp function))
    (index : SpatialIndex) : LocalBallHk base outerRadius order (partialD index function) := by
  let outer := ball base outerRadius
  have hfunctionOn : ContDiffOn ℝ 1 function outer :=
    fun point hp => (hfunction point (ball_subset_closedBall hp)).contDiffWithinAt
  have hgradientMem (next : SpatialIndex) : MemLp (partialD next function) 2 (volume.restrict outer) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base outerRadius)
      ball_subset_closedBall
      (fun point hp => (((hfunction point hp).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt) 2
  have hweakClass := JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hmem hgradientMem
    (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hfunctionOn) index
  have hfirstEq : family.D [index] = (hgradientMem index).toLp (partialD index function) :=
    NormalFourthDerivative.weakDerivOn_unique_of_isOpen isOpen_ball index
      (family.hasWeakDerivOn_D_singleton index) hweakClass
  intro radius hradius hradii
  have hsubset : ball base radius ⊆ outer := ball_subset_ball hradii.le
  let value := restrictL2 (Ω := ball base radius) (extendL2 isOpen_ball.measurableSet (family.D [index]))
  have hfirstRep : (family.D [index] : SpatialPoint → ℝ) =ᵐ[volume.restrict outer] partialD index function := by
    rw [hfirstEq]
    exact (hgradientMem index).coeFn_toLp
  have hvalue : (value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)] partialD index function :=
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset _).trans
      (ae_restrict_of_ae_restrict_of_subset hsubset hfirstRep)
  have hvalueMem := (Lp.memLp value).ae_eq hvalue
  have hvalueEq : value = hvalueMem.toLp (partialD index function) :=
    Lp.ext (hvalue.trans hvalueMem.coeFn_toLp.symm)
  exact ⟨hvalueMem, ⟨((family.deriv index).restrict isOpen_ball.measurableSet
    isOpen_ball.measurableSet hsubset).congr hvalueEq⟩⟩

theorem shifted_metric_source_local_Hk
    (order : ℕ) (base : SpatialPoint) (outerRadius : ℝ)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ forcing point)
    (hshift : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ shift point)
    (hfunction : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 function point)
    (hmem : MemLp function 2 (volume.restrict (ball base outerRadius)))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) (order + 2 + 1) (hmem.toLp function))
    (hpositive : ∀ point ∈ closedBall base outerRadius, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0) :
    LocalBallHk base outerRadius (order + 2)
      (fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => partialD index function point) + shift point)
        (regularizer point) + forcing point) := by
  let compact := closedBall base outerRadius
  let entry := fun first second : SpatialIndex => fun point => coefficient point first second
  let vector := fun index : SpatialIndex => fun point => partialD index function point + shift point index
  let gradient := fun point => (WithLp.toLp 2 (fun index => partialD index function point) : SpatialPoint)
  let radicand := fun point => (∑ first, ∑ second,
    entry first second point * vector first point * vector second point) + regularizer point ^ 2
  have hentry (first second : SpatialIndex) : LocalBallHk base outerRadius (order + 2) (entry first second) :=
    smooth_local_family base outerRadius (order + 2) _ (fun point hp =>
      (tensorEntryMap first second).contDiff.contDiffAt.comp point (hcoefficient point hp))
  have hvector (index : SpatialIndex) : LocalBallHk base outerRadius (order + 2) (vector index) :=
    (gradient_local_family base outerRadius (order + 2) function hfunction hmem family index).add
      (smooth_local_family base outerRadius (order + 2) _ (fun point hp =>
        (EuclideanSpace.proj index : SpatialPoint →L[ℝ] ℝ).contDiff.contDiffAt.comp point (hshift point hp)))
  have hreg := smooth_local_family base outerRadius (order + 2) regularizer hregularizer
  have hw := smooth_local_family base outerRadius (order + 2) weight hweight
  have hf := smooth_local_family base outerRadius (order + 2) forcing hforcing
  have hgradient : ContinuousOn gradient compact := by
    apply (PiLp.continuous_toLp (p := 2) (β := fun _ : SpatialIndex => ℝ)).comp_continuousOn
    exact continuousOn_pi.mpr (fun index point hp =>
      (((hfunction point hp).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt)
  have hvectorContinuous : ContinuousOn (fun point => gradient point + shift point) compact :=
    hgradient.add (fun point hp => (hshift point hp).continuousAt.continuousWithinAt)
  have hmatrix : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousAt.continuousWithinAt)
  have hradicandEq (point : SpatialPoint) : radicand point =
      ⟪Elliptic.matrixCLM (coefficient point) (gradient point + shift point), gradient point + shift point⟫ +
        regularizer point ^ 2 := by
    have hcoord (index : SpatialIndex) : vector index point = (gradient point + shift point) index := rfl
    change (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      coefficient point first second * vector first point * vector second point) + regularizer point ^ 2 = _
    simp_rw [hcoord]
    rw [coordinate_quadratic_eq_inner]
  have hregularizerContinuous : ContinuousOn regularizer compact :=
    fun point hp => (hregularizer point hp).continuousAt.continuousWithinAt
  have hradicandContinuous : ContinuousOn radicand compact :=
    (((hmatrix.clm_apply hvectorContinuous).inner hvectorContinuous).add
      (hregularizerContinuous.pow 2)).congr (fun point _ => hradicandEq point)
  have hradicandPositive (point : SpatialPoint) (hp : point ∈ compact) : 0 < radicand point := by
    rw [hradicandEq]
    exact add_pos_of_nonneg_of_pos (hpositive point hp _) (sq_pos_of_ne_zero (hnonzero point hp))
  obtain ⟨lower, hlower, hlowerBound⟩ := (isCompact_closedBall base outerRadius).exists_forall_le'
    hradicandContinuous hradicandPositive
  obtain ⟨upper, hupper⟩ := (isCompact_closedBall base outerRadius).exists_bound_of_continuousOn hradicandContinuous
  have hvalues : ∀ᵐ point ∂volume.restrict (ball base outerRadius), radicand point ∈ Icc lower upper := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    exact ⟨hlowerBound point (ball_subset_closedBall hp),
      (le_abs_self _).trans (hupper point (ball_subset_closedBall hp))⟩
  have hresult := regularized_quadratic_source_local_Hk order base outerRadius entry vector
    regularizer weight forcing hentry hvector hreg hw hf hlower hvalues
  have hequal : (fun point => weight point * Real.sqrt (radicand point) + forcing point) =
      (fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (gradient point + shift point) (regularizer point) + forcing point) := by
    funext point
    rw [hradicandEq]
    rfl
  change LocalBallHk base outerRadius (order + 2)
    (fun point => weight point * Real.sqrt (radicand point) + forcing point) at hresult
  rw [hequal] at hresult
  exact hresult

end

end JSPPenrose.InteriorSobolevAlgebra
