module

public import JSPPenrose.ConstantHarmonicHolder

/-!
Every Hessian component of a smooth constant-coefficient solution with
constant source is harmonic. Applying the uniform scalar estimate to each component after
subtracting an arbitrary constant controls its Hölder oscillation by
the Hessian's L2 excess.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

def hessianExcessSquare (function : SpatialPoint → ℝ) (matrix : CovariantTensor)
    (point : SpatialPoint) : ℝ :=
  ∑ row : SpatialIndex, ∑ column : SpatialIndex,
    (partialD row (partialD column function) point - matrix row column) ^ 2

theorem partialD_sub_constant (function : SpatialPoint → ℝ) (constant : ℝ) (index : SpatialIndex) :
    partialD index (fun point => function point - constant) = partialD index function := by
  funext point
  unfold partialD
  rw [fderiv_sub_const]

theorem principalValue_sub_constant (coefficient : TensorField)
    (function : SpatialPoint → ℝ) (constant : ℝ) :
    principalValue coefficient (fun point => function point - constant) =
      principalValue coefficient function := by
  funext point
  simp only [principalValue, partialD_sub_constant]

theorem constant_principal_partial_harmonic
    (matrix : CovariantTensor) (function : SpatialPoint → ℝ) (constantSource : ℝ)
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) function region)
    (hequation : ∀ point ∈ region, principalValue (fun _ => matrix) function point = constantSource)
    (direction : SpatialIndex) :
    ∀ point ∈ region, principalValue (fun _ => matrix) (partialD direction function) point = 0 := by
  intro point hpoint
  have hzero : principalValue (fun _ => matrix) function =ᶠ[𝓝 point] (fun _ => constantSource) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨region, hregion.mem_nhds hpoint, hequation⟩
  have hderivative : partialD direction (principalValue (fun _ => matrix) function) point = 0 := by
    unfold partialD
    simp only [hzero.fderiv_eq, fderiv_const_apply, zero_apply]
  have hidentity := principalValue_derivative (fun _ => matrix) function contDiffAt_const
    ((hsmooth.contDiffAt (hregion.mem_nhds hpoint)).of_le (by simp)) direction
  have hconstant (row column : SpatialIndex) :
      partialD direction (fun _ : SpatialPoint => matrix row column) point = 0 := by
    simp only [partialD, fderiv_const_apply, zero_apply]
  simp only [hconstant, zero_mul, Finset.sum_const_zero, sub_zero] at hidentity
  exact hidentity.symm.trans hderivative

theorem exists_uniform_constant_harmonic_hessian_holder
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant : ℝ≥0, ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ) (constantSource : ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = constantSource) →
      ∀ (reference : CovariantTensor) (size : ℝ≥0),
      (∫ point in closedBall (0 : SpatialPoint) 2, hessianExcessSquare function reference point) ≤
        (size : ℝ) ^ 2 →
      ∀ row column, HolderOnWith (constant * size) (1 / 2 : ℝ≥0)
        (fun point => partialD row (partialD column function) point - reference row column)
        (ball (0 : SpatialPoint) (1 / 2)) := by
  obtain ⟨constant, hconstant⟩ :=
    exists_uniform_constant_harmonic_holder ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, ?_⟩
  intro matrix function constantSource hcoercive hoperator hentries hclose hsmooth hequation reference size hsize row column
  have hfirstSmooth (index : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD index function) point :=
    ((hsmooth point hpoint).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hsecondSmooth (first second : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD first (partialD second function)) point :=
    ((hfirstSmooth second point hpoint).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hsmoothOpen : ContDiffOn ℝ (⊤ : ℕ∞) function (ball (0 : SpatialPoint) 2) :=
    fun point hpoint => (hsmooth point (ball_subset_closedBall hpoint)).contDiffWithinAt
  have hfirstEquation (index : SpatialIndex) :
      ∀ point ∈ ball (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) (partialD index function) point = 0 :=
    constant_principal_partial_harmonic matrix function constantSource isOpen_ball hsmoothOpen
      (fun point hpoint => hequation point (ball_subset_closedBall hpoint)) index
  have hsecondEquation : ∀ point ∈ ball (0 : SpatialPoint) 2,
      principalValue (fun _ => matrix) (partialD row (partialD column function)) point = 0 :=
    constant_principal_partial_harmonic matrix (partialD column function) 0 isOpen_ball
      (fun point hpoint => (hfirstSmooth column point (ball_subset_closedBall hpoint)).contDiffWithinAt)
      (hfirstEquation column) row
  let component : SpatialPoint → ℝ :=
    fun point => partialD row (partialD column function) point - reference row column
  have hcomponentSmooth (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) component point :=
    (hsecondSmooth row column point hpoint).sub contDiffAt_const
  have hcomponentEquationOpen : ∀ point ∈ ball (0 : SpatialPoint) 2,
      principalValue (fun _ => matrix) component point = 0 := by
    intro point hpoint
    rw [show component = (fun point => partialD row (partialD column function) point -
      reference row column) from rfl, principalValue_sub_constant]
    exact hsecondEquation point hpoint
  have hprincipalContinuous : ContinuousOn (principalValue (fun _ => matrix) component)
      (closedBall (0 : SpatialPoint) 2) := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro first _
    apply continuousOn_finsetSum
    intro second _
    apply continuousOn_const.mul
    intro point hpoint
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD second component) point := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        (fun other => fderiv ℝ component other (EuclideanSpace.single second 1)) point
      exact ((hcomponentSmooth point hpoint).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    have hsecond : ContDiffAt ℝ (⊤ : ℕ∞)
        (partialD first (partialD second component)) point := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        (fun other => fderiv ℝ (partialD second component) other
          (EuclideanSpace.single first 1)) point
      exact (hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact hsecond.continuousAt.continuousWithinAt
  have hcomponentEquation : ∀ point ∈ closedBall (0 : SpatialPoint) 2,
      principalValue (fun _ => matrix) component point = 0 := by
    exact Set.EqOn.of_subset_closure hcomponentEquationOpen hprincipalContinuous
      continuousOn_const ball_subset_closedBall
      (by simpa only [closure_ball (0 : SpatialPoint) (show (2 : ℝ) ≠ 0 by norm_num)]
        using (subset_rfl : closedBall (0 : SpatialPoint) 2 ⊆ closedBall (0 : SpatialPoint) 2))
  have hexcessContinuous : ContinuousOn (hessianExcessSquare function reference)
      (closedBall (0 : SpatialPoint) 2) := by
    apply continuousOn_finsetSum
    intro first _
    apply continuousOn_finsetSum
    intro second _
    have hentryContinuous : ContinuousOn
        (fun point => partialD first (partialD second function) point - reference first second)
        (closedBall (0 : SpatialPoint) 2) :=
      fun point hpoint => ((hsecondSmooth first second point hpoint).continuousAt.sub
        continuousAt_const).continuousWithinAt
    exact hentryContinuous.pow 2
  have hcomponentIntegral : (∫ point in closedBall (0 : SpatialPoint) 2, component point ^ 2) ≤
      ∫ point in closedBall (0 : SpatialPoint) 2, hessianExcessSquare function reference point := by
    have hcomponentContinuous : ContinuousOn component (closedBall (0 : SpatialPoint) 2) :=
      fun point hpoint => (hcomponentSmooth point hpoint).continuousAt.continuousWithinAt
    apply setIntegral_mono_on
      ((hcomponentContinuous.pow 2).integrableOn_compact (isCompact_closedBall _ _))
      (hexcessContinuous.integrableOn_compact (isCompact_closedBall _ _)) isClosed_closedBall.measurableSet
    intro point _
    change (partialD row (partialD column function) point - reference row column) ^ 2 ≤
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (partialD first (partialD second function) point - reference first second) ^ 2
    calc
      (partialD row (partialD column function) point - reference row column) ^ 2 ≤
          ∑ second : SpatialIndex,
            (partialD row (partialD second function) point - reference row second) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun second : SpatialIndex =>
            (partialD row (partialD second function) point - reference row second) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ column)
      _ ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
          (partialD first (partialD second function) point - reference first second) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun first : SpatialIndex => ∑ second : SpatialIndex,
            (partialD first (partialD second function) point - reference first second) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ row)
  exact hconstant matrix component hcoercive hoperator hentries hclose hcomponentSmooth
    hcomponentEquation size (hcomponentIntegral.trans hsize)

end

end JSPPenrose.CompactFlatHessian
