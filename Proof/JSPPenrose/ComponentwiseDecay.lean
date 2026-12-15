module

public import JSPPenrose.AsymptoticDecay
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
Equivalence of differentiated tensor-norm decay with the bounds on coordinate
derivatives used in the original asymptotic-flatness hypotheses.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Function Set
open scoped BigOperators ContDiff NNReal Matrix.Norms.Elementwise

abbrev TensorDifferential (order : ℕ) := SpatialPoint [×order]→L[ℝ] CovariantTensor

/-- Every coefficient of a multilinear tensor derivative in the standard coordinate frame. -/
def tensorDerivativeCoordinates (order : ℕ) :
    TensorDifferential order →L[ℝ] ((Fin order → SpatialIndex) → CovariantTensor) :=
  ContinuousLinearMap.pi fun axes =>
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin order => SpatialPoint) CovariantTensor
      (fun i => spatialDirection (axes i))

theorem tensorDerivativeCoordinates_apply (order : ℕ) (A : TensorDifferential order)
    (axes : Fin order → SpatialIndex) :
    tensorDerivativeCoordinates order A axes = A (fun i => spatialDirection (axes i)) := rfl

theorem tensorDerivativeCoordinates_injective (order : ℕ) :
    Injective (tensorDerivativeCoordinates order) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear
    (fun _ : Fin order => (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis)
  intro axes
  have hvalue := congrArg (fun f : (Fin order → SpatialIndex) → CovariantTensor => f axes) h
  convert! hvalue using 1
  · simp only [tensorDerivativeCoordinates_apply, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis, spatialDirection]
    rfl
  · simp only [tensorDerivativeCoordinates_apply, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis, spatialDirection]
    rfl

theorem tensorDerivativeCoordinates_norm_le (order : ℕ) (A : TensorDifferential order) :
    ‖tensorDerivativeCoordinates order A‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
  intro axes
  rw [tensorDerivativeCoordinates_apply]
  calc
    ‖A (fun i => spatialDirection (axes i))‖ ≤
        ‖A‖ * ∏ i : Fin order, ‖spatialDirection (axes i)‖ := A.le_opNorm _
    _ = ‖A‖ := by simp [spatialDirection]

theorem tensorDerivativeCoordinates_bound (order : ℕ) :
    ∃ constant : ℝ≥0, 0 < constant ∧ ∀ A : TensorDifferential order,
      ‖A‖ ≤ (constant : ℝ) * ‖tensorDerivativeCoordinates order A‖ := by
  let forget : TensorDifferential order →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin order => SpatialPoint) CovariantTensor :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  let : FiniteDimensional ℝ (TensorDifferential order) :=
    Module.Finite.of_injective forget ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨constant, hconstant, hbound⟩ :=
    (tensorDerivativeCoordinates order).toLinearMap.injective_iff_antilipschitz.mp
      (tensorDerivativeCoordinates_injective order)
  exact ⟨constant, hconstant, fun A =>
    (tensorDerivativeCoordinates order).bound_of_antilipschitz hbound A⟩

theorem tensorDerivative_entry_le_norm (order : ℕ) (A : TensorDifferential order)
    (axes : Fin order → SpatialIndex) (i j : SpatialIndex) :
    |A (fun a => spatialDirection (axes a)) i j| ≤ ‖A‖ := by
  have h := (Matrix.norm_apply_le_norm (tensorDerivativeCoordinates order A axes)
    (i := i) (j := j)).trans (norm_le_pi_norm (tensorDerivativeCoordinates order A) axes)
  have hentry : |A (fun a => spatialDirection (axes a)) i j| ≤
      ‖tensorDerivativeCoordinates order A‖ := by
    simpa only [tensorDerivativeCoordinates_apply, Real.norm_eq_abs] using h
  exact hentry.trans (tensorDerivativeCoordinates_norm_le order A)

/-- A common radius and constant bound every coordinate derivative through the given order. -/
def ComponentwiseTensorDecay (order : ℕ) (rate : ℝ) (field : TensorField) : Prop :=
  ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
    ∀ derivativeOrder ≤ order, ∀ x : SpatialPoint, radius < ‖x‖ →
      ∀ axes : Fin derivativeOrder → SpatialIndex, ∀ i j : SpatialIndex,
        |iteratedFDeriv ℝ derivativeOrder field x
          (fun a => spatialDirection (axes a)) i j| ≤
          constant * ‖x‖ ^ (-(rate + (derivativeOrder : ℝ)))

theorem TensorDecay.componentwise {order : ℕ} {rate : ℝ} {field : TensorField}
    (hdecay : TensorDecay order rate field) : ComponentwiseTensorDecay order rate field := by
  obtain ⟨constant, hc, radius, hr, hbound⟩ := hdecay
  refine ⟨constant, hc, radius, hr, ?_⟩
  intro n hn x hx axes i j
  exact (tensorDerivative_entry_le_norm n (iteratedFDeriv ℝ n field x) axes i j).trans
    (hbound n hn x hx)

theorem ComponentwiseTensorDecay.tensorDecay {order : ℕ} {rate : ℝ} {field : TensorField}
    (hdecay : ComponentwiseTensorDecay order rate field) : TensorDecay order rate field := by
  classical
  obtain ⟨constant, hc, radius, hr, hbound⟩ := hdecay
  choose K hK hKbound using tensorDerivativeCoordinates_bound
  let multiplier : ℝ := (∑ n ∈ Finset.range (order + 1), (K n : ℝ)) + 1
  have hmultiplier : 0 < multiplier := by
    dsimp [multiplier]
    positivity
  refine ⟨multiplier * constant, mul_pos hmultiplier hc, radius, hr, ?_⟩
  intro n hn x hx
  have hscale : 0 ≤ constant * ‖x‖ ^ (-(rate + (n : ℝ))) :=
    mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg x) _)
  have hcoordinates : ‖tensorDerivativeCoordinates n (iteratedFDeriv ℝ n field x)‖ ≤
      constant * ‖x‖ ^ (-(rate + (n : ℝ))) := by
    apply (pi_norm_le_iff_of_nonneg hscale).mpr
    intro axes
    apply (Matrix.norm_le_iff hscale).mpr
    intro i j
    change ‖iteratedFDeriv ℝ n field x (fun a => spatialDirection (axes a)) i j‖ ≤ _
    simpa only [Real.norm_eq_abs] using hbound n hn x hx axes i j
  have hKle : (K n : ℝ) ≤ multiplier := by
    have hmem : n ∈ Finset.range (order + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hsum := Finset.single_le_sum (fun m (_ : m ∈ Finset.range (order + 1)) => (K m).property) hmem
    exact hsum.trans (le_add_of_nonneg_right zero_le_one)
  calc
    ‖iteratedFDeriv ℝ n field x‖ ≤ (K n : ℝ) *
        ‖tensorDerivativeCoordinates n (iteratedFDeriv ℝ n field x)‖ := hKbound n _
    _ ≤ multiplier * (constant * ‖x‖ ^ (-(rate + (n : ℝ)))) := by gcongr
    _ = multiplier * constant * ‖x‖ ^ (-(rate + (n : ℝ))) := (mul_assoc _ _ _).symm

theorem tensorDecay_iff_componentwise (order : ℕ) (rate : ℝ) (field : TensorField) :
    TensorDecay order rate field ↔ ComponentwiseTensorDecay order rate field :=
  ⟨TensorDecay.componentwise, ComponentwiseTensorDecay.tensorDecay⟩

/-- Evaluation of one tensor entry as a continuous linear map. -/
def tensorEntryMap (i j : SpatialIndex) : CovariantTensor →L[ℝ] ℝ := by
  let row : CovariantTensor →L[ℝ] (SpatialIndex → ℝ) := ContinuousLinearMap.proj i
  let entry : (SpatialIndex → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact entry.comp row

theorem iteratedFDeriv_tensorEntry {field : TensorField} {x : SpatialPoint}
    {regularity : WithTop ℕ∞} (hf : ContDiffAt ℝ regularity field x) (order : ℕ)
    (horder : order ≤ regularity) (directions : Fin order → SpatialPoint) (i j : SpatialIndex) :
    iteratedFDeriv ℝ order (fun y => field y i j) x directions =
      iteratedFDeriv ℝ order field x directions i j := by
  have h := (tensorEntryMap i j).iteratedFDeriv_comp_left hf horder
  have hvalue := congrArg (fun A => A directions) h
  exact hvalue

theorem iteratedFDeriv_two_partial {f : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : ContDiffAt ℝ 2 f x) (axes : Fin 2 → SpatialIndex) :
    iteratedFDeriv ℝ 2 f x (fun a => spatialDirection (axes a)) =
      partialDerivative (axes 0) (partialDerivative (axes 1) f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [iteratedFDeriv_two_apply]
  unfold partialDerivative
  rw [fderiv_clm_apply hd (differentiableAt_const (spatialDirection (axes 1)))]
  simp

/-- Iterated ordinary coordinate partial derivatives, ordered from outermost to innermost. -/
def coordinatePartial : (order : ℕ) → (Fin order → SpatialIndex) →
    (SpatialPoint → ℝ) → SpatialPoint → ℝ
  | 0, _, f => f
  | order + 1, axes, f =>
      partialDerivative (axes 0) (coordinatePartial order (Fin.tail axes) f)

theorem coordinatePartial_eq_iteratedFDeriv {f : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : ContDiffAt ℝ 2 f x) {order : ℕ} (horder : order ≤ 2)
    (axes : Fin order → SpatialIndex) :
    coordinatePartial order axes f x =
      iteratedFDeriv ℝ order f x (fun a => spatialDirection (axes a)) := by
  interval_cases order
  · simp [coordinatePartial]
  · simp [coordinatePartial, partialDerivative]
  · simpa only [coordinatePartial, Fin.tail, Fin.succ_zero_eq_one] using
      (iteratedFDeriv_two_partial hf axes).symm

theorem coordinatePartial_tensorEntry {field : TensorField} {x : SpatialPoint}
    (hf : ContDiffAt ℝ 2 field x) {order : ℕ} (horder : order ≤ 2)
    (axes : Fin order → SpatialIndex) (i j : SpatialIndex) :
    coordinatePartial order axes (fun y => field y i j) x =
      iteratedFDeriv ℝ order field x (fun a => spatialDirection (axes a)) i j := by
  have hentry : ContDiffAt ℝ 2 (fun y => field y i j) x :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp x hf
  rw [coordinatePartial_eq_iteratedFDeriv hentry horder]
  exact iteratedFDeriv_tensorEntry hf order (by exact_mod_cast horder) _ i j

/-- The usual componentwise bounds on ordinary partial derivatives through the given order. -/
def CoordinatePartialTensorDecay (order : ℕ) (rate : ℝ) (field : TensorField) : Prop :=
  ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
    ∀ derivativeOrder ≤ order, ∀ x : SpatialPoint, radius < ‖x‖ →
      ∀ axes : Fin derivativeOrder → SpatialIndex, ∀ i j : SpatialIndex,
        |coordinatePartial derivativeOrder axes (fun y => field y i j) x| ≤
          constant * ‖x‖ ^ (-(rate + (derivativeOrder : ℝ)))

theorem componentwise_iff_coordinatePartial {order : ℕ} (horder : order ≤ 2)
    (rate : ℝ) (field : TensorField) (smoothRadius : ℝ)
    (hsmooth : ∀ x : SpatialPoint, smoothRadius < ‖x‖ → ContDiffAt ℝ 2 field x) :
    ComponentwiseTensorDecay order rate field ↔ CoordinatePartialTensorDecay order rate field := by
  constructor
  · rintro ⟨constant, hc, radius, hr, hbound⟩
    refine ⟨constant, hc, max radius smoothRadius, hr.trans_le (le_max_left _ _), ?_⟩
    intro n hn x hx axes i j
    rw [coordinatePartial_tensorEntry (hsmooth x ((le_max_right _ _).trans_lt hx))
      (hn.trans horder)]
    exact hbound n hn x ((le_max_left _ _).trans_lt hx) axes i j
  · rintro ⟨constant, hc, radius, hr, hbound⟩
    refine ⟨constant, hc, max radius smoothRadius, hr.trans_le (le_max_left _ _), ?_⟩
    intro n hn x hx axes i j
    rw [← coordinatePartial_tensorEntry (hsmooth x ((le_max_right _ _).trans_lt hx))
      (hn.trans horder)]
    exact hbound n hn x ((le_max_left _ _).trans_lt hx) axes i j

theorem tensorDecay_iff_coordinatePartial {order : ℕ} (horder : order ≤ 2)
    (rate : ℝ) (field : TensorField) (smoothRadius : ℝ)
    (hsmooth : ∀ x : SpatialPoint, smoothRadius < ‖x‖ → ContDiffAt ℝ 2 field x) :
    TensorDecay order rate field ↔ CoordinatePartialTensorDecay order rate field :=
  (tensorDecay_iff_componentwise order rate field).trans
    (componentwise_iff_coordinatePartial horder rate field smoothRadius hsmooth)

end

end JSPPenrose
