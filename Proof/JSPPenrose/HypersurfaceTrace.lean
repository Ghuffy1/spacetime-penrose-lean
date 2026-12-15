module

public import JSPPenrose.ADMMomentumExistence

/-!
Orthogonal tangent projection and traces along a hypersurface normal.
These contractions will be used for the geometric null expansions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.MetricContraction

noncomputable section

open InnerProductSpace
open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def normalProjection (normal : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - rankOne ℝ normal normal

theorem normalProjection_apply (normal vector : V) :
    normalProjection normal vector = vector - inner ℝ normal vector • normal := by
  simp [normalProjection, rankOne_apply]

theorem normalProjection_neg (normal : V) : normalProjection (-normal) = normalProjection normal := by
  ext vector
  simp [normalProjection_apply]

theorem normalProjection_normal {normal : V} (hunit : inner ℝ normal normal = 1) :
    normalProjection normal normal = 0 := by
  rw [normalProjection_apply, hunit, one_smul, sub_self]

theorem inner_normalProjection {normal : V} (hunit : inner ℝ normal normal = 1) (vector : V) :
    inner ℝ normal (normalProjection normal vector) = 0 := by
  rw [normalProjection_apply, inner_sub_right, inner_smul_right, hunit, mul_one, sub_self]

theorem normalProjection_idempotent {normal : V} (hunit : inner ℝ normal normal = 1) (vector : V) :
    normalProjection normal (normalProjection normal vector) = normalProjection normal vector := by
  rw [normalProjection_apply, inner_normalProjection hunit]
  simp

theorem normalProjection_fixed {normal vector : V} (horthogonal : inner ℝ normal vector = 0) :
    normalProjection normal vector = vector := by
  rw [normalProjection_apply, horthogonal, zero_smul, sub_zero]

theorem normalProjection_range {normal : V} (hunit : inner ℝ normal normal = 1) :
    LinearMap.range (normalProjection normal).toLinearMap =
      LinearMap.ker (innerSL ℝ normal).toLinearMap := by
  ext vector
  constructor
  · rintro ⟨other, rfl⟩
    exact inner_normalProjection hunit other
  · intro hvector
    refine ⟨vector, ?_⟩
    change inner ℝ normal vector = 0 at hvector
    simp [normalProjection_apply, hvector]

variable [FiniteDimensional ℝ V]

theorem normalProjection_finrank {normal : V} (hunit : inner ℝ normal normal = 1) :
    Module.finrank ℝ (LinearMap.range (normalProjection normal).toLinearMap) + 1 =
      Module.finrank ℝ V := by
  have hsurjective : Function.Surjective (innerSL ℝ normal).toLinearMap := by
    intro c
    refine ⟨c • normal, ?_⟩
    change inner ℝ normal (c • normal) = c
    rw [inner_smul_right, hunit, mul_one]
  have hdimension := (innerSL ℝ normal).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurjective, finrank_top] at hdimension
  rw [normalProjection_range hunit]
  norm_num at hdimension ⊢
  omega

def tangentialOperatorTrace (operator : V →L[ℝ] V) (normal : V) : ℝ :=
  LinearMap.trace ℝ V (operator.comp (normalProjection normal)).toLinearMap

theorem tangentialOperatorTrace_eq (operator : V →L[ℝ] V) (normal : V) :
    tangentialOperatorTrace operator normal =
      LinearMap.trace ℝ V operator.toLinearMap - inner ℝ normal (operator normal) := by
  have hcomp : operator.comp (normalProjection normal) =
      operator - rankOne ℝ (operator normal) normal := by
    ext vector
    simp [normalProjection_apply, map_sub, map_smul]
  unfold tangentialOperatorTrace
  rw [hcomp]
  change LinearMap.trace ℝ V (operator.toLinearMap - (rankOne ℝ (operator normal) normal).toLinearMap) = _
  rw [map_sub, InnerProductSpace.trace_rankOne]

def tangentialTensorTrace (tensor : V →L[ℝ] V →L[ℝ] ℝ) (normal : V) : ℝ :=
  tangentialOperatorTrace (raiseIndex tensor) normal

theorem tangentialTensorTrace_eq (tensor : V →L[ℝ] V →L[ℝ] ℝ) (normal : V) :
    tangentialTensorTrace tensor normal = trace tensor - tensor normal normal := by
  rw [tangentialTensorTrace, tangentialOperatorTrace_eq, real_inner_comm, raiseIndex_inner]
  rfl

omit [FiniteDimensional ℝ V] in
theorem tangentialOperatorTrace_neg_normal (operator : V →L[ℝ] V) (normal : V) :
    tangentialOperatorTrace operator (-normal) = tangentialOperatorTrace operator normal := by
  simp only [tangentialOperatorTrace, normalProjection_neg]

omit [FiniteDimensional ℝ V] in
theorem tangentialOperatorTrace_neg_operator (operator : V →L[ℝ] V) (normal : V) :
    tangentialOperatorTrace (-operator) normal = -tangentialOperatorTrace operator normal := by
  have hcomp : (-operator).comp (normalProjection normal) =
      -(operator.comp (normalProjection normal)) := by
    ext vector
    rfl
  unfold tangentialOperatorTrace
  rw [hcomp]
  exact (LinearMap.trace ℝ V).map_neg _

theorem tangentialTensorTrace_neg_normal (tensor : V →L[ℝ] V →L[ℝ] ℝ) (normal : V) :
    tangentialTensorTrace tensor (-normal) = tangentialTensorTrace tensor normal :=
  tangentialOperatorTrace_neg_normal (raiseIndex tensor) normal

theorem tangentialTensorTrace_neg (tensor : V →L[ℝ] V →L[ℝ] ℝ) (normal : V) :
    tangentialTensorTrace (-tensor) normal = -tangentialTensorTrace tensor normal := by
  have htrace : trace (-tensor) = -trace tensor := (traceMap : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ).map_neg tensor
  rw [tangentialTensorTrace_eq, tangentialTensorTrace_eq, htrace]
  simp only [neg_apply]
  ring

theorem tangentialOperatorTrace_adapted_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (operator : V →L[ℝ] V) (basis : OrthonormalBasis ι ℝ V) (normalIndex : ι) :
    tangentialOperatorTrace operator (basis normalIndex) =
      ∑ i ∈ Finset.univ.erase normalIndex, inner ℝ (basis i) (operator (basis i)) := by
  rw [tangentialOperatorTrace_eq, LinearMap.trace_eq_sum_inner _ basis]
  have hsum := Finset.sum_erase_add (s := Finset.univ)
    (fun i => inner ℝ (basis i) (operator (basis i))) (Finset.mem_univ normalIndex)
  exact (eq_sub_iff_add_eq.mpr hsum).symm

theorem tangentialTensorTrace_adapted_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) (basis : OrthonormalBasis ι ℝ V) (normalIndex : ι) :
    tangentialTensorTrace tensor (basis normalIndex) =
      ∑ i ∈ Finset.univ.erase normalIndex, tensor (basis i) (basis i) := by
  rw [tangentialTensorTrace_eq, trace_eq_sum tensor basis]
  have hsum := Finset.sum_erase_add (s := Finset.univ)
    (fun i => tensor (basis i) (basis i)) (Finset.mem_univ normalIndex)
  linarith

end

end JSPPenrose.MetricContraction
