module

public import JSPPenrose.LevelSetMeanCurvature

/-!
Ordering a quadratic form on the orthogonal tangent plane orders its
tangential trace. The identity follows from the full orthonormal basis
and the orthogonal projection onto that plane.
-/

@[expose] public section

namespace JSPPenrose.MetricContraction

noncomputable section

open scoped BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem tangentialTensorTrace_eq_sum_projection
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) (normal : V)
    (hunit : inner ℝ normal normal = 1)
    {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ V) :
    tangentialTensorTrace tensor normal =
      ∑ index, tensor (normalProjection normal (basis index))
        (normalProjection normal (basis index)) := by
  have hrepr : (∑ index, inner ℝ normal (basis index) • basis index) = normal := by
    simpa only [real_inner_comm] using basis.sum_repr' normal
  have hfirst : (∑ index, inner ℝ normal (basis index) * tensor normal (basis index)) =
      tensor normal normal := by
    have h := congrArg (tensor normal) hrepr
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  have hsecond : (∑ index, inner ℝ normal (basis index) * tensor (basis index) normal) =
      tensor normal normal := by
    have h := congrArg (fun vector => tensor vector normal) hrepr
    simpa only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul] using h
  have hsquare : (∑ index, (inner ℝ normal (basis index)) ^ 2) = 1 := by
    simpa only [← real_inner_self_eq_norm_sq, hunit] using basis.sum_sq_inner_left normal
  rw [tangentialTensorTrace_eq, trace_eq_sum tensor basis]
  simp only [normalProjection_apply, map_sub, ContinuousLinearMap.sub_apply,
    map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hsum : (∑ index,
      (tensor (basis index) (basis index) -
        inner ℝ normal (basis index) * tensor normal (basis index) -
        inner ℝ normal (basis index) * tensor (basis index) normal +
        (inner ℝ normal (basis index)) ^ 2 * tensor normal normal)) =
      (∑ index, tensor (basis index) (basis index)) - tensor normal normal := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hfirst, hsecond,
      ← Finset.sum_mul, hsquare, one_mul]
    ring
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro index _
  ring

theorem tangentialTensorTrace_le_of_quadratic_le
    (first second : V →L[ℝ] V →L[ℝ] ℝ) (normal : V)
    (hunit : inner ℝ normal normal = 1)
    (hle : ∀ vector : V, inner ℝ normal vector = 0 →
      first vector vector ≤ second vector vector) :
    tangentialTensorTrace first normal ≤ tangentialTensorTrace second normal := by
  let basis := stdOrthonormalBasis ℝ V
  rw [tangentialTensorTrace_eq_sum_projection first normal hunit basis,
    tangentialTensorTrace_eq_sum_projection second normal hunit basis]
  apply Finset.sum_le_sum
  intro index _
  exact hle _ (inner_normalProjection hunit _)

theorem tangentialTensorTrace_smul (scalar : ℝ) (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (normal : V) :
    tangentialTensorTrace (scalar • tensor) normal = scalar * tangentialTensorTrace tensor normal := by
  simp only [tangentialTensorTrace_eq, trace_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

end

end JSPPenrose.MetricContraction
