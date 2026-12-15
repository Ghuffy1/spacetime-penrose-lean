module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.EllipticCoordinateOperator
public import JSPPenrose.NeumannReflection

/-! Continuous positive coefficient data on a compact upper ball supply
the numerical bounds required by the weak continuity theorem. -/

@[expose] public section

namespace JSPPenrose

noncomputable section
set_option maxHeartbeats 1400000

open Filter Metric Set NeumannReflection
open scoped Topology RealInnerProductSpace

theorem exists_compact_upper_coefficient_bounds
    (normal : SpatialIndex) (radius : ℝ) (hradius : 0 ≤ radius)
    (matrix : TensorField) (drift : SpatialPoint → SpatialPoint) (source : SpatialPoint → ℝ)
    (hmatrix : ContinuousOn matrix (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal))
    (hdrift : ContinuousOn drift (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal))
    (hsource : ContinuousOn source (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal))
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
      (matrix point).PosDef) :
    ∃ ellipticity > (0 : ℝ), ∃ matrixBound ≥ (0 : ℝ),
      ∃ driftBound ≥ (0 : ℝ), ∃ sourceBound ≥ (0 : ℝ),
        ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
          ‖Elliptic.matrixCLM (matrix point)‖ ≤ matrixBound ∧
          (∀ vector, ellipticity * ‖vector‖ ^ 2 ≤
            inner ℝ (Elliptic.matrixCLM (matrix point) vector) vector) ∧
          ‖drift point‖ ≤ driftBound ∧ |source point| ≤ sourceBound := by
  let compact := closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal
  have hcompact : IsCompact compact :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hnonempty : compact.Nonempty := ⟨0, mem_closedBall_self hradius, by simp [closedUpperHalfSpace]⟩
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hcontinuous := hlinear.comp_continuousOn hmatrix
  obtain ⟨ellipticity, hellipticity, huniform⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (fun point => Elliptic.matrixCLM (matrix point)) compact hcompact hnonempty hcontinuous
    (fun point hp => Matrix.isSymmetric_toEuclideanLin_iff.mpr (hpositive point hp).isHermitian)
    (by
      intro point hp vector hv
      rw [real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
      apply (hpositive point hp).dotProduct_mulVec_pos
      intro hzero
      apply hv
      ext index
      exact congrFun hzero index)
  obtain ⟨matrixBound, hmatrixBound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  obtain ⟨driftBound, hdriftBound⟩ := hcompact.exists_bound_of_continuousOn hdrift
  obtain ⟨sourceBound, hsourceBound⟩ := hcompact.exists_bound_of_continuousOn hsource
  refine ⟨ellipticity, hellipticity, max 0 matrixBound, le_max_left _ _,
    max 0 driftBound, le_max_left _ _, max 0 sourceBound, le_max_left _ _, ?_⟩
  intro point hp
  exact ⟨(hmatrixBound point hp).trans (le_max_right _ _), huniform.coercive point hp,
    (hdriftBound point hp).trans (le_max_right _ _),
    by simpa only [Real.norm_eq_abs] using (hsourceBound point hp).trans (le_max_right _ _)⟩

end

end JSPPenrose
