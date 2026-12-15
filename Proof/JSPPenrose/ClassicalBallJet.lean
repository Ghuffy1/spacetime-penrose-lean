import JSPPenrose.WeakHessianEnergyContinuity
import JSPPenrose.ResponseChartSource
import JSPPenrose.CoordinateWeakSourceH1

/-! The actual first and second coordinate derivatives give the weak derivatives on a ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open EllipticPdes EllipticPdes.Embedding

theorem weak_classical_first_on_ball {p : SpatialPoint} {R : ℝ}
    {u : SpatialPoint → ℝ} (hu : ContDiffOn ℝ 1 u (ball p R)) :
    HasWeakFDerivOn ⟨ball p R, isOpen_ball⟩ u
      (gradCLM (fun i x => gradient u x i)) volume := by
  have eq : gradCLM (fun i x => gradient u x i) = fderiv ℝ u := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [gradCLM_apply]
    have hv : (WithLp.toLp 2 (fun i => gradient u x i) : SpatialPoint) = gradient u x := by
      ext i
      rfl
    rw [hv]
    exact inner_gradient_left
  rw [eq]
  exact hasWeakFDerivOn_fderiv hu

theorem classical_first_at {x : SpatialPoint} {u : SpatialPoint → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (i : SpatialIndex) : ContDiffAt ℝ 1 (partialD i u) x :=
  (hu.fderiv_right (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single i (1 : ℝ)))

theorem classical_second_continuous {x : SpatialPoint} {u : SpatialPoint → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (i j : SpatialIndex) :
    ContinuousAt (classicalSecond u i j) x :=
  ((classical_first_at hu i).continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const (y := EuclideanSpace.single j (1:ℝ)))

theorem weak_classical_second_on_ball {p : SpatialPoint} {R : ℝ}
    {u : SpatialPoint → ℝ} (hu : ∀ x ∈ ball p R, ContDiffAt ℝ 2 u x) (i : SpatialIndex) :
    HasWeakFDerivOn ⟨ball p R, isOpen_ball⟩ (fun x => gradient u x i)
      (gradCLM (classicalSecond u i)) volume := by
  have h : ContDiffOn ℝ 1 (partialD i u) (ball p R) :=
    fun x hx => (classical_first_at (hu x hx) i).contDiffWithinAt
  simpa only [gradient_coordinate_apply, classicalSecond] using! weak_classical_first_on_ball h

end JSPPenrose.CompactFlatHessian
