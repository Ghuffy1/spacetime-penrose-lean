import JSPPenrose.ShiftEnergyBase

/-! Power decay for the squared norm of each difference quotient, uniform over all sufficiently small translations and all interior centers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise


variable {p : SpatialPoint} {R ell mb sp S P : ℝ}
    {u : SpatialPoint → ℝ} {J : SpatialPoint → SpatialPoint → SpatialPoint}

def SlopeTangentAt (u : SpatialPoint → ℝ) (J : SpatialPoint → SpatialPoint → SpatialPoint)
    (c : SpatialPoint) (r l m δ : ℝ) : Prop :=
  ∃ matrix : CovariantTensor,
    (∀ i j, |matrix i j| ≤ m) ∧
    (∀ v : SpatialPoint, l * ‖v‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix v) v) ∧
    ‖Elliptic.matrixCLM matrix‖ ≤ m ∧
    (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧
    ∀ x ∈ ball c r, ∀ y ∈ ball c r,
      ‖J y (gradient u y) - J y (gradient u x) -
        Elliptic.matrixCLM matrix (gradient u y - gradient u x)‖ ≤ δ * ‖gradient u y - gradient u x‖

theorem chart_near_center {x c : SpatialPoint} {a b : ℝ}
    (hc : c ∈ ball p a) (hx : x ∈ ball c b) : x ∈ ball p (a+b) := by
  rw [mem_ball]
  refine (dist_triangle _ c _).trans_lt ?_
  linarith only [mem_ball.mp hx,mem_ball.mp hc]

theorem ChartFluxEquation.shift_energy_morrey (hr : 0 < R) (hl : 0 < ell) (hm : ell ≤ mb)
    (hs : 0 ≤ sp) (hf : 0 ≤ S) (hg : 0 ≤ P)
    (l m : ℝ) (hl' : 0 < l) (hm' : 0 ≤ m) :
    ∃ δ > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ R/8 → a ≤ 1 →
      ∃ L > (0:ℝ), ∀ u J, ChartFluxEquation p R ell mb sp S P u J →
      ∀ c ∈ ball p (R/8), SlopeTangentAt u J c (2*a) l m δ →
      ∀ (i : SpatialIndex) (t : ℝ), t ≠ 0 → |t| ≤ a →
      ∀ r ∈ Ioc (0:ℝ) a, (∫ x in ball c r, ‖shiftSlope u i t x‖^2) ≤ L * r^(5/2:ℝ) := by
  obtain ⟨δ,hd,shrink⟩ := frozen_energy_morrey l m hl' hm'
  obtain ⟨B,hB,base⟩ := ChartFluxEquation.shift_energy_base (p := p) hr hl hm hs hf hg
  refine ⟨δ,hd,?_⟩
  intro a ha hra ha1
  obtain ⟨L,hL,morrey⟩ := shrink a B (sp*P + S) ha ha1 hB (by positivity)
  refine ⟨L,hL,?_⟩
  intro u J E c hc ht i t ht0 ht'
  obtain ⟨M,hM,coer,op,symm,small⟩ := ht
  have sub : ball c a ⊆ closedBall p (R/3) := fun x hx =>
    ball_subset_closedBall ((ball_subset_ball (by linarith : R/8 + a ≤ R/3))
      (chart_near_center hc hx))
  apply morrey M hM coer op symm c (shiftSlope u i t)
    (base u J E i t ht0 (by linarith) _ sub)
  intro r zr
  let : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have inside (x : SpatialPoint) (hx : x ∈ ball c r) : x + hshift i t ∈ ball c (2*a) :=
    shift_mem_ball hx i (by linarith only [ht',zr.2])
  have inside' (x : SpatialPoint) (hx : x ∈ ball c r) : x + hshift i t ∈ ball p R :=
    (ball_subset_ball (by linarith : R/8 + 2*a ≤ R)) (chart_near_center hc (inside x hx))
  obtain ⟨X⟩ := E.shift hl hm hs hf hg (ball c r) isOpen_ball
    ((ball_subset_ball zr.2).trans (sub.trans (closedBall_subset_ball (by linarith)))) i t ht0 inside'
  exact X.frozen isOpen_ball.measurableSet _ _ (fun x hx => small x
    ((ball_subset_ball (by linarith only [ha,zr.2] : r ≤ 2*a)) hx) _ (inside x hx))

end JSPPenrose.CompactFlatHessian
