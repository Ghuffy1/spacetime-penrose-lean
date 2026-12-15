import JSPPenrose.DeformationCurrent

/-! Contraction with trace reversal gives the momentum terms in the curvature identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {g T K : TensorField} {l f t F : SpatialPoint → ℝ} {x : SpatialPoint}

theorem Patch.reverse_regular (a : Patch g l f t x) (hT : ContDiffAt ℝ 1 T x) :
    ContDiffAt ℝ 1 (traceReverse g T) x := by
  have hi := contDiffAt_tensor_inverse_order 1 a.g₁ a.positive.det_pos.ne'
  have htr : ContDiffAt ℝ 1 (tensorTrace g T) x := by
    unfold tensorTrace
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hi i) j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hT i) j)
  exact hT.sub (htr.smul a.g₁)

theorem Patch.reverse_diff (a : Patch g l f t x) (hT : ContDiffAt ℝ 1 T x) :
    D1 (current g (traceReverse g T) l f t) x := a.current_diff (a.reverse_regular hT)

theorem Patch.momentum_term (a : Patch g l f t x) (hT : ContDiffAt ℝ 1 T x)
    (s : SpatialPoint → CartesianPoint) :
    action g (traceReverse g T) s x = momentum g T s x := by
  unfold action momentum
  simp_rw [tensorDivergence_traceReverse g T a.g₁ hT a.positive a.symm]

theorem Patch.reverse_div (a : Patch g l f t x) (hT : ContDiffAt ℝ 1 T x)
    (hs : (T x).IsSymm) :
    div (current g (traceReverse g T) l f t) x = charge g l f t x *
      (momentum g T (slope g l f) x -
        pairing (g x) (traceReverse g T x) (auxiliaryTensor g l f x) +
          2 * mixed g (traceReverse g T) (slope g l f) t x) := by
  have hs' : (traceReverse g T x).IsSymm := hs.sub (a.positive.isHermitian.isSymm.smul _)
  rw [a.current_div (a.reverse_regular hT) hs',a.momentum_term hT]

theorem Patch.aux_div (a : Patch g l f t x) :
    let A := auxiliaryTensor g l f
    div (current g (traceReverse g A) l f t) x = charge g l f t x *
      (momentum g A (slope g l f) x - defect (g x) (A x) +
        2 * mixed g (traceReverse g A) (slope g l f) t x) := by
  intro A
  have h : pairing (g x) (traceReverse g A x) (A x) = defect (g x) (A x) :=
    traceReverse_pairing g A a.positive
  rw [a.reverse_div a.aux a.aux_symm,h]

end JSPPenrose.Deformation
