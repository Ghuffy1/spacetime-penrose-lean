import JSPPenrose.AMOuterResidualLocal

/-! Pointwise slope and curvature identities for admissible inverse graphs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Inverse
variable {f g : Field} {x p z y : SpatialPoint} {L : Plane} {a b r R C : ℝ}
    {U : Set SpatialPoint}

abbrev Graph (L : Plane) (f : Field) (x : SpatialPoint) (U : Set SpatialPoint) (g : Field) :=
  Continuation.Branch (admissible L f x) U g

def place (x : SpatialPoint) (L : Plane) (g : Field) (p : SpatialPoint) :=
  affineMap x 1 L (p,g p)

structure At (L : Plane) (f : Field) (x : SpatialPoint) (g : Field) (p : SpatialPoint) : Prop where
  reg : Germ g p
  holds : ∀ᶠ z in 𝓝 p, admissible L f x z (g z)

theorem at_of_open (h : Graph L f x U g) (hu : IsOpen U) (hp : p ∈ U) : At L f x g p :=
  ⟨(h p hp).1,(hu.eventually_mem hp).mono fun z hz => (h z hz).2⟩

theorem At.base (h : At L f x g p) : good L f (place x L g p) :=
  h.holds.self_of_nhds.1

theorem At.graph (h : At L f x g p) :
    OnGraph f (fun _ => x) (fun _ => 1) (fun _ => L) (fun _ => g) 0 p := by
  refine ⟨one_ne_zero,h.reg,h.base.1,?_⟩
  filter_upwards [h.holds] with z hz
  change f (affineMap x 1 L (z,g z)) = f x - 1 * (line L.v z + L.a * g z)
  have he := hz.2
  unfold residual at he
  linarith

theorem At.slope (h : At L f x g p) :
    graphSlope L (grad g p) (grad f (place x L g p)) := h.graph.slope

theorem At.inverse (h : At L f x g p) :
    num L (grad g p) * denom L (grad f (place x L g p)) = 1 := h.slope.inverse

theorem At.num_pos (h : At L f x g p) : 0 < num L (grad g p) :=
  pos_of_mul_pos_left (lt_of_lt_of_eq zero_lt_one h.inverse.symm) h.base.2.1.le

theorem At.factor (h : At L f x g p) :
    Wsq eye (grad g p) * denom L (grad f (place x L g p)) ^ 2 =
      Wsq eye (grad f (place x L g p)) := by
  rw [Wsq_eye,← ambient_eye L,h.slope.length]
  rw [mul_right_comm,← mul_pow,h.inverse,one_pow,one_mul]

theorem At.slope_bound (h : At L f x g p) : Wsq eye (grad g p) < 16 :=
  (mul_lt_mul_iff_left₀ (sq_pos_of_pos h.base.2.1)).mp (h.factor.trans_lt h.base.2.2)

theorem At.curvature (h : At L f x g p) :
    origCurv g p = origCurv f (place x L g p) := by
  have hc := h.graph.curv_value h.num_pos
  have he : (fun i j => tangent (fun _ => g) i j 0 p) = graphInv eye (grad g p) := by
    rw [tangent_equality L]
    ext i j
    simp only [ginv_eye,graphInv,mv_eye,Wsq_eye,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ot]
  change (1 + d₁ (grad g p) (grad g p))⁻¹ *
    squareTrace (fun i j => tangent (fun _ => g) i j 0 p) (hess g p) =
      (1:ℝ)^2 * origCurv f (place x L g p) at hc
  rw [he,one_pow,one_mul,← Wsq_eye] at hc
  exact hc

theorem At.derivative (h : At L f x g p) : ‖fderiv ℝ g p‖ ≤ 4 := by
  have hs := h.slope_bound
  rw [Wsq_eye] at hs
  exact deriv_bound (by norm_num) (by linarith)

end Inverse

end JSPPenrose.AMOuter.Curvature
