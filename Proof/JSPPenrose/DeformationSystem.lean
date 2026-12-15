import JSPPenrose.DeformationIdentity
import JSPPenrose.ExhaustionPhysicalCurvature

/-! A common set of chart functions for the geometric identity and the finite-jet second equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

structure System where
  g : TensorField
  K : TensorField
  f : SpatialPoint → ℝ
  z : SpatialPoint → ℝ
  t : SpatialPoint → ℝ
  n : ℝ
  hn : 0 < n
  τ : ℝ

variable (S : System)

def System.l : SpatialPoint → ℝ := profileLapse S.n ∘ S.t
def System.p (x : SpatialPoint) := profileSlope S.n (S.t x)
def System.F (x : SpatialPoint) := S.τ * S.f x
def System.s := slope S.g S.l S.f
def System.A := auxiliaryTensor S.g S.l S.f
def System.B : TensorField := S.K - S.A
def System.G := metric S.g S.l S.f
def System.physical := rescale S.G S.t
def System.jet (x : SpatialPoint) : FixedProfileJet.Input :=
  (S.z x,differential S.z x,differential S.f x,coordinateHessian S.g S.f x)
def System.inv (x : SpatialPoint) := (S.g x)⁻¹
def System.b (x : SpatialPoint) := FixedProfileJet.fluxWeight (S.inv x) S.n S.hn (S.jet x)
def System.r (x : SpatialPoint) := FixedProfileJet.response (S.inv x) S.n S.hn (S.jet x)
def System.c (x : SpatialPoint) := FixedProfileJet.correction (S.inv x) S.n S.hn (S.jet x)
def System.sum (x : SpatialPoint) := FixedProfileJet.sumTensor (S.inv x) (S.K x) S.n S.hn (S.jet x)
def System.v (x : SpatialPoint) := S.b x • differential S.f x
def System.D (x : SpatialPoint) := denominator S.g S.l S.f x
def System.Q (x : SpatialPoint) := FixedProfileJet.quadratic (S.inv x) (S.K x) S.n S.hn (S.jet x)
def System.u (x : SpatialPoint) := FixedProfileJet.conformalWeight (S.inv x) S.n S.hn (S.jet x)
def System.flux := totalFlux S.g S.K S.l S.f S.t S.F

structure System.Matches (x : SpatialPoint) : Prop where
  patch : Patch S.g S.l S.f S.t x
  smooth : ContDiffAt ℝ 1 S.K x
  symmetric : (S.K x).IsSymm
  height : FixedProfileJet.height (S.inv x) S.n S.hn (S.jet x) = S.t x
  covector : FixedProfileJet.heightCovector (S.inv x) S.n S.hn (S.jet x) = differential S.t x
  trace : FixedProfileJet.traceValue (S.inv x) (S.K x) S.n S.hn (S.jet x) = S.F x

variable {S} {x : SpatialPoint}

theorem System.Matches.first_diff (h : S.Matches x) : DifferentiableAt ℝ S.F x :=
  (h.patch.f₂.differentiableAt (by norm_num)).const_mul _

theorem System.Matches.flux_diff (h : S.Matches x) : D1 S.flux x :=
  h.patch.total_diff h.smooth h.first_diff

theorem System.Matches.slope_sq (h : S.Matches x) :
    FixedProfileJet.slopeNormSq (S.inv x) (S.jet x) = gradientPairing S.g S.f S.f x :=
  max_eq_right (coordinateSquaredSlope_nonneg S.g S.f h.patch.positive)

theorem System.Matches.denominator_eq (h : S.Matches x) :
    FixedProfileJet.denominator (S.inv x) S.n S.hn (S.jet x) = S.D x := by
  unfold FixedProfileJet.denominator
  rw [h.height,h.slope_sq]
  rfl

theorem System.Matches.flux_weight (h : S.Matches x) : S.b x = S.l x / weight S.g S.l S.f x := by
  unfold System.b FixedProfileJet.fluxWeight
  rw [h.height,h.denominator_eq]
  rfl

theorem System.Matches.slope_eq (h : S.Matches x) :
    FixedProfileJet.slopeVector (S.inv x) S.n S.hn (S.jet x) = S.s x := by
  change S.b x • coordinateGradient S.g S.f x = _
  rw [h.flux_weight]
  rfl

theorem System.Matches.raised (h : S.Matches x) : S.inv x *ᵥ S.v x = S.s x := by
  unfold System.v
  rw [Matrix.mulVec_smul]
  exact h.slope_eq

theorem System.Matches.lowered (h : S.Matches x) : S.g x *ᵥ S.s x = S.v x := by
  rw [← h.raised]
  exact lower_inverse h.patch.positive _

theorem System.Matches.weight_eq (h : S.Matches x) :
    S.u x = factor S.t x * lapseWeight S.g S.l S.f x := by
  unfold System.u FixedProfileJet.conformalWeight
  rw [h.height,h.denominator_eq,mul_assoc]
  rfl

theorem System.Matches.charge_eq (h : S.Matches x) :
    charge S.g S.l S.f S.t x = density S.g x * S.u x := by
  rw [h.weight_eq,← mul_assoc]
  rfl

theorem System.Matches.charge_pos (h : S.Matches x) : 0 < density S.g x * S.u x := by
  rw [← h.charge_eq]
  exact h.patch.charge_pos (profileLapse_pos _ _)

end JSPPenrose.Deformation
