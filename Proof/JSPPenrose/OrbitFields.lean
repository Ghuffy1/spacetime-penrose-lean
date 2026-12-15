import JSPPenrose.TwistIntrinsic

/-! Scaled shift, force and orbit lapse on a timelike stationary region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


structure Timelike (R : Potentials d) : Prop where
  positive : ∀ x, 0 < R.u x
  timelike : ∀ x, 0 < R.N x
  twist : ∀ x, Vanishes R x
  balance : ∀ x, d.vectorDivergence (electric R) x = 0
  trace : ∀ x, d.vectorDivergence R.Y x = -(R.u x * tau d x)
  second : ∀ x (v w : SpatialTangent x),
    d.hessianTensor R.u x v w + d.secondFundamentalDerivative x (R.Y x) v w +
      d.secondFundamentalForm x (d.connection R.Y x v) w +
      d.secondFundamentalForm x v (d.connection R.Y x w) =
    R.u x * (d.ricciValue x v w + tau d x * d.secondFundamentalForm x v w -
      2 * d.secondFundamentalForm x (shape d x v) w)

variable (R : Potentials d)
def T : SpatialVectorField X := fun x => (R.u x)⁻¹ • R.Y x
def F : SpatialVectorField X := fun x => (R.u x)⁻¹ • electric R x
def L (x : X) := Real.sqrt (R.N x)
def scale (x : X) := R.u x ^ 2 / R.N x
def a (x : X) := d.metric.inner x (T R x)
def b (x : X) := d.metric.inner x (F R x)
def c (x : X) := (R.u x)⁻¹ • δ R.u x
def j (x : X) := b R x (T R x)
def f (x : X) := b R x + (scale R x * j R x) • a R x
variable {R}

variable (H : Timelike R)
include H

lemma L_pos (x : X) : 0 < L R x := Real.sqrt_pos.mpr (H.timelike x)
lemma L_sq (x : X) : L R x ^ 2 = R.N x := Real.sq_sqrt (H.timelike x).le
lemma scale_pos (x : X) : 0 < scale R x := div_pos (sq_pos_of_pos (H.positive x)) (H.timelike x)

lemma L_reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (L R) := by
  intro x
  have hs : ContDiffAt ℝ ∞ Real.sqrt (R.N x) := Real.contDiffAt_sqrt (H.timelike x).ne'
  exact hs.comp_contMDiffAt (R.regular x)

lemma scale_reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (scale R) :=
  fun x => by
    unfold scale
    simp only [div_eq_mul_inv]
    exact ((R.lapse x).pow 2).mul ((R.regular x).inv₀ (H.timelike x).ne')

lemma T_reg : Regular (T R) :=
  fun x => ((R.lapse x).inv₀ (H.positive x).ne').smul_section (R.shift x)

lemma F_reg : Regular (F R) :=
  fun x => ((R.lapse x).inv₀ (H.positive x).ne').smul_section (electric_reg R x)

lemma shift (x : X) : R.Y x = R.u x • T R x := by
  rw [T,smul_inv_smul₀ (H.positive x).ne']

lemma force (x : X) : electric R x = R.u x • F R x := by
  rw [F,smul_inv_smul₀ (H.positive x).ne']

lemma length (x : X) : scale R x * (1 - a R x (T R x)) = 1 := by
  have h := (H.timelike x).ne'
  rw [scale,div_mul_eq_mul_div,div_eq_iff h,one_mul,Potentials.N,shift H,a,
    map_smul (d.metric.inner x),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma dual (v : SpatialTangent x) :
    c R x v = b R x v - d.secondFundamentalForm x (T R x) v := by
  have he := electric_pair R v
  rw [force H,map_smul,smul_apply,smul_eq_mul,Potentials.force,shift H,
    map_smul,smul_apply,smul_eq_mul] at he
  rw [c,b,smul_apply,smul_eq_mul,inv_mul_eq_div,div_eq_iff (H.positive x).ne']
  linarith only [he]

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
