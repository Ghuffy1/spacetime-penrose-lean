import JSPPenrose.ProfileAlgebra

/-! The isotropic Schwarzschild coefficients and the fields of the boosted plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable (b : Boost)

def staticFactor (s : ℝ) := (1+s)^4

def staticLapse (s : ℝ) := (1-s)/(1+s)

def metricSlope (s : ℝ) := 4 + 6*s + 4*s^2 + s^3

def tiltSlope (s : ℝ) := metricSlope s + 4/(1+s)^2

theorem staticFactor_eq (s : ℝ) : staticFactor s = 1 + s * metricSlope s := by
  unfold staticFactor metricSlope
  ring

theorem tilt_eq {s : ℝ} (hs : 0 ≤ s) :
    staticFactor s - staticLapse s ^ 2 = s * tiltSlope s := by
  rw [staticFactor_eq,staticLapse,tiltSlope]
  field_simp
  ring

def Boost.redshift (b : Boost) (s : ℝ) :=
  b.γ ^ 2 - staticLapse s ^ 2 / staticFactor s * ‖b.p‖^2

def Boost.normalScale (b : Boost) (s : ℝ) :=
  b.γ * staticLapse s / Real.sqrt (b.redshift s)

def Boost.scale (b : Boost) (x : E) := b.m / 2 * (b.radius x)⁻¹

def Boost.planeMetric (b : Boost) : TensorField := fun x => Matrix.of fun i j =>
  staticFactor (b.scale x) * (1:CovariantTensor) i j +
    (staticFactor (b.scale x) - staticLapse (b.scale x) ^ 2) * b.p i * b.p j

def Boost.scaledMetric (b : Boost) (t : ℝ) : TensorField := fun x => Matrix.of fun i j =>
  b.scale x * (metricSlope (t*b.scale x) * (1:CovariantTensor) i j +
    tiltSlope (t*b.scale x) * b.p i * b.p j)

def Boost.planeTerms (b : Boost) (s : ℝ) (x : E) (i j : I) : ℝ :=
  ((1-s^2)⁻¹ + (1+s)⁻¹) * (b.p i*b.axis j x + b.p j*b.axis i x) -
  ((1+s)⁻¹ * (1:CovariantTensor) i j +
    ((1+s)⁻¹ + staticLapse s/(1+s)^6) * b.p i * b.p j) * b.time x

def Boost.planeK (b : Boost) : TensorField := fun x => Matrix.of fun i j =>
  b.m * b.normalScale (b.scale x) * (b.radius x)⁻¹ ^ 3 *
    b.planeTerms (b.scale x) x i j

def Boost.scaledK (b : Boost) (t : ℝ) : TensorField := fun x => Matrix.of fun i j =>
  b.m * b.normalScale (t*b.scale x) * (b.radius x)⁻¹ ^ 3 *
    b.planeTerms (t*b.scale x) x i j

theorem Boost.redshift_zero : b.redshift 0 = 1 := by
  simp [redshift,staticLapse,staticFactor,b.shell]

theorem Boost.normal_zero : b.normalScale 0 = b.γ := by
  simp [normalScale,b.redshift_zero,staticLapse]

theorem Boost.scale_nonneg (x : E) : 0 ≤ b.scale x :=
  mul_nonneg (by linarith [b.positive]) (inv_nonneg.mpr (norm_nonneg _))

theorem Boost.radius_pos {x : E} (hx : x ≠ 0) : 0 < b.radius x :=
  (norm_pos_iff.mpr hx).trans_le (b.expands _)

theorem Boost.scale_pos {x : E} (hx : x ≠ 0) : 0 < b.scale x :=
  mul_pos (half_pos b.positive) (inv_pos.mpr (b.radius_pos hx))

theorem Boost.radius_smooth {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ b.radius x :=
  b.spatial.contDiff.contDiffAt.norm ℝ (norm_pos_iff.mp (b.radius_pos hx))

theorem Boost.scale_smooth {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ b.scale x :=
  contDiffAt_const.mul ((b.radius_smooth hx).inv (b.radius_pos hx).ne')

end JSPPenrose.RestCorrection
