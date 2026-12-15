import JSPPenrose.DeformedCovectorFlux
import JSPPenrose.DeformedHeightFlux
import JSPPenrose.DeformationPairing

/-! The regularity and intrinsic tensor contractions used in the local scalar identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

structure Patch (g : TensorField) (l f t : SpatialPoint → ℝ) (x : SpatialPoint) : Prop where
  pos : ∀ᶠ y in 𝓝 x, (g y).PosDef
  symm : ∀ i j, (fun y => g y i j) = (fun y => g y j i)
  base : ContDiffAt ℝ 2 g x
  lapse : ContDiffAt ℝ 2 l x
  field : ContDiffAt ℝ 3 f x
  height : ContDiffAt ℝ 2 t x

def slope (g : TensorField) (l f : SpatialPoint → ℝ) (x : SpatialPoint) : CartesianPoint :=
  (l x / weight g l f x) • coordinateGradient g f x

def along (s : SpatialPoint → CartesianPoint) (F : SpatialPoint → ℝ) (x : SpatialPoint) :=
  ∑ i, partialDerivative i F x * s x i

def mixed (g T : TensorField) (s : SpatialPoint → CartesianPoint)
    (t : SpatialPoint → ℝ) (x : SpatialPoint) :=
  ∑ i, ∑ j, T x i j * s x i * coordinateGradient g t x j

def action (g T : TensorField) (s : SpatialPoint → CartesianPoint) (x : SpatialPoint) :=
  ∑ i, tensorDivergence g T x i * s x i

def momentum (g K : TensorField) (s : SpatialPoint → CartesianPoint) (x : SpatialPoint) :=
  ∑ i, momentumDensity g K x i * s x i

def charge (g : TensorField) (l f t : SpatialPoint → ℝ) (x : SpatialPoint) :=
  density g x * factor t x * lapseWeight g l f x

def current (g T : TensorField) (l f t : SpatialPoint → ℝ) (x : SpatialPoint) :=
  factor t x • covectorFlux g (tensorVectorCovector T (shiftVector g l f)) x

variable {g T : TensorField} {l f t : SpatialPoint → ℝ} {x : SpatialPoint}

theorem Patch.positive (a : Patch g l f t x) : (g x).PosDef := a.pos.self_of_nhds

theorem Patch.g₁ (a : Patch g l f t x) : ContDiffAt ℝ 1 g x := a.base.of_le (by norm_num)

theorem Patch.l₁ (a : Patch g l f t x) : ContDiffAt ℝ 1 l x := a.lapse.of_le (by norm_num)

theorem Patch.f₂ (a : Patch g l f t x) : ContDiffAt ℝ 2 f x := a.field.of_le (by norm_num)

theorem Patch.t₁ (a : Patch g l f t x) : ContDiffAt ℝ 1 t x := a.height.of_le (by norm_num)

theorem Patch.graph (a : Patch g l f t x) : ContDiffAt ℝ 2 (metric g l f) x :=
  metric_contDiffAt_order 2 g l f a.base a.lapse a.field

theorem Patch.aux (a : Patch g l f t x) : ContDiffAt ℝ 1 (auxiliaryTensor g l f) x :=
  auxiliaryTensor_contDiffAt_one g l f a.positive a.base a.lapse a.field

theorem Patch.aux_symm (a : Patch g l f t x) : (auxiliaryTensor g l f x).IsSymm :=
  Matrix.IsSymm.ext fun i j => auxiliaryTensor_symmetric g l f a.symm a.f₂ j i

theorem Patch.charge_pos (a : Patch g l f t x) (hl : 0 < l x) : 0 < charge g l f t x :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr a.positive.det_pos) (Real.exp_pos _))
    (mul_pos hl (weight_pos g l f a.positive))

theorem Patch.shift (a : Patch g l f t x) :
    shiftVector g l f x = lapseWeight g l f x • slope g l f x := by
  unfold shiftVector slope lapseWeight
  rw [smul_smul]
  congr 1
  have h := (weight_pos g l f a.positive).ne'
  field_simp

theorem Patch.shift_regular (a : Patch g l f t x) :
    ContDiffAt ℝ 1 (shiftVector g l f) x :=
  (a.l₁.pow 2).smul (contDiffAt_coordinateGradient_order 1 a.g₁ a.f₂ a.positive.det_pos.ne')

theorem Patch.contracted (a : Patch g l f t x) (hT : ContDiffAt ℝ 1 T x) :
    D1 (tensorVectorCovector T (shiftVector g l f)) x := by
  intro i
  unfold tensorVectorCovector
  apply DifferentiableAt.fun_sum
  intro j _
  exact (component_differentiable hT i j).mul
    ((contDiffAt_pi.mp a.shift_regular j).differentiableAt one_ne_zero)

theorem Patch.current_diff (a : Patch g l f t x) (hT : ContDiffAt ℝ 1 T x) :
    D1 (current g T l f t) x :=
  ((a.contracted hT).covector a.g₁ a.positive).smul (factor_diff a.t₁)

theorem Patch.graph_symm (a : Patch g l f t x) (i j : SpatialIndex) :
    (fun y => metric g l f y i j) = (fun y => metric g l f y j i) := by
  funext y
  simp only [metric,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  rw [congrFun (a.symm i j) y]
  ring

end JSPPenrose.Deformation
