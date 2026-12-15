import JSPPenrose.ConformalBaseDerivative
import JSPPenrose.ConformalDelta

/-! Coordinate change of the metric, inverse and connection under multiplication by the exponential of four times the height. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

def scale (u : SpatialPoint → ℝ) (x : SpatialPoint) := Real.exp (4*u x)

def rescale (g : TensorField) (u : SpatialPoint → ℝ) : TensorField :=
  fun x => scale u x • g x

def correction (g : TensorField) (u : SpatialPoint → ℝ) (x : SpatialPoint) :=
  changeTensor (g x) (differential u x) (coordinateGradient g u x)

variable {g : TensorField} {u : SpatialPoint → ℝ} {x : SpatialPoint}

theorem scale_pos (u : SpatialPoint → ℝ) (x : SpatialPoint) : 0 < scale u x := Real.exp_pos _

theorem rescale_inverse (u : SpatialPoint → ℝ) (hg : (g x).PosDef) :
    (rescale g u x)⁻¹ = (scale u x)⁻¹ • (g x)⁻¹ := by
  let _ := invertibleOfNonzero (scale_pos u x).ne'
  exact (Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')).trans
    (by rw [invOf_eq_inv])

theorem rescale_partial (hg : ContDiffAt ℝ 1 g x) (hu : ContDiffAt ℝ 1 u x)
    (k i j : SpatialIndex) :
    partialDerivative k (fun y => rescale g u y i j) x =
      scale u x * (partialDerivative k (fun y => g y i j) x +
        4 * differential u x k * g x i j) := by
  have h := (((hu.differentiableAt one_ne_zero).hasFDerivAt.const_mul (4:ℝ))).exp
  have hs : partialDerivative k (scale u) x = scale u x * (4 * differential u x k) := by
    unfold partialDerivative scale differential
    rw [h.fderiv]
    rfl
  change partialDerivative k (fun y => scale u y * g y i j) x = _
  rw [partialDerivative_mul (show DifferentiableAt ℝ (scale u) x from h.differentiableAt)
    (component_differentiable hg i j),hs]
  ring

theorem inverse_product {G : CovariantTensor} (hg : G.PosDef) (a i : SpatialIndex) :
    ∑ b, G⁻¹ a b * G b i = delta a i := by
  change (G⁻¹ * G) a i = _
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')]
  rfl

theorem connection_formula (hg : (g x).PosDef)
    (hd : ContDiffAt ℝ 1 g x) (hu : ContDiffAt ℝ 1 u x) (a i j : SpatialIndex) :
    coordinateChristoffel (rescale g u) x a i j =
      coordinateChristoffel g x a i j + correction g u x a i j := by
  let p := differential u x
  let c := fun b => partialDerivative i (fun y => g y b j) x +
      partialDerivative j (fun y => g y i b) x - partialDerivative b (fun y => g y i j) x
  have hpos := (scale_pos u x).ne'
  have h (b : SpatialIndex) :
      (rescale g u x)⁻¹ a b *
        (partialDerivative i (fun y => rescale g u y b j) x +
          partialDerivative j (fun y => rescale g u y i b) x -
          partialDerivative b (fun y => rescale g u y i j) x) =
      (g x)⁻¹ a b * c b +
        4 * ((g x)⁻¹ a b * g x b j * p i + (g x)⁻¹ a b * g x b i * p j -
          g x i j * ((g x)⁻¹ a b * p b)) := by
    rw [rescale_inverse u hg,Matrix.smul_apply,smul_eq_mul,
      rescale_partial hd hu,rescale_partial hd hu,rescale_partial hd hu,hg.isHermitian.isSymm.apply b i]
    unfold p c
    field_simp
    ring
  change (∑ b, (rescale g u x)⁻¹ a b * _) / 2 = _
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,inverse_product hg,inverse_product hg]
  change _ = (∑ b, (g x)⁻¹ a b * c b) / 2 +
    2 * (delta a i * p j + delta a j * p i - g x i j * (∑ b, (g x)⁻¹ a b * p b))
  ring

end JSPPenrose.CoordinateConformal
