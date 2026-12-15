import JSPPenrose.BrayHalfJetDensity

/-! The weighted scalar curvature differs from the coordinate divergence by quadratic errors. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


structure Jet (G : TensorField) (R ε : ℝ) (x : SpatialPoint) : Prop where
  smooth : ContDiffAt ℝ ∞ G x
  value : ‖G x - 1‖ ≤ ε
  first : ‖fderiv ℝ G x‖ ≤ ε/R
  second : ‖iteratedFDeriv ℝ 2 G x‖ ≤ ε/R^2

def curvature (G : TensorField) (x : SpatialPoint) : ℝ :=
  Real.sqrt (G x).det * coordinateScalarCurvature G x

namespace Jet

theorem mono (h : Jet G R ε x) (hR : 0 < R) (he : ε ≤ A) : Jet G R A x :=
  ⟨h.smooth,h.value.trans he,h.first.trans (div_le_div_of_nonneg_right he hR.le),
    h.second.trans (div_le_div_of_nonneg_right he (sq_nonneg _))⟩

theorem det (h : Jet G R ε x) (he : ε ≤ 1/100) : 0 < (G x).det :=
  (density_bounds h.value he).1

theorem inverse (h : Jet G R ε x) (he : ε ≤ 1/100) : ‖(G x)⁻¹‖ ≤ 2 :=
  (inverse_bounds (h.det he).ne' h.value he).1

theorem scalar (h : Jet G R ε x) (he : ε ≤ 1/100) :
    ‖coordinateScalarCurvature G x‖ ≤ 525852 * ε / R^2 := by
  have hs : ε^2 ≤ ε := by nlinarith [(norm_nonneg _).trans h.value]
  refine (curvature_bound h.smooth (h.det he).ne' (h.inverse he)).trans ?_
  calc
    _ ≤ 524880 * (ε/R)^2 + 972 * (ε/R^2) := by gcongr <;> first | exact h.first | exact h.second
    _ = (524880*ε^2 + 972*ε)/R^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem weighted (h : Jet G R ε x) (he : ε ≤ 1/100) :
    |curvature G x| ≤ 1051704 * ε / R^2 := by
  rw [← Real.norm_eq_abs,curvature,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul (density_bounds h.value he).2.2.1 (h.scalar he) (norm_nonneg _)
    (by norm_num)).trans_eq ?_
  ring

theorem defect (h : Jet G R ε x) (he : ε ≤ 1/100) :
    |curvature G x - scalarCurvatureDivergence G x| ≤ 22575672 * ε^2 / R^2 := by
  have h₁ := curvature_remainder h.smooth (h.det he).ne' (h.inverse he)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h.first 2
  have h₃ := mul_le_mul (density_bounds h.value he).2.2.2 (h.scalar he)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans h.value))
  have heq : curvature G x - scalarCurvatureDivergence G x =
      (Real.sqrt (G x).det - 1)*coordinateScalarCurvature G x +
        scalarCurvatureQuadraticRemainder G x := by
    unfold curvature
    rw [scalarCurvature_eq_divergence_add_remainder h.smooth (h.det he).ne']
    ring
  rw [heq,← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_eq_abs (Real.sqrt _ - 1)]
  refine (add_le_add h₃ (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))).trans_eq ?_
  ring

end Jet

end JSPPenrose.BrayHalf.Shell
