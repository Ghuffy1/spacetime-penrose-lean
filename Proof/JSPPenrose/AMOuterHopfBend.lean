import JSPPenrose.AMOuterHopfSupport
import JSPPenrose.ScalarProductRules

/-! A quadratic tangential perturbation alters signed level curvature by the tangential gradient energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Hopf

def tilt (f g : M → ℝ) (a : ℝ) : M → ℝ := fun z => f z - a * g z
def bend (f g : M → ℝ) (a L : ℝ) : M → ℝ := tilt (tilt f g a) (fun z => g z ^ 2) (a*L)
def slope (g : M → ℝ) (a L : ℝ) (z : M) : ℝ := a * (1 + 2*L*g z)
def energy (D : SmoothInitialData M) (f g : M → ℝ) (z : M) : ℝ :=
  (speed D g z ^ 2 - (mvfderiv (I:=𝓡∂ 3) g z (D.unitGradient f z)) ^ 2) / speed D f z

theorem tilt_smooth (hf : C∞ f) (hg : C∞ g) (a : ℝ) : C∞ (tilt f g a) :=
  hf.sub (contMDiff_const.mul hg)

theorem bend_smooth (hf : C∞ f) (hg : C∞ g) (a L : ℝ) : C∞ (bend f g a L) :=
  tilt_smooth (tilt_smooth hf hg a) (hg.pow 2) _

theorem bend_eq (f g : M → ℝ) (a L : ℝ) (z : M) :
    bend f g a L z = f z - a * (g z * (1 + L*g z)) := by
  unfold bend tilt
  ring

theorem tilt_zero (f g : M → ℝ) : tilt f g 0 = f := by ext z; simp [tilt]

variable (D) (hf : C∞ f) (hg : C∞ g) (t L : ℝ) (z : M)
include hf hg

theorem tilt_gradient :
    D.gradient (tilt f g t) z = D.gradient f z - t • D.gradient g z :=
  D.gradient_sub_smul_at f g z (hf.mdifferentiable (by simp) z) (hg.mdifferentiable (by simp) z) t

theorem bend_gradient :
    D.gradient (bend f g t L) z = D.gradient (tilt f g (slope g t L z)) z := by
  rw [bend,tilt_gradient D (tilt_smooth hf hg _) (hg.pow 2),tilt_gradient D hf hg,
    tilt_gradient D hf hg,D.gradient_square g z (hg.mdifferentiable (by simp) z)]
  unfold slope
  module

include D in
theorem bend_regular (hr : mvfderiv (I:=𝓡∂ 3) (tilt f g (slope g t L z)) z ≠ 0) :
    mvfderiv (I:=𝓡∂ 3) (bend f g t L) z ≠ 0 := by
  rw [Ne,← D.gradient_eq_zero_iff,bend_gradient D hf hg,D.gradient_eq_zero_iff]
  exact hr

theorem tilt_laplacian :
    D.laplacian (tilt f g t) z = D.laplacian f z - t * D.laplacian g z :=
  D.laplacian_sub_smul f g hf hg t z

theorem tilt_hessian :
    D.hessianTensor (tilt f g t) z = D.hessianTensor f z - t • D.hessianTensor g z :=
  D.hessianTensor_sub_smul f g hf hg t z

theorem bend_laplacian :
    D.laplacian (bend f g t L) z =
      D.laplacian (tilt f g (slope g t L z)) z - 2*t*L * speed D g z ^ 2 := by
  unfold bend speed
  rw [tilt_laplacian D (tilt_smooth hf hg _) (hg.pow 2),tilt_laplacian D hf hg,
    tilt_laplacian D hf hg,D.laplacian_square g hg]
  unfold slope
  ring

theorem bend_hessian (v : SpatialTangent z) :
    D.hessianTensor (bend f g t L) z v v =
      D.hessianTensor (tilt f g (slope g t L z)) z v v -
        2*t*L * (mvfderiv (I:=𝓡∂ 3) g z v) ^ 2 := by
  unfold bend
  rw [tilt_hessian D (tilt_smooth hf hg _) (hg.pow 2),
    tilt_hessian D hf hg,tilt_hessian D hf hg]
  simp only [sub_apply,smul_apply,smul_eq_mul]
  rw [show (fun x => g x ^ 2) = (fun x => g x * g x) by ext x; exact sq _,
    D.hessianTensor_mul g g hg hg]
  unfold slope
  ring

theorem bend_unit :
    D.unitGradient (bend f g t L) z = D.unitGradient (tilt f g (slope g t L z)) z := by
  rw [unitGradient,unitGradient,bend_gradient D hf hg]

theorem bend_mean :
    D.levelMeanCurvature (bend f g t L) z =
      D.levelMeanCurvature (tilt f g (slope g t L z)) z -
        2*t*L * energy D (tilt f g (slope g t L z)) g z := by
  rw [levelMeanCurvature,levelMeanCurvature,bend_unit D hf hg,bend_laplacian D hf hg,
    bend_hessian D hf hg,bend_gradient D hf hg]
  unfold energy speed
  ring

theorem bend_signed (s : ℝ) :
    signedLevel D s (bend f g t L) z =
      signedLevel D s (tilt f g (slope g t L z)) z -
        2*t*L * energy D (tilt f g (slope g t L z)) g z := by
  rw [signedLevel,signedLevel,bend_mean D hf hg,levelTensorTrace,levelTensorTrace,bend_unit D hf hg]
  ring

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
