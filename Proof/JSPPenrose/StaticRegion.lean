import JSPPenrose.RobinsonStatic
import JSPPenrose.RobinsonCoefficients

/-! The scalar fields of the static flux identity on the positive-lapse manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M)

def H (x : M) := 2 * P.L x * P.W x
def U (x : M) := P.D x / (P.L x * (P.d x)^3)

lemma Z_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ P.Z :=
  P.W_smooth.div₀ (P.d_smooth.pow 4) (fun x => pow_ne_zero _ (P.d_pos x).ne')

lemma A_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ P.A := by
  have hae : P.A = fun x => mvfderiv (I := 𝓡∂ 3) P.E x (P.h.gradient P.L x) :=
    funext fun x => (P.E_deriv x (P.V x)).symm
  rw [hae]
  intro x
  exact (P.E_smooth x).mvfderiv (P.h.gradient_smooth (P.regular x)) (by simp)

lemma Q_cont : Continuous P.Q := by
  have he : P.Q = fun x => P.h.laplacian P.E x - P.A x / P.L x := by
    funext x
    rw [P.bochner, add_sub_cancel_right]
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (P.h.laplacian P.E) :=
    fun x => P.h.laplacian_smoothAt (P.E_smooth x)
  rw [he]
  exact hg.continuous.sub (P.A_smooth.continuous.div P.regular.continuous
    (fun x => (P.positive x).ne'))

lemma U_cont : Continuous P.U := by
  have hc := P.regular.continuous.div P.d_smooth.continuous (fun x => (P.d_pos x).ne')
  have hD : Continuous P.D :=
    (P.Q_cont.add ((continuous_const.mul hc).mul P.A_smooth.continuous)).add
      ((continuous_const.mul (hc.pow 2)).mul (P.W_smooth.continuous.pow 2))
  exact hD.div (P.regular.continuous.mul (P.d_smooth.continuous.pow 3))
    (fun x => mul_ne_zero (P.positive x).ne' (pow_ne_zero _ (P.d_pos x).ne'))

def region : Region M where
  s := P.s
  H := P.H
  Z := P.Z
  U := P.U
  cs := P.s_smooth.continuous
  cH := (continuous_const.mul P.regular.continuous).mul P.W_smooth.continuous
  cZ := P.Z_smooth.continuous
  cU := P.U_cont
  range := P.bounds
  compact := P.slabs
  H_nn x := mul_nonneg (mul_nonneg (by norm_num) (P.positive x).le) (P.W_nn x)
  U_nn x := div_nonneg (P.D_nn x)
    (mul_nonneg (P.positive x).le (pow_nonneg (P.d_pos x).le _))

lemma test_deriv {f : ℝ → ℝ} {a : ℝ} {x : M} (h : HasDerivAt f a (P.L x))
    (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (f ∘ P.L) x v = a * mvfderiv (I := 𝓡∂ 3) P.L x v := by
  have he := mvfderiv_comp_apply x h.differentiableAt.mdifferentiableAt
    ((P.regular x).mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv (f := f)] at he
  change _ = fderiv ℝ f (P.L x) (mvfderiv (I := 𝓡∂ 3) P.L x v) at he
  simpa only [fderiv_eq_deriv_mul, h.deriv] using he

lemma L_self (x : M) : mvfderiv (I := 𝓡∂ 3) P.L x (P.h.gradient P.L x) = P.W x := by
  rw [P.L_deriv, P.W_eq]
  rfl

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
