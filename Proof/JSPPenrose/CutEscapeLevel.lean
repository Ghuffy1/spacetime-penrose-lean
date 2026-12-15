import JSPPenrose.CutWallDomination
import JSPPenrose.LevelNormalAcceleration

/-! A growing cutoff along regular strictly mean-convex levels gives a nonnegative divergence remainder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ} {e : AsymptoticEnd X}
open scoped Classical
namespace Escape
open SmoothInitialData

def rise (g : X → ℝ) := Level.step (-g) 0

lemma unit (hg : C∞ g) : SmoothUnit (rise g) := Level.unit hg.neg 0

lemma direction (D : SmoothInitialData X) (hg : C∞ g) (x : X) :
    ∂₃ (rise g) x (D.gradient g x) = speed D g x * speed D (rise g) x := by
  have h := Level.direction D (g := -g) hg.neg 0 x
  unfold speed at *
  rw [D.gradient_neg,map_neg,D.tangentNorm_neg,neg_inj] at h
  exact h

structure Barrier (D : SmoothInitialData X) (g : X → ℝ) : Prop where
  smooth : C∞ g
  regular : ∀ x ∈ tsupport (rise g), ∂₃ g x ≠ 0
  away : tsupport (rise g) ⊆ (𝓡∂ 3).interior X
  mean : ∀ x ∈ tsupport (rise g), 0 < D.levelMeanCurvature g x

def w (D : SmoothInitialData X) (g : X → ℝ) := Joint.weight D g (rise g)
def gain (D : SmoothInitialData X) (g : X → ℝ) (x : X) :=
  D.scalarGreenIntegrand g (w D g) x - speed D (rise g) x

namespace Barrier
variable (h : Barrier d g)
include h

lemma w_smooth : C∞ (w d g) := Joint.weight_smooth d h.smooth (unit h.smooth).1 h.regular

lemma product (x : X) : w d g x * speed d g x = rise g x :=
  Joint.weight_speed d h.regular x

lemma continuous : Continuous (gain d g) :=
  (d.scalarGreenIntegrand_continuous h.smooth h.w_smooth).sub
    (speed_cont d (unit h.smooth).1)

lemma gain_eq (hx : x ∈ tsupport (rise g)) :
    gain d g x = rise g x * d.levelMeanCurvature g x := by
  have hr := h.regular x hx
  have hs : 0 < speed d g x := d.gradient_norm_pos hr
  have ha : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (speed d g) x :=
    d.gradientNorm_smoothAt (h.smooth x) hr
  have he : (fun z => w d g z * speed d g z) = rise g := funext h.product
  have hd := direction d h.smooth x
  have he' : ∂₃ (fun z => w d g z * speed d g z) x (d.gradient g x) =
      ∂₃ (rise g) x (d.gradient g x) := congrArg (fun F : X → ℝ => ∂₃ F x (d.gradient g x)) he
  rw [← he'] at hd
  rw [mvfderiv_fun_mul (h.w_smooth.mdifferentiable (by simp) x)
    (ha.mdifferentiableAt (by simp)),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hd
  have hh : ∂₃ (speed d g) x (d.gradient g x) = speed d g x *
      d.hessianTensor g x (d.unitGradient g x) (d.unitGradient g x) := by
    rw [show ∂₃ (speed d g) x (d.gradient g x) = _ from
      d.gradientNorm_derivative (h.smooth x) hr (d.gradient g x)]
    change _ = speed d g x * d.hessianTensor g x
      ((speed d g x)⁻¹ • d.gradient g x) (d.unitGradient g x)
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hs.ne']
  rw [hh] at hd
  apply mul_left_cancel₀ hs.ne'
  change speed d g x * (∂₃ (w d g) x (d.gradient g x) + w d g x * d.laplacian g x -
    speed d (rise g) x) = speed d g x * (rise g x * ((d.laplacian g x - d.hessianTensor g x (d.unitGradient g x) (d.unitGradient g x)) / speed d g x))
  rw [← mul_div_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ hs.ne']
  linear_combination hd + (d.laplacian g x -
    d.hessianTensor g x (d.unitGradient g x) (d.unitGradient g x)) * h.product x

end Barrier
end Escape
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
