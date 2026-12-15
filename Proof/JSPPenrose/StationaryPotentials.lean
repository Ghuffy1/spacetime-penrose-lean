import JSPPenrose.KillingAcceleration
import JSPPenrose.ScalarMinimum

/-! An intrinsic expression for the static energy on the original open manifold, even at a null point. -/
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

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}



variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X}

structure Potentials (d : SmoothInitialData X) where
  u : X → ℝ
  Y : SpatialVectorField X
  lapse : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u
  shift : Regular Y

namespace Potentials
variable (R : Potentials d)

def N (x : X) := R.u x ^ 2 - d.metric.inner x (R.Y x) (R.Y x)

def force (x : X) (v : SpatialTangent x) :=
  mvfderiv (I := 𝓡∂ 3) R.u x v + d.secondFundamentalForm x (R.Y x) v

def energy (x : X) := R.force x (d.gradient R.N x) / (2 * R.u x)
def quotient (x : X) := R.energy x / (1-R.N x)^4

lemma regular : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ R.N := by
  intro x
  exact ((R.lapse x).pow 2).sub (tensorEvaluation_smoothAt d.metric.contMDiff.contMDiffAt
    (R.shift x) (R.shift x))

lemma force_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
    (fun x => R.force x (d.gradient R.N x)) := by
  intro x
  have hg := d.gradient_smooth (R.regular x)
  have hu := d.gradient_smooth (R.lapse x)
  have he : (fun z => mvfderiv (I := 𝓡∂ 3) R.u z (d.gradient R.N z)) =
      (fun z => d.metric.inner z (d.gradient R.u z) (d.gradient R.N z)) :=
    funext fun _ => (d.gradient_pairing _ _ _).symm
  unfold force
  simp_rw [show ∀ z, mvfderiv (I := 𝓡∂ 3) R.u z (d.gradient R.N z) =
      d.metric.inner z (d.gradient R.u z) (d.gradient R.N z) from fun z => congrFun he z]
  exact (tensorEvaluation_smoothAt d.metric.contMDiff.contMDiffAt hu hg).add
    (tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt (R.shift x) hg)

lemma continuous (hu : 0 < R.u x) (hs : R.N x < 1) : ContinuousAt R.quotient x :=
  (R.force_smooth.continuous.continuousAt.div
    (continuousAt_const.mul R.lapse.continuous.continuousAt)
    (mul_pos (by norm_num) hu).ne').div
      ((continuousAt_const.sub R.regular.continuous.continuousAt).pow 4)
      (pow_ne_zero 4 (sub_pos.mpr hs).ne')

lemma null [T2Space X] (hx : (𝓡∂ 3).IsInteriorPoint x) (hn : R.N x = 0)
    (h : ∀ z, 0 ≤ R.N z) : R.quotient x = 0 := by
  have he : IsLocalMin R.N x := Eventually.of_forall fun y => hn.trans_le (h y)
  have hg := d.gradient_eq_zero_at_interior_minimum _
    ((R.regular x).mdifferentiableAt (by simp)) hx he
  simp [quotient,energy,hg,force]

end Potentials
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
