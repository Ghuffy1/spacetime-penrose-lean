import JSPPenrose.AMOuterCoframePair

/-! Smoothness of the future normal and its intrinsic Weingarten equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Coframe

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

variable (F : Coframe e d)

lemma normal_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E) ∞ F.normal := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  have hh : ContMDiff (𝓡∂ 3) 𝓘(ℝ,I → ℝ) ∞ (fun x i => -(F.space i).u x) :=
    contMDiff_pi_module_iff.mpr fun i => (F.space i).lapse.neg
  exact L.contDiff.contMDiff.comp hh

lemma time_deriv (v : SpatialTangent x) :
    ∂₃ F.time.u x v = F.beta x (shape d x v) := by
  rw [F.time_axis.lapse_deriv,F.beta_apply,d.metric.symm _ (F.time.Y x),
    shape_pair,d.tensor_symmetric]

lemma normal_deriv (v : SpatialTangent x) :
    ∂₃ F.normal x v = F.alpha x (shape d x v) := by
  ext i
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜:=ℝ) i
  have h := mvfderiv_comp_apply x (L.differentiableAt.mdifferentiableAt)
    ((F.normal_smooth x).mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv,L.hasFDerivAt.fderiv,
    show (L ∘ F.normal) = -(F.space i).u from rfl,mvfderiv_neg,neg_apply,
    (F.space_axis i).lapse_deriv,neg_neg] at h
  rw [F.alpha_apply,d.metric.symm _ ((F.space i).Y x),shape_pair,d.tensor_symmetric]
  exact h.symm

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
