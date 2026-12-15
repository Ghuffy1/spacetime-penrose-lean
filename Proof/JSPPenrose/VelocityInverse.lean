import JSPPenrose.VelocityFixed
import JSPPenrose.LevelNormalAcceleration

/-! The reciprocal rule on a common spatial neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

omit [T2Space X]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma Base.inv (h : Base x F a) (hn : ∀ᶠ y in 𝓝 x, ∀ t, F t y ≠ 0) :
    Base x (fun t y => (F t y)⁻¹) (fun y => (F 0 y)⁻¹ * (F 0 y)⁻¹ * (0 - a y)) := by
  refine ⟨?_,(h.derivative.inv (hn.self_of_nhds 0)).congr ?_⟩
  · filter_upwards [h.reg,hn] with y hy hny
    have hs := (hy.2 0).inv₀ (hny 0)
    exact ⟨(hs.mul hs).mul (contMDiffAt_const.sub hy.1),fun t => (hy.2 t).inv₀ (hny t)⟩
  rw [div_eq_mul_inv,mul_inv]
  ring

lemma along_inv (V : SpatialVectorField X) (h : SD a x) (hne : a x ≠ 0) :
    along V (fun y => (a y)⁻¹) x = (a x)⁻¹ * (a x)⁻¹ * (0 - along V a x) := by
  rw [along,along,inverse_scalar_derivative (h.mdifferentiableAt (by simp)) hne,← inv_pow]
  ring

lemma Level.inv (h : Level x n F a) (hn : ∀ᶠ y in 𝓝 x, ∀ t, F t y ≠ 0) :
    Level x n (fun t y => (F t y)⁻¹) (fun y => (F 0 y)⁻¹ * (F 0 y)⁻¹ * (0 - a y)) := by
  induction n generalizing F a with
  | zero => exact h.base.inv hn
  | succ n ih =>
    refine ⟨h.base.inv hn,?_⟩
    intro V hv
    have r := ih h.lower hn
    apply ((r.mul r).mul (((Jet.const 0) x n).sub (h.step hv))).local_eq
    · filter_upwards [h.base.reg,hn] with y hy hn' t using
        (along_inv V (hy.2 t) (hn' t)).symm
    filter_upwards [h.base.reg,hn] with y hy hn'
    have g := (hy.2 0).inv₀ (hn' 0)
    let v := fun z => (F 0 z)⁻¹
    change _ = along V ((v*v)*((fun _ => 0)-a)) y
    have h0 : SD (fun _ : X => (0:ℝ)) y := contMDiffAt_const
    have hv' : SD v y := g
    have hc : SD (v * v) y := hv'.mul hv'
    have hd : SD ((fun _ : X => (0:ℝ))-a) y := h0.sub hy.1
    rw [along_mul V hc hd,along_mul V hv' hv',along_sub V h0 hy.1,along_const]
    dsimp only [v,family,Pi.sub_apply,Pi.mul_apply,Pi.zero_apply]
    rw [along_inv V (hy.2 0) (hn' 0)]
    ring

lemma Jet.inv (h : Jet F a) (hn : ∀ y t, F t y ≠ 0) :
    Jet (fun t y => (F t y)⁻¹) (fun y => (F 0 y)⁻¹ * (F 0 y)⁻¹ * (0 - a y)) :=
  fun _ _ => (h _ _).inv (Eventually.of_forall hn)

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
