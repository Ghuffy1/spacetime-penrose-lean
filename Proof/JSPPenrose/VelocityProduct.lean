import JSPPenrose.VelocityAdd

/-! Product rule for varying scalar functions with moving base points. -/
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
lemma Base.mul (h : Base x F a) (k : Base x G b) :
    Base x (fun t y => F t y * G t y) (fun y => a y * G 0 y + F 0 y * b y) := by
  refine ⟨?_,h.derivative.mul k.derivative⟩
  filter_upwards [h.reg,k.reg] with y hy ky
  exact ⟨(hy.1.mul (ky.2 0)).add ((hy.2 0).mul ky.1),fun t => (hy.2 t).mul (ky.2 t)⟩

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma along_mul (V : SpatialVectorField X) (h : SD a x) (k : SD b x) :
    along V (a*b) x = along V a x * b x + a x * along V b x := by
  rw [along,mvfderiv_mul (h.mdifferentiableAt (by simp)) (k.mdifferentiableAt (by simp))]
  simp only [along,add_apply,smul_apply,smul_eq_mul]
  ring

lemma Level.mul (h : Level x n F a) (k : Level x n G b) :
    Level x n (fun t y => F t y * G t y) (fun y => a y * G 0 y + F 0 y * b y) := by
  induction n generalizing F G a b with
  | zero => exact h.base.mul k.base
  | succ n ih =>
    refine ⟨h.base.mul k.base,?_⟩
    intro V hv
    apply ((ih (h.step hv) k.lower).add (ih h.lower (k.step hv))).local_eq
    · filter_upwards [h.base.reg,k.base.reg] with y hy ky t using
        (along_mul V (hy.2 t) (ky.2 t)).symm
    filter_upwards [h.base.reg,k.base.reg] with y hy ky
    change _ + _ = along V (a * G 0 + F 0 * b) y
    rw [along_add V (hy.1.mul (ky.2 0)) ((hy.2 0).mul ky.1),
      along_mul V hy.1 (ky.2 0),along_mul V (hy.2 0) ky.1]
    unfold family
    ring

lemma Jet.mul (h : Jet F a) (k : Jet G b) :
    Jet (fun t y => F t y * G t y) (fun y => a y * G 0 y + F 0 y * b y) :=
  fun _ _ => (h _ _).mul (k _ _)

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
