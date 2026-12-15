import JSPPenrose.VelocityGerm

/-! Additivity of parameter limits after spatial differentiations. -/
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
lemma Base.add (h : Base x F a) (k : Base x G b) :
    Base x (fun t y => F t y + G t y) (a+b) := by
  refine ⟨?_,h.derivative.add k.derivative⟩
  filter_upwards [h.reg,k.reg] with y hy ky
  exact ⟨hy.1.add ky.1,fun t => (hy.2 t).add (ky.2 t)⟩

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma Base.sub (h : Base x F a) (k : Base x G b) :
    Base x (fun t y => F t y - G t y) (a-b) := by
  refine ⟨?_,h.derivative.sub k.derivative⟩
  filter_upwards [h.reg,k.reg] with y hy ky
  exact ⟨hy.1.sub ky.1,fun t => (hy.2 t).sub (ky.2 t)⟩

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma along_add (V : SpatialVectorField X) (h : SD a x) (k : SD b x) :
    along V (a+b) x = along V a x + along V b x := by
  rw [along,mvfderiv_add (h.mdifferentiableAt (by simp)) (k.mdifferentiableAt (by simp)),add_apply]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma along_sub (V : SpatialVectorField X) (h : SD a x) (k : SD b x) :
    along V (a-b) x = along V a x - along V b x := by
  rw [along,mvfderiv_sub (h.mdifferentiableAt (by simp)) (k.mdifferentiableAt (by simp)),sub_apply]
  rfl

lemma Level.add (h : Level x n F a) (k : Level x n G b) :
    Level x n (fun t y => F t y + G t y) (a+b) := by
  induction n generalizing F G a b with
  | zero => exact h.base.add k.base
  | succ n ih =>
    refine ⟨h.base.add k.base,?_⟩
    intro V hv
    apply (ih (h.step hv) (k.step hv)).local_eq
    · filter_upwards [h.base.reg,k.base.reg] with y hy ky t using
        (along_add V (hy.2 t) (ky.2 t)).symm
    filter_upwards [h.base.reg,k.base.reg] with y hy ky using (along_add V hy.1 ky.1).symm

lemma Level.sub (h : Level x n F a) (k : Level x n G b) :
    Level x n (fun t y => F t y - G t y) (a-b) := by
  induction n generalizing F G a b with
  | zero => exact h.base.sub k.base
  | succ n ih =>
    refine ⟨h.base.sub k.base,?_⟩
    intro V hv
    apply (ih (h.step hv) (k.step hv)).local_eq
    · filter_upwards [h.base.reg,k.base.reg] with y hy ky t using
        (along_sub V (hy.2 t) (ky.2 t)).symm
    filter_upwards [h.base.reg,k.base.reg] with y hy ky using (along_sub V hy.1 ky.1).symm

lemma Jet.add (h : Jet F a) (k : Jet G b) : Jet (fun t y => F t y + G t y) (a+b) :=
  fun _ _ => (h _ _).add (k _ _)

lemma Jet.sub (h : Jet F a) (k : Jet G b) : Jet (fun t y => F t y - G t y) (a-b) :=
  fun _ _ => (h _ _).sub (k _ _)

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
