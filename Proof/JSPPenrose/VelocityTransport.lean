import JSPPenrose.VelocityGammaDiv

/-! Differentiating the moving connection applied to a moving vector field. -/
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

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

local notation "∇" => d.covariantDerivative
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)
variable (H : MetricJet d D A)

local notation "C" => gamma D
local notation "P₁" => dop d A

variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}
  {L : Operator X} {T : SpatialVectorField X}
local notation "trA" => Dust.trace A

namespace MetricJet
include H

lemma transported_pair (hu : Regular U) (hy : VectorJet Y V) (hw : Regular W) :
    Jet (fun t => pair (D t) W ((D t).covariantDerivative U (Y t)))
      ((along U (fun y => 𝑔 y (V y) (W y) + 2 * 𝑔 y (A y (Y 0 y)) (W y))) -
        (fun y => 𝑔 y (Y 0 y) (C U W y) +
          (𝑔 y (V y) (∇ U W y) + 2 * 𝑔 y (A y (Y 0 y)) (∇ U W y)))) := by
  have h := ((H.raised hw hy).diff hu).sub (H.moving_both hy (H.connection hu hw))
  refine h.congr ?_ ?_
  · funext t y
    change δ (pair (D t) (Y t) W) y (U y) -
      (D t).metric.inner y (Y t y) ((D t).connection W y (U y)) = _
    rw [derivative_pair (hy.slices t) hw,add_sub_cancel_right]
    exact (D t).metric.symm _ _ _
  rw [H.zero]

lemma transport_exists (hu : Regular U) (hy : VectorJet Y V) :
    ∃ Z, VectorJet (fun t => (D t).covariantDerivative U (Y t)) Z := by
  apply H.raise
  exact fun _ hw x => (H.transported_pair hu hy hw).admits x

lemma transport_rate (hu : Regular U) (hy : VectorJet Y V) (hw : Regular W) (hr :
    VectorJet (fun t => (D t).covariantDerivative U (Y t)) T) :
    𝑔 x (T x) (W x) =
      𝑔 x ((∇ U V + C U (Y 0)) x) (W x) := by
  have h := congrFun ((H.moving hw hr).unique (H.transported_pair hu hy hw)) x
  have h0 := hy.slices 0
  have s : SD (fun y => 2 * 𝑔 y (A y (Y 0 y)) (W y)) x :=
    contMDiffAt_const.mul (pair_reg d (H.smooth _ h0) hw x)
  have e := along_add U (pair_reg d hy.reg hw x) s
  rw [compatibility d U hy.reg hw,H.derivative hu h0 hw] at e
  have ex : along U (fun y => 𝑔 y (V y) (W y) + 2 * 𝑔 y (A y (Y 0 y)) (W y)) x = _ := e
  rw [H.zero,Pi.sub_apply,ex] at h
  simp only [pair] at h
  rw [d.metric.symm x (W x) (T x),H.symmetric x (W x),
    d.metric.symm x (Y 0 x) (C U W x), d.metric.symm x (V x) (∇ U W x),
    H.symmetric x (Y 0 x)] at h
  rw [Pi.add_apply,map_add,add_apply]
  linarith only [h]

lemma transport (hu : Regular U) (hy : VectorJet Y V) :
    VectorJet (fun t => (D t).covariantDerivative U (Y t)) (∇ U V + C U (Y 0)) := by
  obtain ⟨T,hr⟩ := H.transport_exists hu hy
  have he : T = ∇ U V + C U (Y 0) := by
    funext x
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    apply ext_inner_right ℝ
    intro w
    obtain ⟨W,hw,rfl⟩ := through_vector w
    exact H.transport_rate hu hy hw hr
  exact he ▸ hr

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
