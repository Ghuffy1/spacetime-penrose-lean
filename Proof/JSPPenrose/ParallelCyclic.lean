import JSPPenrose.ParallelCommute

/-! Second Bianchi identity in vector form in fields parallel at one point. -/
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

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

local notation "∇" => d.covariantDerivative
local notation "𝑅" => d.curvatureOnFields
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)

omit [T2Space X]

lemma derivative_curvature (h : Flat d x V) (k : Flat d x W) (l : Flat d x U)
    (hz : Regular Z) :
    ∇ Z (𝑅 V W U) x = ∇ Z (∇ V (∇ W U)) x - ∇ Z (∇ W (∇ V U)) x := by
  have ha := cov d h.reg (cov d k.reg l.reg)
  have hb := cov d k.reg (cov d h.reg l.reg)
  have hc : Regular (∇ V (∇ W U) - ∇ W (∇ V U)) :=
    fun y => (ha y).sub_section (hb y)
  rw [curvatureOnFields,cov_sub hc (cov d (bracket h.reg k.reg) l.reg),cov_sub ha hb,
      zero_term hz (bracket h.reg k.reg) l (bracket_zero h k),sub_zero]

lemma cyclic (h : Flat d x V) (k : Flat d x W) (l : Flat d x U)
    (m : Flat d x Z) :
    ∇ V (𝑅 W U Z) x + ∇ W (𝑅 U V Z) x + ∇ U (𝑅 V W Z) x = 0 := by
  have h0 (A : SpatialVectorField X) : ∇ A Z x = 0 := by
    rw [covariantDerivative_apply,m.jet,zero_apply]
  rw [derivative_curvature k l m h.reg,derivative_curvature l h m k.reg,
    derivative_curvature h k m l.reg,commute h k (cov d l.reg m.reg) (h0 _),
    commute k l (cov d h.reg m.reg) (h0 _),commute l h (cov d k.reg m.reg) (h0 _)]
  abel

def rm (d : SmoothInitialData X) (V W U Z : SpatialVectorField X) :=
  pair d (d.curvatureOnFields V W U) Z

lemma rm_reg (d : SmoothInitialData X) (h : Regular V) (k : Regular W) (l : Regular U)
    (m : Regular Z) : C∞ (rm d V W U Z) :=
  pair_reg d (curvature d h k l) m

lemma bianchi (h : Flat d x V) (k : Flat d x W) (l : Flat d x U) (m : Flat d x Z)
    {Y : SpatialVectorField X} (n : Flat d x Y) :
    δ (rm d W U Z Y) x (V x) + δ (rm d U V Z Y) x (W x) +
      δ (rm d V W Z Y) x (U x) = 0 := by
  rw [rm,rm,rm,derivative_pair (curvature d k.reg l.reg m.reg) n.reg,
    derivative_pair (curvature d l.reg h.reg m.reg) n.reg,
    derivative_pair (curvature d h.reg k.reg m.reg) n.reg]
  have hh := congrArg (fun v => d.metric.inner x v (Y x)) (cyclic h k l m)
  simp only [n.jet,zero_apply,map_zero,add_zero,map_add,add_apply,covariantDerivative_apply] at hh ⊢
  exact hh

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
