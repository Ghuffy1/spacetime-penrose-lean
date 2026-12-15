import JSPPenrose.OrbitTimelike
import JSPPenrose.SmoothInitialDataPullback

/-! Smooth initial data restricted to an arbitrary open part of the interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


open TopologicalSpace
variable {U : Opens X}

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma retract_reg {r : X → U} (hr : Function.LeftInverse r (Subtype.val : U → X)) (y : U) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ r y.val := by
  apply (contMDiffAt_subtype_iff (x := y) (f := r)).mp
  have he : (fun z : U => r z) = id := funext hr
  rw [he]
  exact contMDiffAt_id

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma inclusion_injective [Nonempty U] (y : U) :
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : U → X) y) := by
  let r := Function.invFun (Subtype.val : U → X)
  have hr : Function.LeftInverse r (Subtype.val : U → X) :=
    Function.leftInverse_invFun Subtype.val_injective
  have hi : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : U → X) := contMDiff_subtype_val
  have hh := mfderiv_comp y ((retract_reg hr y).mdifferentiableAt (by simp))
    ((hi y).mdifferentiableAt (by simp))
  rw [hr.id,mfderiv_id] at hh
  intro v w hv
  have he := congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) r y.val) hv
  rw [← comp_apply,← comp_apply,← hh] at he
  exact he

variable (hi : ∀ y : U, (𝓡∂ 3).IsInteriorPoint y.val)

include hi

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma inside (y : U) : (𝓡∂ 3).IsInteriorPoint y := hi y

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma empty_boundary : (𝓡∂ 3).boundary U = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  exact fun y hy => Set.disjoint_left.mp (𝓡∂ 3).disjoint_interior_boundary (inside hi y) hy

omit hi in
def data [Nonempty U] (d : SmoothInitialData X) (hi : ∀ y : U, (𝓡∂ 3).IsInteriorPoint y.val) :
    SmoothInitialData U :=
  d.pullback Subtype.val contMDiff_subtype_val inclusion_injective
    (by rw [empty_boundary hi]; exact isCompact_empty)

lemma preserves [Nonempty U] (d : SmoothInitialData X) :
    Preserves (data d hi) d Subtype.val :=
  ⟨⟨contMDiff_subtype_val,fun _ _ _ => rfl⟩,fun _ _ _ => rfl⟩

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
