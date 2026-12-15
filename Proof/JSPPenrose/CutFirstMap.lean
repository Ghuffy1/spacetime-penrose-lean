import JSPPenrose.CutAdaptedProjection
import JSPPenrose.CutTests

/-! The area response is linear on bounded symmetric tests and extends with the boundary restriction preserved. -/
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

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

def vanishing (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] :
    Submodule ℝ (Operator X) where
  carrier := {A | ∀ z : BoundaryPoint X, A z.val = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro f g hf hg z
    rw [Pi.add_apply,hf z,hg z,add_zero]
  smul_mem' := by
    intro a f hf z
    rw [Pi.smul_apply,hf z,smul_zero]

def project (d : SmoothInitialData X) : Operator X →ₗ[ℝ] Operator X :=
  (adapted (tests d) (vanishing X)).choose

omit [T2Space X] in
lemma project_mem (d : SmoothInitialData X) (A : Operator X) : project d A ∈ tests d :=
  (adapted (tests d) (vanishing X)).choose_spec.1 _

omit [T2Space X] in
lemma project_eq (h : A ∈ tests d) : project d A = A :=
  (adapted (tests d) (vanishing X)).choose_spec.2.1 _ h

omit [T2Space X] in
lemma project_zero (d : SmoothInitialData X) (h : ∀ z : BoundaryPoint X, A z.val = 0) :
    ∀ z : BoundaryPoint X, project d A z.val = 0 :=
  (adapted (tests d) (vanishing X)).choose_spec.2.2 _ h

def response (d : SmoothInitialData X) (p : Filled e) : Operator X →ₗ[ℝ] ℝ where
  toFun A := cutFirst d (project d A) p.cut
  map_add' A L := by
    have ha := project_mem d A
    have hl := project_mem d L
    have hi := AreaChange.integrable p.cut.embedded d ha.1 ha.2.1
    have hj := AreaChange.integrable p.cut.embedded d hl.1 hl.2.1
    rw [map_add,cutFirst,cutFirst,cutFirst,first,first,first,← integral_add hi hj]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [tangent,Pi.add_apply,add_apply,map_add]
    ring
  map_smul' a A := by
    rw [map_smul,cutFirst,cutFirst,first,first,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [tangent,Pi.smul_apply,smul_apply,map_smul,smul_eq_mul]
    ring

lemma response_eq (p : Filled e) (h : A ∈ tests d) :
    response d p A = cutFirst d A p.cut := by
  change cutFirst d (project d A) p.cut = _
  rw [project_eq h]


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
