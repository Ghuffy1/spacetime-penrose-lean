import JSPPenrose.CutJointRegion

/-! Convergence of the signed outer flux for smooth compactly supported interior multipliers. -/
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

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


lemma vanish_wall (D : SmoothInitialData X) (g : X → ℝ) (hi : tsupport η ⊆ (𝓡∂ 3).interior X) :
    wall D g η = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have h : x ∉ tsupport η := fun hy =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hi hy) hx
  rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

omit [T2Space X] in
lemma green_support (D : SmoothInitialData X) (g η : X → ℝ) :
    tsupport (D.scalarGreenIntegrand g η) ⊆ tsupport η := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have he : η =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  apply hx
  simp only [SmoothInitialData.scalarGreenIntegrand,mvfderiv_eq_of_eventuallyEq he,
    mvfderiv_const,he.eq_of_nhds,zero_apply,zero_mul,add_zero]

def signed (d : SmoothInitialData X) (g η : X → ℝ) (p : Filled e) :=
  ∫ x in p.cut.carrier, η x * flux d p.domain g x ∂d.surfaceAreaMeasure

variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

theorem flux_limit (t : joint d e W) (hg : C∞ g) (he : SmoothUnit η)
    (hc : HasCompactSupport η) (hi : tsupport η ⊆ (𝓡∂ 3).interior X) :
    Tendsto (signed d g η) (along t)
      (𝓝 (∫ x in region hb t, d.scalarGreenIntegrand g η x ∂d.volume)) := by
  have h : HasCompactSupport (d.scalarGreenIntegrand g η) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (green_support d g η)
  apply (volume_limit hb t (d.scalarGreenIntegrand_continuous hg he.1) h).congr'
  refine Eventually.of_forall fun p => ?_
  refine (weighted_green d p.domain hg he).trans ?_
  exact (congrArg (fun v => signed d g η p + v) (vanish_wall d g hi)).trans (add_zero _)
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
