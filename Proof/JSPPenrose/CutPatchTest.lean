import JSPPenrose.CutNormalDirection
import JSPPenrose.CutAlignedPatch

/-! Identification of the normal first variation in each regular interior patch and away from the limiting surface. -/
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


open Separation
variable [ConnectedSpace X] {hb : ((𝓡∂ 3).boundary X).Nonempty}

theorem PatchAt.tested (h : PatchAt hb t g U) (hf : InteriorTest f)
    (he : SmoothUnit η) (hc : HasCompactSupport η) (ht : tsupport η ⊆ U)
    (h₁ : ∀ x ∈ tsupport f, η x = 1) : Tested hb t f := by
  have ht' := half_test d hf
  have hr := fun x hx => h.regular x (ht hx)
  have hp := (h.aligned he hc ht).limit ht' h.smooth he hc hr
  have hl : action d e W (Dust.halfMetric d f) t = ∫ x, onLevel d (Dust.halfMetric d f) g η x ∂μ t :=
    tendsto_nhds_unique ((test_value t ht').mono_left (finer t))
      (hp.congr' (Eventually.of_forall fun p => onCut_half d p h₁))
  refine hl.trans (integral_congr_ae ?_)
  filter_upwards [carried hb t] with x hx
  dsimp only [onLevel]
  rw [rate_half]
  by_cases hy : x ∈ tsupport f
  · have hx' : x ∈ tsupport η := subset_closure (show η x ≠ 0 from (h₁ _ hy).trans_ne one_ne_zero)
    rw [h₁ _ hy,one_mul,h.trace x (ht hx') hx]
    rfl
  rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul,mul_zero]

variable (hb)

theorem locally_tested (t : joint d e W) (x : X) (hi : x ∈ (𝓡∂ 3).interior X) :
    ∃ V ∈ 𝓝 x, ∀ f, InteriorTest f → tsupport f ⊆ V → Tested hb t f := by
  by_cases hs : x ∈ (jointTrace d e W hb).surface t
  · obtain ⟨g,U,h,hx,_⟩ := patch_at hb t hi hs
    obtain ⟨b,_,hb'⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=𝓡∂ 3) x).mem_iff.mp
      (h.opened.mem_nhds hx)
    refine ⟨{y | b y = 1},b.eventuallyEq_one,fun f hf ht => ?_⟩
    exact h.tested hf (η:=b) ⟨b.contMDiff,fun y => ⟨b.nonneg,b.le_one⟩⟩
      b.hasCompactSupport hb' (fun _ h => ht h)
  have hc : IsClosed ((jointTrace d e W hb).surface t) :=
    (jointTrace d e W hb).incidence.preimage (continuous_id.prodMk (continuous_const (y:=t)))
  obtain ⟨b,_,hb'⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=𝓡∂ 3) x).mem_iff.mp
    (hc.isOpen_compl.mem_nhds hs)
  refine ⟨{y | b y = 1},b.eventuallyEq_one,fun f hf ht => ?_⟩
  exact empty_test hb t hf (η:=b) ⟨b.contMDiff,fun y => ⟨b.nonneg,b.le_one⟩⟩
    b.hasCompactSupport (fun _ h => ht h)
    (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hb' h hy)
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
