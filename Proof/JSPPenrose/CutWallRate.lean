import JSPPenrose.CutTiltIntegral
import JSPPenrose.RestDefiningFunction

/-! The localized tangent rate is a smooth scalar supported in the cutoff and has the expected trace on a unit wall cutoff. -/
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


open Twist
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

open SmoothInitialData SmoothFlow FiberBundle Module

omit [T2Space X] in
lemma level_support (D : SmoothInitialData X) (A : Operator X) (g f : X → ℝ) :
    tsupport (onLevel D A g f) ⊆ tsupport f := tsupport_mul_subset_left

lemma level_smooth (D : SmoothInitialData X) (ha : SmoothOp A) (hg : C∞ g) (hf : C∞ f)
    (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0) : C∞ (onLevel D A g f) := by
  have hv : Regular (D.gradient g) := fun y => D.gradient_smooth (hg y)
  have hp := pair_reg D (ha _ hv) hv
  intro x
  by_cases hx : x ∈ tsupport f
  · have h₀ : 0 < speed D g x := D.gradient_norm_pos (hr x hx)
    have hi := (speed_at D hg (hr x hx)).inv₀ h₀.ne'
    have hs := (hf x).mul (((trace_reg D ha) x).sub (hi.mul (hi.mul (hp x))))
    apply hs.congr_of_eventuallyEq
    filter_upwards with y
    simp only [onLevel,rateAt,SmoothInitialData.unitGradient,map_smul,smul_apply,smul_eq_mul,
      Pi.mul_apply,pair,applyField,speed]
  apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport (mt (fun h => level_support D A g f h) hy)

lemma level_wall (hg : BoundaryHeight d g) (A : Operator X)
    (hs : ∀ x ∈ (𝓡∂ 3).boundary X, f x = 1) :
    (∫ x in (𝓡∂ 3).boundary X, onLevel d A g f x ∂d.surfaceAreaMeasure) =
      cutFirst d A d.boundarySurface := by
  rw [field_cut d d.boundarySurface d.boundaryUnitNormal]
  refine setIntegral_congr_fun d.compact_boundary.measurableSet ?_
  intro x hx
  have hn : d.unitGradient g x = d.boundaryUnitNormal.value ⟨x,hx⟩ := hg.normal ⟨x,hx⟩
  rw [onLevel,field,hs x hx,one_mul,hn,surfaceNormalExtension,dite_eq_left (show x ∈ d.boundarySurface.carrier from hx)]
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
