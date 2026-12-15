import JSPPenrose.CutRisingPositive
import JSPPenrose.CutJointChargeTest
import JSPPenrose.CutJointPatch
import JSPPenrose.CutJointSupport
import JSPPenrose.CutWallCharge

/-! The joint measure augmented by the fixed wall area charges exactly the prescribed surface. -/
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


variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

theorem charges_inside (t : joint d e W) (hi : (𝓡∂ 3).IsInteriorPoint x)
    (hs : x ∈ (jointTrace d e W hb).surface t) (V : Set X) (hv : V ∈ 𝓝 x) :
    0 < μ t V := by
  obtain ⟨g,U,h,hx,hz⟩ := patch_at hb t hi hs
  obtain ⟨b,_,hb'⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=𝓡∂ 3) x).mem_iff.mp
    (inter_mem (h.opened.mem_nhds hx) hv)
  have ht : tsupport b ⊆ U := fun _ hy => (hb' hy).1
  have hη : SmoothUnit (b : X → ℝ) := ⟨b.contMDiff,fun y => ⟨b.nonneg,b.le_one⟩⟩
  obtain ⟨k,hk⟩ := Rising.positive_integral h.matches_level (measurable hb t)
    ((jointTrace_interior hb t hi).mp hs).1 h.smooth hz hη b.hasCompactSupport ht
    (fun y hy => h.regular y (ht hy)) b.eq_one
  have hS : tsupport (Rising.test g b k) ⊆ tsupport b := tsupport_mul_subset_right
  exact charge_test hb t h.smooth (Rising.test_smooth h.smooth b.contMDiff k)
    (fun _ => mul_nonneg (Rising.nonneg _) b.nonneg)
    (b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hS)
    ((hS.trans ht).trans h.interior) (fun _ hy => (hb' (hS hy)).2) hk

theorem charged (t : joint d e W) (x : X) (hs : x ∈ (jointTrace d e W hb).surface t)
    (V : Set X) (hv : V ∈ 𝓝 x) : 0 < withWall t V := by
  by_cases hx : x ∈ (𝓡∂ 3).boundary X
  · exact charges_wall t hx V hv
  rw [withWall,add_apply]
  exact (charges_inside hb t (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
    hs V hv).trans_le le_self_add

theorem supported (t : joint d e W) :
    ∀ᵐ x ∂withWall t, x ∈ (jointTrace d e W hb).surface t := by
  rw [withWall,ae_add_measure_iff]
  refine ⟨carried hb t,?_⟩
  filter_upwards [ae_restrict_mem d.compact_boundary.measurableSet] with x hx
  rw [jointTrace_surface]
  exact .inr hx
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
