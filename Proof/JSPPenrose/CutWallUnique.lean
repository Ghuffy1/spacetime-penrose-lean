import JSPPenrose.CutWallAction

/-! Every joint record of an empty swept region is the same wall variation, including all adapted operator tests. -/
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


variable [ConnectedSpace X] {hb : ((𝓡∂ 3).boundary X).Nonempty}

open SmoothInitialData


open Mixed Directions

lemma AtWall.no_mass (h : AtWall hb t) : t.val.1 = 0 := by
  funext n
  have ha : ∀ᵐ x ∂d.volume, flag (region hb t) x = 0 := by
    have hn : ∀ᵐ x ∂d.volume, x ∉ region hb t := by
      simp only [ae_iff,not_not]
      exact h.empty
    exact hn.mono fun x hx => indicator_of_notMem hx _
  change (JointIndex hb t).val n = 0
  rw [← norm_eq_zero,Cuts.Index.mass_eq]
  exact integral_eq_zero_of_ae (ae_restrict_of_ae ha)

theorem AtWall.unique (hs : AtWall hb s) (ht : AtWall hb t) : s = t := by
  apply Subtype.ext
  refine Prod.ext (hs.no_mass.trans ht.no_mass.symm) ?_
  funext A
  exact (hs.all_tests A).trans (ht.all_tests A).symm

theorem AtWall.zero (h : AtWall hb t) : ZeroOnSeam t (action d e W) := by
  intro A ha
  rw [h.all_tests A,field_cut d d.boundarySurface d.boundaryUnitNormal]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have he : project d A x = 0 := project_zero d ha ⟨x,hx⟩
  simp only [field,rateAt,Dust.trace,he,Dust.tr_nil,zero_apply,map_zero,sub_zero]

theorem AtWall.conformal (h : AtWall hb t) : AtSeam d t (action d e W) := by
  intro f hf hc
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  rw [h.action_eq (conformal_test d hf (M:=B) hB),cutFirst,first,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change tangent d.boundarySurface.embedded d z (Conformal.metric f) =
    4 * f (d.boundarySurface.embedded.map z)
  simp only [tangent,Conformal.metric_apply,map_smul,smul_apply,smul_eq_mul,diag]
  ring
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
