import JSPPenrose.AMOuterPunctureConnected
import JSPPenrose.AMOuterPunctureEstimates

/-! Regular small spheres give connected sections with the appropriate expansion sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

namespace Puncture

variable (B : Seed d c g)
include B

theorem Seed.cut (hi : ∀ p : X, (I₃).IsInteriorPoint p)
    (ha : 0 < a) (ha' : a < 1) (he : ∀ p, g p = a → Estimates d g p) :
    ∃ P : Section X, P.f = fun p => g p - a := by
  have hs : C∞ (fun p => g p - a) := B.smooth.sub contMDiff_const
  refine ⟨⟨_,hs,⟨fun p _ => hi _,fun p h => (h (hi _)).elim⟩,?_,?_⟩,rfl⟩
  · intro p hp
    have hz := sub_eq_zero.mp hp
    have hr := (he p hz).regular (hz.symm ▸ ha)
    rw [Ne,← d.gradient_eq_zero_iff]
    rw [d.gradient_sub_const g B.smooth a p,d.gradient_eq_zero_iff]
    exact hr
  · apply B.support.of_isClosed_subset (isClosed_le hs.continuous continuous_const)
    intro p hp
    apply subset_closure
    exact sub_ne_zero.mpr ((sub_nonpos.mp hp).trans_lt ha').ne'

theorem Seed.profile [ConnectedSpace X] (hi : ∀ p : X, (I₃).IsInteriorPoint p) :
    Nonempty (BallProfile d) := by
  refine ⟨⟨g,B.smooth,B.unit,B.support,?_,?_⟩⟩
  · filter_upwards [B.estimates] with a h
    intro p hp
    have ht := h p hp
    exact ⟨ht.lap,hp ▸ ht.lower,hp ▸ ht.upper,ht.covector⟩
  · filter_upwards [B.estimates,B.level_connected,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with a he hl ha ha'
    obtain ⟨P,hP⟩ := B.cut hi ha ha' he
    have hconn : IsConnected {p | P.f p = 0} := by
      simp only [hP,sub_eq_zero]
      exact hl
    obtain ⟨hc,hb⟩ := connected P hconn
    refine ⟨P,hP,hc,hb,?_⟩
    intro p hp
    rw [hP,d.levelMeanCurvature_sub_const g B.smooth,d.levelTensorTrace_sub_const g B.smooth]
    exact (he p hp).expand (hp.symm ▸ ha)

end Puncture

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
