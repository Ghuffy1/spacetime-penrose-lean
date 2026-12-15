import JSPPenrose.NullParallelSupport
import JSPPenrose.AMOuterCoframeFinal

/-! Zero invariant mass implies the vanishing of all four charges and gives the ambient Minkowski coframe. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open Twist Moments.Velocity.Mixed SmoothFlow
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "𝐶" => e.toSmoothCoordinateChart
variable {w : SpatialPoint}

namespace EmptyData
variable (S : EmptyData d e)
include S

theorem vanishing (hm : q.mass = 0) : q.energy = 0 ∧ q.momentum = 0 := by
  have hp := S.energy_bound q
  have hE : ‖q.momentum‖ = q.energy := by
    refine le_antisymm hp ?_
    by_contra! hlt
    have h₀ : 0 < q.energy ^ 2 - ‖q.momentum‖ ^ 2 := by
      rw [sq_sub_sq]
      exact mul_pos (by linarith [norm_nonneg q.momentum]) (sub_pos.mpr hlt)
    exact (Real.sqrt_pos.mpr h₀).ne' hm
  by_cases hz : q.momentum = 0
  · exact ⟨by rw [← hE,hz,norm_zero],hz⟩
  have hn : 0 < ‖q.momentum‖ := norm_pos_iff.mpr hz
  let w := -(‖q.momentum‖⁻¹ • q.momentum)
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hs : q.energy + ⟪w,q.momentum⟫ = 0 := by
    unfold w
    rw [inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq,← hE]
    field_simp
    ring
  have he := (S.support hw hs).1
  exact absurd (hE.trans he) hn.ne'

theorem frame (hm : q.mass = 0) : Nonempty (Coframe e d) := by
  obtain ⟨he,hp⟩ := S.vanishing hm
  apply coframe ⟨S.decay,S.core⟩ S.empty
  intro w hw
  exact (S.support (q:=q) hw (by rw [he,hp,inner_zero_right,add_zero])).2

end EmptyData
end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
