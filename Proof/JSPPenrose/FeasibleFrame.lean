import JSPPenrose.FeasibleScore

/-! A fixed sphere in any coordinate frame suffices to test the full dominant energy condition. -/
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

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

open Patch
variable {c : X → E} {u : E}

def StrictAt (d : SmoothInitialData X) (x : X) :=
  Real.sqrt (d.intrinsicMomentumNormSq x) < d.intrinsicEnergyDensity x

omit [T2Space X] in
lemma strict_of_score (W : SpatialTangent x) (hW : W ≠ 0)
    (h : ∀ v : SpatialTangent x, v ≠ 0 → 0 < score d x v) :
    StrictAt d x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let : CompleteSpace (SpatialTangent x) := FiniteDimensional.completeSpace ℝ (SpatialTangent x)
  change Real.sqrt (‖d.momentumCovector x‖^2) < d.intrinsicEnergyDensity x
  rw [Real.sqrt_sq (norm_nonneg (d.momentumCovector x))]
  let v := (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm (d.momentumCovector x)
  have hv : ‖v‖ = ‖d.momentumCovector x‖ :=
    (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm.norm_map _
  by_cases hj : v = 0
  · have hJ : d.momentumCovector x = 0 :=
      (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm.injective
        (hj.trans (map_zero _).symm)
    rw [← hv,hj,norm_zero]
    simpa only [score,hJ,zero_apply,add_zero,
      mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2)] using h W hW
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hj
  have hh := h (-v) (neg_ne_zero.mpr (norm_pos_iff.mp hp))
  have he : d.momentumCovector x v = ‖v‖^2 := by
    rw [← InnerProductSpace.toDual_symm_apply,← real_inner_self_eq_norm_sq]
  have hl : lengthAt d x (-v) = ‖v‖ := by
    change Real.sqrt (inner ℝ (-v) (-v)) = _
    rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),norm_neg]
  have hu : d.momentumCovector x (unitAt d x (-v)) = - ‖v‖ := by
    rw [unitAt,hl,map_smul,map_neg,smul_eq_mul,he]
    field_simp
  rw [score,hu] at hh
  linarith only [hh,hv]

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma axes_ne_zero (h : Coordinate c x) (hu : u ≠ 0) : axes c u x ≠ 0 := by
  intro he
  apply hu
  rw [← h.axes_right u,he,map_zero]

omit [T2Space X] in
theorem strict_of_frame (h : Coordinate c x)
    (hs : ∀ u ∈ sphere (0:E) 1, 0 < score d x (axes c u x)) :
    StrictAt d x := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  apply strict_of_score _ (axes_ne_zero h hv)
  intro w hw
  let z : E := diff c x w
  have hz : z ≠ 0 := fun eq => hw (h.invertible.injective (eq.trans (map_zero _).symm))
  have ht := norm_pos_iff.mpr hz
  have hn : ‖z‖⁻¹ • z ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      inv_mul_cancel₀ ht.ne']
  have hm : axes c (‖z‖⁻¹ • z) x = ‖z‖⁻¹ • w := by
    apply h.invertible.injective
    rw [h.axes_right,map_smul]
  simpa only [hm,score_smul d (inv_pos.mpr ht)] using hs _ hn

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
