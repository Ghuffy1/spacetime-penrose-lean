import JSPPenrose.JetLift
import JSPPenrose.VariationState

/-! Turning bounded weighted coordinate samples into order zero actions on compact sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation.State
open JetRegularity

variable {ι K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ι → ℝ}
    (M : State ι) (z : ι → E)

def observe (M : State ι) (z : ι → E) (b : ι → ℝ) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun g := M.L (fun i => b i * g (z i))
  map_add' := by
    intro f g
    rw [← map_add]
    apply congrArg M.L
    funext
    simp [mul_add]
  map_smul' := by
    intro c g
    rw [RingHom.id_apply,← map_smul]
    apply congrArg M.L
    funext
    simp [mul_left_comm]

theorem observation (p : C(K,E)) [Nonempty K] (hb : Bdd b)
    (hz : ∀ i, b i ≠ 0 → z i ∈ Set.range p) :
    Nonempty (ValueAction p (M.observe z b)) := by
  classical
  obtain ⟨c,hc⟩ := hb
  let y := Function.invFun p ∘ z
  let L : C(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => M.L (fun i => b i * f (y i))
      map_add' := by
        intro f g
        rw [← map_add]
        apply congrArg M.L
        funext
        simp [mul_add]
      map_smul' := by
        intro a g
        rw [RingHom.id_apply,← map_smul]
        apply congrArg M.L
        funext
        simp [mul_left_comm] }
  have hL : ∀ f, ‖L f‖ ≤ (c * M.mass) * ‖f‖ := by
    intro f
    rw [Real.norm_eq_abs,mul_right_comm]
    apply M.bound
    intro i
    rw [abs_mul,← Real.norm_eq_abs (f (y i))]
    exact mul_le_mul (hc i) (f.norm_coe_le_norm _) (norm_nonneg _) ((abs_nonneg _).trans (hc i))
  refine ⟨L.mkContinuous _ hL,?_⟩
  intro g hg
  change M.L (fun i => b i * g (z i)) = M.L (fun i => b i * g (p (y i)))
  apply congrArg M.L
  funext i
  by_cases h : b i = 0
  · rw [h,zero_mul,zero_mul]
  rw [show p (y i) = z i from Function.invFun_eq (hz i h)]

end Robinson.Separation.State

end JSPPenrose.FixedProfileJet.ExhaustionData
