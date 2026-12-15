import JSPPenrose.JetIntegralEquation

/-! Changing the time parameter in the linear integral equation on the unit interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 256
local notation "I" => Set.Icc (0:ℝ) 1
local notation "π₁" => Set.projIcc (0:ℝ) 1 zero_le_one

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma path_mul (a b : C(I,A)) (s : ℝ) : path (a*b) s = path a s * path b s := rfl

omit [CompleteSpace A] in
lemma prim_scale (f g : C(I,A)) (t : I) (h : ∀ r : I, g r = t.val • path f (r.val * t.val))
    (s : I) : prim g s = prim f (s.val * t.val) := by
  unfold prim
  have he : EqOn (path g) (fun r => t.val • path f (r * t.val)) (uIcc (0:ℝ) s.val) := by
    rw [uIcc_of_le s.property.1]
    intro r hr
    let p : I := ⟨r,hr.1,hr.2.trans s.property.2⟩
    exact (path_apply g p).trans (h p)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_right,zero_mul]

lemma reparam {a b : C(I,A)} (ha : (volterra a).IsInvertible)
    (hb : (volterra b).IsInvertible)
    (t : I) (h : ∀ r : I, b r = t.val • path a (r.val * t.val)) :
    fundamental b ⟨1,zero_le_one,le_rfl⟩ = fundamental a t := by
  let g : C(I,A) := ⟨fun r => path (fundamental a) (r.val*t.val),
    (path_cont _).comp (continuous_subtype_val.mul continuous_const)⟩
  have hk : fundamental b = g := by
    apply hb.inverse_apply_eq.mpr
    ext s
    rw [volterra_apply,ContinuousMap.one_apply,eq_sub_iff_add_eq,prim_scale (a * fundamental a) _ t]
    · let p : I := ⟨s.val*t.val,mul_nonneg s.property.1 t.property.1,
        (mul_le_of_le_one_right s.property.1 t.property.2).trans s.property.2⟩
      exact (equation ha p).symm.trans (path_apply (fundamental a) p).symm
    intro r
    rw [ContinuousMap.mul_apply,h r,path_mul,smul_mul_assoc]
    rfl
  rw [hk]
  change path (fundamental a) (1*t.val) = _
  rw [one_mul,path_apply]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
