import JSPPenrose.CurveSuperposition

/-! Integration on a fixed interval as a continuous linear operator, including time rescaling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Time := Icc (-1 : ℝ) 1
def cut := Set.projIcc (-1:ℝ) 1 (by norm_num)
lemma cut_cont : Continuous cut := continuous_projIcc

lemma cut_val {s : ℝ} (hs : |s| ≤ 1) : (cut s).val = s := by
  rw [cut,projIcc_of_mem _ (abs_le.mp hs)]

lemma cut_sub (s : Time) : cut s = s :=
  Subtype.ext (cut_val (abs_le.mpr s.property))

def past (u : C(Time,E)) (s : ℝ) := ∫ t in (0:ℝ)..s, u (cut t)

lemma past_cont (u : C(Time,E)) : Continuous (past u) :=
  intervalIntegral.continuous_primitive (fun a b => (u.continuous.comp cut_cont).intervalIntegrable a b) _

def primitiveL : C(Time,E) →L[ℝ] C(Time,E) :=
  LinearMap.mkContinuous ({
    toFun := fun u => ⟨fun t => past u t, (past_cont u).comp continuous_subtype_val⟩
    map_add' := by
      intro u v
      ext t
      exact intervalIntegral.integral_add
        ((u.continuous.comp cut_cont).intervalIntegrable _ _)
        ((v.continuous.comp cut_cont).intervalIntegrable _ _)
    map_smul' := by
      intro a u
      ext t
      exact intervalIntegral.integral_smul a (fun s => u (cut s)) } :
    C(Time,E) →ₗ[ℝ] C(Time,E)) 1 (by
      intro u
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro t
      change ‖past u t‖ ≤ ‖u‖
      exact (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s => u (cut s)) (fun s _ => u.norm_coe_le_norm (cut s))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (by rw [sub_zero]; exact abs_le.mpr t.property)))

def shrink (a : ℝ) (u : C(Time,E)) : C(Time,E) :=
  ⟨fun t => u (cut (a*t.val)),u.continuous.comp (cut_cont.comp
    (continuous_const.mul continuous_subtype_val))⟩

lemma past_shrink (a : ℝ) (t : Time) (u : C(Time,E)) :
    a • past (shrink a u) t = past u (a*t.val) := by
  unfold past
  have ht : (∫ r in (0:ℝ)..t.val, shrink a u (cut r)) =
      ∫ r in (0:ℝ)..t.val, u (cut (a*r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : |r| ≤ 1 := by
      change min 0 t.val ≤ r ∧ r ≤ max 0 t.val at hr
      exact abs_le.mpr ⟨(le_min (by norm_num) t.property.1).trans hr.1,
        hr.2.trans (max_le (by norm_num) t.property.2)⟩
    change u (cut (a*(cut r).val)) = _
    rw [cut_val hr']
  rw [ht]
  simpa only [mul_zero] using intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := t.val) (fun r => u (cut r)) a

lemma past_deriv [CompleteSpace E] (u : C(Time,E)) (s : ℝ) :
    HasDerivAt (past u) (u (cut s)) s := by
  have hc := u.continuous.comp cut_cont
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
