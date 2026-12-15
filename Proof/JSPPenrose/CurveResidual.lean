import JSPPenrose.CurveIntegral
import JSPPenrose.CurveImplicit

/-! Local smooth dependence of a path solving the rescaled integral equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f : E → E}

def integralOp (f : E → E) (hf : Continuous f) (u : C(Time,E)) : C(Time,E) :=
  primitiveL (lift Time f hf u)

def residual (f : E → E) (hf : Continuous f) (z : (E × ℝ) × C(Time,E)) :=
  z.2 - (ContinuousMap.const Time z.1.1 + z.1.2 • integralOp f hf z.2)

lemma residual_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (residual f hf.continuous) := by
  have hi : ContDiff ℝ ∞ (integralOp f hf.continuous) :=
    (primitiveL (E := E)).contDiff.comp (lift_smooth (D := Time) hf)
  exact contDiff_snd.sub (((ContinuousLinearMap.const ℝ Time).contDiff.comp
    (contDiff_fst.comp contDiff_fst)).add ((contDiff_snd.comp contDiff_fst).smul
      (hi.comp contDiff_snd)))

lemma residual_iff (hf : Continuous f) (x : E) (t : ℝ) (u : C(Time,E)) :
    residual f hf ((x,t),u) = 0 ↔
      ∀ r : Time, u r = x + t • past (lift Time f hf u) r := by
  unfold residual
  rw [sub_eq_zero]
  exact ⟨fun h r => DFunLike.congr_fun h r, fun h => ContinuousMap.ext h⟩

lemma residual_scale (hf : Continuous f) {x : E} {t : ℝ} {u : C(Time,E)}
    (h : residual f hf ((x,t),u) = 0) (a : Time) :
    residual f hf ((x,t*a.val),shrink a u) = 0 := by
  rw [residual_iff]
  intro r
  have ha : |a.val * r.val| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr r.property)).trans (abs_le.mpr a.property)
  have hr := (residual_iff hf x t u).mp h (cut (a.val*r.val))
  rw [cut_val ha] at hr
  rw [mul_smul]
  change _ = x + t • (a.val • past (shrink a (lift Time f hf u)) r)
  rw [past_shrink]
  exact hr

omit [NormedSpace ℝ E] in
lemma scale_dist (x y : E) (t : ℝ) (v : C(Time,E)) (a : Time) :
    dist ((y,t*a.val),shrink a v) ((x,0),ContinuousMap.const Time x) ≤
      dist ((y,t),v) ((x,0),ContinuousMap.const Time x) := by
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
  refine max_le_max (max_le_max le_rfl ?_) ?_
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr a.property)
  · rw [dist_eq_norm,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro r
    exact (v - ContinuousMap.const Time x).norm_coe_le_norm (cut (a.val*r.val))

theorem paths [CompleteSpace E] (hf : ContDiff ℝ ∞ f) (x : E) :
    ∃ g : E × ℝ → C(Time,E), g (x,0) = ContinuousMap.const Time x ∧
      ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ ∞ g z ∧
        residual f hf.continuous (z,g z) = 0 ∧
        ∀ a : Time, g (z.1,z.2*a.val) = shrink a (g z) := by
  let p : E × ℝ := (x,0)
  let u := ContinuousMap.const Time x
  have h : ∀ v, residual f hf.continuous (p,v) = v - u := by
    intro v
    simp [residual,p,u]
  obtain ⟨g,hg,hg',hu⟩ := implicit_smooth h (residual_smooth hf)
  have hc : Tendsto (fun z => (z,g z)) (𝓝 p) (𝓝 (p,u)) := by
    rw [← hg]
    exact tendsto_id.prodMk_nhds (hg'.self_of_nhds.1.continuousAt.tendsto)
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨g,hg,?_⟩
  filter_upwards [hg',hc (ball_mem_nhds _ hd)] with z hz hv
  refine ⟨hz.1,hz.2,fun a => ?_⟩
  have ht := (scale_dist x z.1 z.2 (g z) a).trans_lt (show
    dist ((z.1,z.2),g z) ((x,0),u) < δ from hv)
  exact hb (mem_ball.mpr ht) (residual_scale hf.continuous hz.2 a)

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
