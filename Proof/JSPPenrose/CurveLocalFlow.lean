import JSPPenrose.CurveResidual

/-! A smooth local flow for an autonomous differential equation in Banach space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E] {f : E → E}

def finish : Time := ⟨1,by norm_num⟩

def run (g : E × ℝ → C(Time,E)) (z : E × ℝ) := g z finish

lemma evolve (hf : Continuous f) (g : E × ℝ → C(Time,E)) (y : E) {b : ℝ} (hb : 0 < b)
    (h : residual f hf ((y,b),g (y,b)) = 0)
    (ha : ∀ a : Time, g (y,b*a.val) = shrink a (g (y,b)))
    {t : ℝ} (ht : |t| < b) :
    HasDerivAt (fun r => run g (y,r)) (f (run g (y,t))) t := by
  let u := g (y,b)
  let v := lift Time f hf u
  have eq (r : ℝ) (hr : |r| < b) : run g (y,r) = u (cut (r/b)) := by
    have hj : |r/b| ≤ 1 := by
      rw [abs_div,abs_of_pos hb,div_le_one hb]
      exact hr.le
    have he := ha (cut (r/b))
    rw [cut_val hj, mul_div_cancel₀ _ hb.ne'] at he
    change g (y,r) finish = _
    rw [he]
    change u (cut ((r/b)* (1:ℝ))) = _
    rw [mul_one]
  have hg : (fun r => run g (y,r)) =ᶠ[𝓝 t] (fun r => y + b • past v (r/b)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with r hr
    have hj : |r/b| ≤ 1 := by
      rw [abs_div,abs_of_pos hb,div_le_one hb]
      exact (show |r| < b from hr).le
    rw [eq r hr]
    have he := (residual_iff hf y b u).mp h (cut (r/b))
    rw [cut_val hj] at he
    exact he
  have hd := (((past_deriv v (t/b)).scomp t ((hasDerivAt_id' t).div_const b)).const_smul b
    ).const_add y
  rw [smul_smul, mul_one_div_cancel hb.ne', one_smul] at hd
  rw [eq t ht]
  exact hd.congr_of_eventuallyEq hg

theorem local_flow (hf : ContDiff ℝ ∞ f) (x : E) :
    ∃ Φ : E × ℝ → E, Φ (x,0) = x ∧
      ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ ∞ Φ z ∧ Φ (z.1,0) = z.1 ∧
        HasDerivAt (fun t => Φ (z.1,t)) (f (Φ z)) z.2 := by
  obtain ⟨g,hg,hv⟩ := paths hf x
  obtain ⟨δ,hd,hu⟩ := Metric.mem_nhds_iff.mp hv
  let b := δ/2
  have hb : 0 < b := half_pos hd
  have hb' : b < δ := half_lt_self hd
  refine ⟨run g, DFunLike.congr_fun hg finish, ?_⟩
  filter_upwards [ball_mem_nhds (x,(0:ℝ)) hb] with z hz
  rcases z with ⟨y,t⟩
  simp only [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hz
  have h₁ := hu (show (y,t) ∈ ball (x,(0:ℝ)) δ from by
    simpa only [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] using
      And.intro (hz.1.trans hb') (hz.2.trans hb'))
  have h₂ := hu (show (y,b) ∈ ball (x,(0:ℝ)) δ from by
    simpa only [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hb] using
      And.intro (hz.1.trans hb') hb')
  have h₃ := hu (show (y,0) ∈ ball (x,(0:ℝ)) δ from by
    simp [Prod.dist_eq,hz.1.trans hb'])
  refine ⟨(ContinuousMap.evalCLM ℝ (M := E) finish).contDiff.contDiffAt.comp (y,t) h₁.1, ?_,
    evolve hf.continuous g y hb h₂.2.1 h₂.2.2 hz.2⟩
  have he := (residual_iff hf.continuous y 0 (g (y,0))).mp h₃.2.1 finish
  rw [zero_smul, add_zero] at he
  exact he

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
