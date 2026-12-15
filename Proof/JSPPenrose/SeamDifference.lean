import JSPPenrose.CurveFlowGerm

/-! A smooth vector-valued divided difference along a line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

open ContinuousLinearMap
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option synthInstance.maxHeartbeats 140000
variable {x : E}

theorem global_rep [HasContDiffBump E] {f : E → F} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨fun y => b y • f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      have hy' : y ∈ ball x r := (mem_closedBall.mp hy).trans_lt (half_lt_self hr)
      exact b.contDiffAt.smul (hs hy')
    · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [hy, Pi.one_apply, one_smul]

def homotopy (d : E →L[ℝ] ℝ) (e : E) (x : E) : C(Time,E) :=
  ContinuousMap.const Time x + d x • (⟨fun a => (a.val - 1) • e,
    (continuous_subtype_val.sub continuous_const).smul continuous_const⟩ : C(Time,E))

lemma homotopy_smooth (d : E →L[ℝ] ℝ) (e : E) :
    ContDiff ℝ ∞ (homotopy d e) :=
  (ContinuousLinearMap.const ℝ Time).contDiff.add (d.contDiff.smul contDiff_const)

variable {f : E → F}

lemma smooth_difference [CompleteSpace F] (hf : ContDiff ℝ ∞ f)
    (d : E →L[ℝ] ℝ) (e : E) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, f x - f (x - d x • e) = d x • g x := by
  let D := fun y => fderiv ℝ f y e
  have hd : ContDiff ℝ ∞ D :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let H := fun y => lift Time D hd.continuous (homotopy d e y)
  have hh : ContDiff ℝ ∞ H := (lift_smooth hd).comp (homotopy_smooth d e)
  refine ⟨fun y => past (H y) 1,(ContinuousMap.evalCLM ℝ (M := F) finish).contDiff.comp
    ((primitiveL (E := F)).contDiff.comp hh),?_⟩
  intro y
  let L := fun t : ℝ => y + (d y) • ((t-1) • e)
  have hl (t : ℝ) : HasDerivAt L (d y • e) t := by
    simpa [L] using (((hasDerivAt_id' t).sub_const 1).smul_const e |>.const_smul (d y) |>.const_add y)
  have hi (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ L) (d y • H y (cut t)) t := by
    have ha : |t| ≤ 1 := by rw [uIcc_of_le (by norm_num)] at ht; exact abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have h0 : (homotopy d e y) (cut t) = L t := by
      change y + d y • (((cut t).val - 1) • e) = _
      rw [cut_val ha]
    have he : H y (cut t) = fderiv ℝ f (L t) e := congrArg D h0
    rw [he,← map_smul]
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt hi
    ((continuous_const.smul ((H y).continuous.comp cut_cont)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at hu
  simpa [past,L,sub_eq_add_neg] using hu.symm

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
