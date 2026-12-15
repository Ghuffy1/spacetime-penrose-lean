import JSPPenrose.FluxCutoff

/-! Shrinking one-sided annular averages recover the charge at every continuity radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JSPPenrose.FluxCutoff
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

theorem limit_average {a R : ℝ} (ha : a < R) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi a)) :
    Tendsto (fun d : ℝ => ∫ t in Icc R (R+d), kernel R d t * f t) (𝓝[>] 0) (𝓝 (f R)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,ho⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (isOpen_Ioi.mem_nhds ha))
    (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with d hd hd'
  change 0 < d at hd
  change d < δ at hd'
  have target : Icc R (R+d) ⊆ Ioi a := fun _ h => ha.trans_le h.1
  have hk : IntegrableOn (kernel R d) (Icc R (R+d)) := (kernel_continuous R d).integrableOn_Icc (a:=R) (b:=R+d)
  have hki : IntegrableOn (fun t => kernel R d t * f t) (Icc R (R+d)) :=
    ((kernel_continuous R d).continuousOn.mul (hf.mono target)).integrableOn_compact isCompact_Icc
  have point (t : ℝ) (ht : t ∈ Icc R (R+d)) : f R - ε/2 ≤ f t ∧ f t ≤ f R + ε/2 := by
    have h := ho (x:=t) (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
                            linarith only [ht.2,hd'])
    rw [Real.dist_eq] at h
    exact ⟨by linarith only [(abs_lt.mp h).1],by linarith only [(abs_lt.mp h).2]⟩
  have low := setIntegral_mono_on (hk.mul_const (f R - ε/2)) hki measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (point t ht).1 (kernel_nonneg hd R t))
  have high := setIntegral_mono_on hki (hk.mul_const (f R + ε/2)) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_left (point t ht).2 (kernel_nonneg hd R t))
  rw [integral_mul_const,kernel_mass hd,one_mul] at low high
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [low,high,he]

end JSPPenrose.FluxCutoff
