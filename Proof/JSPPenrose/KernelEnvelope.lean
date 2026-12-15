module
public import WeakGradientIdentity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet.LocalTestKernel
open Set Metric MeasureTheory Filter
open scoped Topology
variable {r L : ℝ}

/-- Pointwise domination survives smoothing, even for a source which can jump
on a reflecting hypersurface. Its values on a null set do not enter. -/
theorem abs_avg_le_of_ae_bound (K : LocalTestKernel r L) (x : SpatialPoint)
    (f : SpatialPoint → ℝ) (c : ℝ)
    (h : ∀ᵐ y ∂volume, y∈closedBall x r → |f y|≤c) : |K.avg f x|≤c := by
  let q := fun y => K.toFun (x-y)
  have hq : Continuous q := K.smooth.continuous.comp (continuous_const.sub continuous_id)
  have hs := K.reflected_support x
  have hm : ∫ y, q y=1 := (integral_sub_left_eq_self K.toFun volume x).trans K.mass
  have hi : Integrable q := hq.integrable_of_hasCompactSupport
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs)
  have hh : ∀ᵐ y ∂volume, ‖f y*q y‖ ≤ c*q y := by
    filter_upwards [h] with y hy
    by_cases hb : y∈closedBall x r
    · simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤q y from K.nonneg _)]
      exact mul_le_mul_of_nonneg_right (hy hb) (K.nonneg _)
    · rw [show q y=0 from image_eq_zero_of_notMem_tsupport (fun hy' => hb (hs hy'))]
      simp
  have hI := norm_integral_le_of_norm_le (hi.const_mul c) hh
  rw [integral_const_mul,hm,mul_one] at hI
  exact hI

/-- An almost-everywhere continuous envelope on a larger ball bounds the
averaged load by the *unsmoothed* envelope, to any accuracy on a smaller ball.
The threshold depends on the individual envelope, while the error is prescribed. -/
theorem radius_for_continuous_envelope (center : SpatialPoint) (R : ℝ) (hR : 0<R)
    (G : SpatialPoint → ℝ) (hG : ContinuousOn G (closedBall center (2*R)))
    (e : ℝ) (he : 0<e) : ∃ d>0, ∀ {r L : ℝ}, r<d → ∀ (K : LocalTestKernel r L)
    (f : SpatialPoint → ℝ), (∀ᵐ y ∂volume, y∈closedBall center (2*R) → |f y|≤G y) →
    ∀ x∈closedBall center R, |K.avg f x|≤G x+e := by
  obtain ⟨s,hs,hosc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall center (2*R)).uniformContinuousOn_of_continuous hG) e he
  refine ⟨min R s,lt_min hR hs,?_⟩
  intro r L hr K f hf x hx
  apply K.abs_avg_le_of_ae_bound
  filter_upwards [hf] with y hy hball
  have hd := mem_closedBall.mp hball
  have hx' : x∈closedBall center (2*R) := closedBall_subset_closedBall (by linarith) hx
  have hy' : y∈closedBall center (2*R) := mem_closedBall.mpr
    ((dist_triangle y x center).trans (by linarith only [hd,mem_closedBall.mp hx,hr.trans_le (min_le_left R s)]))
  have hosc' := hosc y hy' x hx' (hd.trans_lt (hr.trans_le (min_le_right R s)))
  have habs : |G y-G x|<e := by simpa only [Real.dist_eq] using hosc'
  exact (hy hy').trans (by linarith only [(abs_lt.mp habs).2])

end JSPPenrose.FixedProfileJet.LocalTestKernel
#print axioms JSPPenrose.FixedProfileJet.LocalTestKernel.radius_for_continuous_envelope

