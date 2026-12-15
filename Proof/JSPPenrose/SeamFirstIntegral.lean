import JSPPenrose.SeamDivision

/-! Smooth extension of a first integral by flowing a short positive time into an open half-domain. -/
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

lemma zero_on_segment {f : ℝ → F} {b : ℝ} (hb : 0 < b)
    (h : ∀ t ∈ Icc 0 b, HasDerivAt f 0 t) : f 0 = f b := by
  have hd (t) (ht : t ∈ Icc 0 b) : HasFDerivAt f (0 : ℝ →L[ℝ] F) t := by
    simpa using (h t ht).hasFDerivAt
  have he := (convex_Icc (𝕜 := ℝ) (0:ℝ) b).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hd t ht).differentiableAt)
    (C := 0) (fun t ht => by rw [(hd t ht).fderiv,norm_zero])
    (right_mem_Icc.mpr hb.le) (left_mem_Icc.mpr hb.le)
  simpa [sub_eq_zero] using he

variable [CompleteSpace E] {W : E → E} {T : E → ℝ} {f : E → F}

/-- A fixed small forward step enters the positive side for an entire
neighborhood and preserves each first integral on the positive side. -/
theorem extend_invariant (hW : ContDiff ℝ ∞ W) (hx : T x = 0)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ T y ∧ 0 < fderiv ℝ T y (W y) ∧
      (0 < T y → ContDiffAt ℝ ∞ f y ∧ fderiv ℝ f y (W y) = 0)) :
    ∃ g : E → F, SmoothNear g x ∧ ∀ᶠ y in 𝓝 x, 0 < T y → g y = f y := by
  obtain ⟨Φ,h0,hΦ⟩ := local_flow hW x
  have hc := hΦ.self_of_nhds.1.continuousAt.tendsto
  rw [h0] at hc
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (hΦ.and (hc.eventually h))
  let b := r/2
  have hb : 0 < b := half_pos hr
  have he (y : E) (hy : y ∈ ball x r) (t : ℝ) (ht : t ∈ Icc 0 b) :
      (y,t) ∈ ball (x,(0:ℝ)) r := by
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact max_lt hy (ht.2.trans_lt (half_lt_self hr))
  have hm (y : E) (hy : y ∈ ball x r) :
      StrictMonoOn (fun t => T (Φ (y,t))) (Icc (0:ℝ) b) := by
    have hk (t : ℝ) (ht : t ∈ Icc 0 b) :
        HasDerivAt (fun s => T (Φ (y,s))) (fderiv ℝ T (Φ (y,t)) (W (Φ (y,t)))) t := by
      have hq := hd (he y hy t ht)
      exact hq.2.1.hasFDerivAt.comp_hasDerivAt t hq.1.2.2
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hk t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hk t (interior_subset ht)).deriv]
    exact (hd (he y hy t (interior_subset ht))).2.2.1
  have hz := left_mem_Icc.mpr hb.le
  have hb' := right_mem_Icc.mpr hb.le
  have ht := hm x (mem_ball_self hr) hz hb' hb
  change T (Φ (x,0)) < T (Φ (x,b)) at ht
  rw [h0,hx] at ht
  have hq := hd (he x (mem_ball_self hr) b hb')
  have hi : Tendsto (fun y => (y,b)) (𝓝 x) (𝓝 (x,b)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hp : ∀ᶠ y in 𝓝 x, 0 < T (Φ (y,b)) :=
    (hq.2.1.continuousAt.tendsto.comp (hq.1.1.continuousAt.tendsto.comp hi)).eventually (lt_mem_nhds ht)
  refine ⟨fun y => f (Φ (y,b)),?_,?_⟩
  · unfold SmoothNear
    filter_upwards [hp,ball_mem_nhds x hr] with y hy hy'
    have hj := hd (he y hy' b hb')
    exact (hj.2.2.2 hy).1.comp y (hj.1.1.comp y (contDiffAt_id.prodMk contDiffAt_const))
  filter_upwards [ball_mem_nhds x hr] with y hy
  intro hty
  have hy0 : Φ (y,0) = y := (hd (he y hy 0 hz)).1.2.1
  have hi (t : ℝ) (h1 : t ∈ Icc 0 b) : HasDerivAt (fun u => f (Φ (y,u))) 0 t := by
    have h2 := (hm y hy).monotoneOn hz h1 h1.1
    change T (Φ (y,0)) ≤ T (Φ (y,t)) at h2
    rw [hy0] at h2
    have h3 := hd (he y hy t h1)
    obtain ⟨hs,hder⟩ := h3.2.2.2 (hty.trans_le h2)
    have hu := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h3.1.2.2
    rw [hder] at hu
    exact hu
  simpa only [hy0] using (zero_on_segment hb hi).symm

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
