import JSPPenrose.ConeStretchFamily

/-! Two local mean value estimates and the existence of bounded ultrafilter limits. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : I → E → F}
  {g : E → F} {l : Filter I} {y : E} {C : ℝ} {L : E →L[ℝ] F}

omit [NormedSpace ℝ E] in
lemma at_point {p : I × E → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 y, p z) :
    ∀ᶠ i in l, p (i,y) := h.curry.mono fun _ hi => hi.self_of_nhds

omit [NormedSpace ℝ F] in
lemma ultra_limit [ProperSpace F] (U : Ultrafilter I) (u : I → F)
    (h : ∀ᶠ i in (U : Filter I), ‖u i‖ ≤ C) :
    Tendsto u (U : Filter I) (𝓝 (limUnder (U : Filter I) u)) := by
  have hm : (U.map u : Filter F) ≤ 𝓟 (closedBall (0 : F) C) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact h.mono fun i hi => show u i ∈ closedBall (0 : F) C by simpa using hi
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hm
  rw [Ultrafilter.coe_map] at hv
  exact tendsto_nhds_limUnder ⟨v,hv⟩

theorem joint_of_deriv_bound
    (hy : Tendsto (fun i => f i y) l (𝓝 (g y)))
    (hd : ∀ᶠ z in l ×ˢ 𝓝 y, DifferentiableAt ℝ (f z.1) z.2 ∧
      ‖fderiv ℝ (f z.1) z.2‖ ≤ C) :
    Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 y) (𝓝 (g y)) := by
  obtain ⟨a,ha,b,hb,h⟩ := mem_prod_iff.mp hd
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp hb
  have hk : ∀ᶠ z in l ×ˢ 𝓝 y, ‖f z.1 z.2 - f z.1 y‖ ≤ C * ‖z.2 - y‖ := by
    filter_upwards [Filter.Eventually.prod_mk (show ∀ᶠ i in l, i ∈ a from ha)
      (show ∀ᶠ x in 𝓝 y, x ∈ ball y r from ball_mem_nhds _ hr)] with z hz
    have he : ∀ x ∈ ball y r, DifferentiableAt ℝ (f z.1) x ∧ ‖fderiv ℝ (f z.1) x‖ ≤ C :=
      fun x hx => h (show (z.1,x) ∈ a ×ˢ b from ⟨hz.1,hb' hx⟩)
    exact (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (he x hx).1) (fun x hx => (he x hx).2) (mem_ball_self hr) hz.2
  have hz : Tendsto (fun z : I × E => C * ‖z.2 - y‖) (l ×ˢ 𝓝 y) (𝓝 0) := by
    simpa using (show Tendsto (fun z : I × E => z.2) (l ×ˢ 𝓝 y) (𝓝 y) from
      tendsto_snd).sub_const y |>.norm.const_mul C
  have hu := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) hk hz)
  simpa using hu.add (hy.comp (tendsto_fst (g := 𝓝 y)))

theorem limit_has_deriv [l.NeBot]
    (hp : ∀ᶠ x in 𝓝 y, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hd : ∀ᶠ z in l ×ˢ 𝓝 y, DifferentiableAt ℝ (f z.1) z.2)
    (hl : Tendsto (fun z => fderiv ℝ (f z.1) z.2) (l ×ˢ 𝓝 y) (𝓝 L)) :
    HasFDerivAt g L y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hk : ∀ᶠ z in l ×ˢ 𝓝 y, ‖fderiv ℝ (f z.1) z.2 - L‖ ≤ ε :=
    (Metric.tendsto_nhds.mp hl ε hε).mono fun z hi => by rw [← dist_eq_norm]; exact hi.le
  obtain ⟨a,ha,b,hb,h⟩ := mem_prod_iff.mp (hd.and hk)
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp hb
  have ht : Tendsto (fun t : E => y + t) (𝓝 0) (𝓝 y) := by
    simpa using (show Tendsto (fun x : E => x) (𝓝 0) (𝓝 0) from tendsto_id).const_add y
  filter_upwards [ht.eventually hp, ht.eventually (show ∀ᶠ x in 𝓝 y, x ∈ ball y r
    from ball_mem_nhds _ hr)] with t hyt hbt
  apply le_of_tendsto (((hyt.sub hp.self_of_nhds).sub_const (L t)).norm)
  filter_upwards [ha] with i hi
  have he : ∀ x ∈ ball y r, DifferentiableAt ℝ (f i) x ∧ ‖fderiv ℝ (f i) x - L‖ ≤ ε :=
    fun x hx => h (show (i,x) ∈ a ×ˢ b from ⟨hi,hb' hx⟩)
  simpa using (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (he x hx).1) (fun x hx => (he x hx).2) (mem_ball_self hr) hbt

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
