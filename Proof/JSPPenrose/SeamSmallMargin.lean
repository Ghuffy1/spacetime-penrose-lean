import JSPPenrose.ContractionRegularity

/-! A positive margin on a compact slice persists in a neighborhood. -/
namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

theorem compact_continuous_margin_near_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (value : ℝ × X → ℝ) (hcontinuous : Continuous value) (margin : ℝ) (hmargin : 0 < margin)
    (hzero : ∀ point, margin ≤ value (0, point)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ parameter, |parameter| < radius → ∀ point,
      margin / 2 < value (parameter, point) := by
  have hnear : ∀ point : X, ∀ᶠ pair : ℝ × X in 𝓝 (0, point), margin / 2 < value pair := by
    intro point
    exact continuousAt_const.eventually_lt hcontinuous.continuousAt
      (by linarith only [hzero point, hmargin])
  have huniform : ∀ᶠ parameter : ℝ in 𝓝 0, ∀ point : X, margin / 2 < value (parameter, point) := by
    have h := (isCompact_univ : IsCompact (univ : Set X)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun t x => margin / 2 < value (t,x))
      (fun point _ => hnear point)
    exact h.mono fun parameter hparameter point => hparameter point (mem_univ point)
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp huniform
  refine ⟨radius, hradius, fun parameter hparameter => ?_⟩
  apply hball
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hparameter

end

end JSPPenrose
