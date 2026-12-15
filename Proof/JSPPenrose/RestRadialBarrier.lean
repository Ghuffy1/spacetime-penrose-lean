import JSPPenrose.SupportEndLeaf
import JSPPenrose.RestExterior

/-! The radial expansion condition on every sufficiently distant coordinate sphere in the original rest end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

theorem chart_radial_condition (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {p R d : ℝ} (hR : 0 < R) (ht : ∀ z : SpatialPoint, R < ‖z‖ → z ∈ c.chart.target)
    (hp' : 0 < p) (hg : TensorDecay 2 p (fun z => c.metricInCoordinates data z - 1))
    (hd : 0 < d) (hd' : d < 1) :
    ∃ r > R, ∀ y : SpatialPoint, r ≤ ‖y‖ → radialCondition d (c.metricInCoordinates data) y := by
  by_contra! bad
  let m := fun i : ℕ => (i:ℝ) + (R+1)
  have hm (i) : R < m i := by unfold m; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  choose x hx fail using fun i => bad (m i) (hm i)
  have large : Tendsto m atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx' : Tendsto x atTop (cocompact SpatialPoint) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hx large
  have hp (i) : 0 < ‖x i‖ := hR.trans_le ((hm i).le.trans (hx i))
  have ht' (i) := ht _ ((hm i).trans_le (hx i))
  let g := c.metricInCoordinates data
  have hf : Tendsto g (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [g,sub_add_cancel,zero_add] using (hg.tendsto_zero hp').add_const (1:CovariantTensor)
  have hγ := gamma_small hx'
    (Eventually.of_forall fun i => c.metricInCoordinates_contDiffAt data (ht' i))
    (hf.comp hx') (scaled_derivative g hg (d:=1) (by linarith only [hp']))
  simp only [inv_radial,Real.rpow_one] at hγ
  have hi : Tendsto (fun i => scaledΓ g (x i)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun l =>
      hγ k j l
  obtain ⟨i,hi⟩ := some_axial_sign hd hd' hp (hf.comp hx') hi
  exact fail i hi

variable [T2Space M] {m : ℝ}

theorem RestExterior.radial (h : RestExterior data e m) :
    ∃ r > e.radius, ∀ y : SpatialPoint, r ≤ ‖y‖ →
      e.tensorInCoordinates data y = 0 ∧ radialCondition (1/2) (e.metricInCoordinates data) y := by
  obtain ⟨R,hR⟩ := h.tensor_vanishes
  obtain ⟨p,hp,hg,_⟩ := h.decay
  obtain ⟨s,hs,ht⟩ := chart_radial_condition e.toSmoothCoordinateChart data
    e.radius_pos (fun _ hz => by change _ ∈ e.chart.target; rw [e.chart_target]; exact hz)
    (by linarith only [hp] : 0 < p) hg (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨max s (R+1),hs.trans_le (le_max_left _ _),fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hz
  exact ⟨hR _ (by linarith only [h₂]),ht _ h₁⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
