import JSPPenrose.AMOuterMinPhase
import JSPPenrose.AMOuterPinPanel
import Mathlib.MeasureTheory.Measure.Haar.Basic
import JSPPenrose.LocalCoordinateVolumeFormula

/-! Positive-volume phases have positive width in all the coordinate directions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Curvature Curvature.Pinning Curvature.Sheets
open scoped Pointwise
variable {x y : SpatialPoint} {R r : ℝ}

def insideChart (c : SmoothCoordinateChart M) : SmoothCoordinateChart M where
  chart := c.chart.restrOpen ((𝓡∂ 3).interior M) ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp))
  chart_smooth := c.chart_smooth.mono inter_subset_left
  inverse_smooth := c.inverse_smooth.mono inter_subset_left

theorem chart_null (D : SmoothInitialData M) {V : Set SpatialPoint}
    (hv : MeasurableSet V) (ht : V ⊆ c.chart.target)
    (hi : ∀ z ∈ V, (𝓡∂ 3).IsInteriorPoint (c.chart.symm z))
    (hn : volume V = 0) : D.volume (c.chart.symm '' V) = 0 := by
  change D.volume ((insideChart c).chart.symm '' V) = 0
  rw [(insideChart c).volume_image_inverse D (fun _ hx => hx.2)
    hv (fun z hz => ⟨ht hz,hi z hz⟩),Measure.restrict_eq_zero.mpr hn,lintegral_zero_measure]

theorem width {V : Set SpatialPoint} (hv : MeasurableSet V) (hp : 0 < volume V) :
    ∃ d > (0:ℝ), ∀ e, ∃ z ∈ V, z + d • spatialDirection e ∈ V := by
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume V hv hp)
  refine ⟨a/2,half_pos ha,fun e => ?_⟩
  have he : (a/2) • spatialDirection e ∈ ball (0:SpatialPoint) a := by
    rw [mem_ball,dist_zero_right,norm_smul,show ‖spatialDirection e‖ = 1 by simp [spatialDirection],mul_one,Real.norm_eq_abs,
      abs_of_pos (half_pos ha)]
    exact half_lt_self ha
  obtain ⟨z,hz,w,hw,heq⟩ := h he
  exact ⟨w,hw,by rwa [← heq,add_sub_cancel]⟩

def Wide (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (E : Set M)
    (y : SpatialPoint) (R d : ℝ) : Prop :=
  ∀ (e : SpatialIndex) (f : Field), AffineAlong e f →
    ∃ z ∈ ball y R, c.chart.symm z ∈ phase D E ∧ 105 * d < |f z|

variable [SigmaCompactSpace M]

theorem wide_phase (hE : MeasurableSet E) (hp : c.chart.symm y ∈ phase D E)
    (hy : y ∈ c.chart.target) (hi : (𝓡∂ 3).IsInteriorPoint (c.chart.symm y))
    (hR : 0 < R) : ∃ δ > (0:ℝ), ∀ d ≤ δ, Wide D c E y R d := by
  have hx : y ∈ (insideChart c).chart.target := ⟨hy,hi⟩
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds y hR) ((insideChart c).chart.open_target.mem_nhds hx))
  have ht : closedBall y r ⊆ c.chart.target := fun _ hz => (hr' hz).2.1
  let V := closedBall y r ∩ c.chart.symm ⁻¹' phase D E
  have hV : IsClosed V := (c.chart.continuousOn_symm.mono ht).preimage_isClosed_of_isClosed
    isClosed_closedBall (phase_closed D E)
  have hU : c.chart.symm '' closedBall y r ∈ 𝓝 (c.chart.symm y) :=
    c.chart.symm.image_mem_nhds hy (closedBall_mem_nhds y hr)
  have hv : 0 < volume V := by
    by_contra! hz
    have hn := chart_null D hV.measurableSet (inter_subset_left.trans ht)
      (fun z h => (hr' h.1).2.2) (nonpos_iff_eq_zero.mp hz)
    have he : (c.chart.symm '' closedBall y r ∩ E) ≤ᵐ[D.volume] c.chart.symm '' V := by
      filter_upwards [ae_phase D hE] with z he hz
      obtain ⟨w,hw,rfl⟩ := hz.1
      exact ⟨w,⟨hw,he hz.2⟩,rfl⟩
    exact (hp _ hU).not_ge ((measure_mono_ae he).trans_eq hn)
  obtain ⟨d,hd,hw⟩ := width hV.measurableSet hv
  refine ⟨d/300,by positivity,?_⟩
  intro t ht e f hf
  obtain ⟨z,hz,hz'⟩ := hw e
  by_cases h : 105 * t < |f z|
  · exact ⟨z,(hr' hz.1).1,hz.2,h⟩
  refine ⟨_,(hr' hz'.1).1,hz'.2,?_⟩
  rw [hf]
  exact lt_abs.mpr (Or.inl (by linarith only [(abs_le.mp (not_lt.mp h)).1,ht,hd]))

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
