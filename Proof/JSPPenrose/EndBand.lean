import JSPPenrose.EndTransport
import JSPPenrose.CoordinateTruncationExhaustion

/-! The open end and core neighborhoods used to paste tensors and scalar functions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open CoordinateInitialData
variable {p : M} {g k : TensorField}

variable {R : ℝ} {G K : Field}

structure EndBand (e : AsymptoticEnd M) (R : ℝ) : Prop where
  far : e.radius < R/2
  compact : e.compactSet ⊆ interior (e.outerTail (R/2))ᶜ

theorem EndBand.pos (h : EndBand e R) : 0 < R := by linarith [h.far,e.radius_pos]

theorem EndBand.target (h : EndBand e R) (hx : R/2 < ‖x‖) : x ∈ e.chart.target := by
  rw [e.chart_target]
  exact h.far.trans hx

theorem EndBand.source (h : EndBand e R) (hp : p ∈ e.outerTail (R/2)) :
    p ∈ e.chart.source ∧ R/2 < ‖e.chart p‖ := by
  obtain ⟨z,hz,rfl⟩ := hp
  have ht := h.target (x := z) hz
  exact ⟨e.chart.map_target ht,by rw [e.chart.right_inv ht]; exact hz⟩

theorem EndBand.inside (h : EndBand e R) (hp : p ∉ e.outerTail (R/2)) :
    p ∈ interior (e.outerTail (3*R/4))ᶜ := by
  have hr : R/2 < 3*R/4 := by linarith [h.pos]
  by_cases hs : p ∈ e.chart.source
  · have hl : ‖e.chart p‖ ≤ R/2 :=
      le_of_not_gt (fun hx => hp ⟨e.chart p,hx,e.chart.left_inv hs⟩)
    rw [mem_interior_iff_mem_nhds]
    have hc := (e.chart.continuousAt hs).norm.eventually (gt_mem_nhds (hl.trans_lt hr))
    refine mem_of_superset hc ?_
    rintro _ ht ⟨z,hz,rfl⟩
    have hu : 3*R/4 < ‖z‖ := hz
    change ‖e.chart (e.chart.symm z)‖ < 3*R/4 at ht
    rw [e.chart.right_inv (h.target (hr.trans hu))] at ht
    exact ht.not_ge hu.le
  have hc : p ∈ e.compactSet := by simpa [e.chart_source] using hs
  exact interior_mono (compl_subset_compl.mpr (e.outerTail_antitone hr.le)) (h.compact hc)

theorem EndBand.inner_norm (h : EndBand e R)
    (hp : p ∈ interior (e.outerTail (3*R/4))ᶜ) (hs : p ∈ e.outerTail (R/2)) :
    ‖e.chart p‖ ≤ 3*R/4 :=
  le_of_not_gt fun ht => (interior_subset hp) ⟨e.chart p,ht,e.chart.left_inv (h.source hs).1⟩

variable [T2Space M]

theorem eventual_band (hd : e.HasRequiredDecay data) {L : Set M} (hl : IsCompact L) :
    ∀ᶠ r : ℝ in atTop, EndBand e r ∧ L ⊆ interior (e.outerTail (r/2))ᶜ := by
  obtain ⟨n,hn⟩ := (e.eventually_compact_subset_interior_compl_outerTail data hd
    (fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop (e.compactSet_isCompact.union hl)).exists
  filter_upwards [eventually_gt_atTop (2*e.radius),eventually_gt_atTop (2*(n:ℝ))] with s hs ht
  have hu := hn.trans (interior_mono (compl_subset_compl.mpr
    (e.outerTail_antitone (by linarith : (n:ℝ) ≤ s/2))))
  exact ⟨⟨by linarith,subset_union_left.trans hu⟩,subset_union_right.trans hu⟩

end JSPPenrose.RestCorrection
