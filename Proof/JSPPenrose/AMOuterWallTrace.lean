import JSPPenrose.AMOuterWallCollar
import JSPPenrose.AMOuterWallDefect

/-! The phase complementary to an exposed obstacle has zero averaged volume trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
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

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

def Vanishing (z : BoundaryPoint M) (R : ℝ) (E : Set M) : Prop :=
  ∀ α > (0:ℝ), ∃ δ > (0:ℝ), ∀ t > (0:ℝ), t < δ →
    (dV).real (view z R E ∩ collar z (R/2) t) ≤ α * t

theorem section_count (hu : MeasurableSet U) (hw : MeasurableSet W)
    (hu' : dV U ≠ ⊤) (ht : 0 < t) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hl : ∀ x ∈ U, α*t^3 ≤ (dV).real (closedBall (0:V) (2*t) ∩ {v : V | x+v ∈ W}))
    (hr : ∀ v ∈ closedBall (0:V) (2*t), (dV).real (U ∩ {x | x+v ∈ W}) ≤ β) :
    α * (dV).real U ≤ β * (dV).real (closedBall (0:V) 2) := by
  have hc : Continuous (fun p : V × V => p.1+p.2) := continuous_fst.add continuous_snd
  have h := count_sections (P:=fun x v => x+v ∈ W)
    hu measurableSet_closedBall hu' measure_closedBall_lt_top.ne (hc.measurable hw)
    (mul_nonneg ha (pow_nonneg ht.le _)) hb hl hr
  rw [show 2*t = t*2 from mul_comm _ _,CompactFlatHessian.volume_real_closedBall_mul _ ht,
    mul_comm α,mul_assoc,mul_left_comm β] at h
  exact le_of_mul_le_mul_left h (pow_pos ht 3)

theorem thin_estimate (h : Bounds D z R A) (hE : MeasurableSet E) (ht : 0 < t) (he : 0 < ε)
    (hc : 0 < C) (hl : ∀ x ∈ collar z (R/2) t,
      C*t^3 ≤ (dV).real (closedBall (0:V) (2*t) ∩
        {v : V | x+v ∈ view z R Eᶜ ∩ strip z R 0 t}))
    (hu : Thin z R E s ε) (hs : t ≤ s) :
    C * (dV).real (view z R E ∩ collar z (R/2) t) ≤
      ε * (2*t) * (dV).real (closedBall (0:V) 2) := by
  have hv := view_meas h.patch hE
  have hp := view_meas h.patch hE.compl
  apply section_count (hv.inter (collar_meas _ _ _)) (hp.inter (strip_compact _ _ _ _).measurableSet)
    ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr (collar_finite _ _ _))).ne
    ht hc.le (by positivity) (fun x hx => hl x hx.2)
  intro v hv'
  have hn : ‖v‖ ≤ 2*t := by simpa only [mem_closedBall,dist_zero_right] using hv'
  apply le_trans _ (mul_le_mul_of_nonneg_left hn he.le)
  apply hu v _ ((hv.inter (collar_meas _ _ _)).inter
    ((continuous_id'.add continuous_const).measurable (hp.inter (strip_compact _ _ _ _).measurableSet)))
  · exact fun x hx => collar_strip h.patch.pos hs hx.1.2
  · intro x hx
    exact ⟨hx.2.2.1,le_trans (show (x+v) 0 ≤ t from hx.2.2.2) hs⟩
  · exact inter_subset_left.trans inter_subset_left
  exact fun _ hx => hx.2.1

theorem zero_trace (h : Bounds D z R A) (e : AsymptoticEnd M)
    (hm : Minimizer D E) (hc : Covered D z R Eᶜ) : Vanishing z R E := by
  obtain ⟨F,a,ha⟩ := exterior_trials e hm
  obtain ⟨C,hC,hl⟩ := wall_sections h e ha (subset_univ _) hc
  let B := (dV).real (closedBall (0:V) 2)
  have hB : 0 ≤ B := measureReal_nonneg
  intro α hα
  let ε := C * α / (2*(B+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨s,hs,hu⟩ := h.thin hm.choose_spec he
  refine ⟨min s (R/8),lt_min hs (by exact div_pos h.patch.pos (by norm_num)),?_⟩
  intro t ht ht'
  apply le_of_mul_le_mul_left _ hC
  apply (thin_estimate h hm.choose_spec.meas ht he hC
    (hl t ht (lt_min_iff.mp ht').2) hu (lt_min_iff.mp ht').1.le).trans
  calc
    _ ≤ ε * (2*t) * (B+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right one_pos.le)
      (by positivity)
    _ = C * (α*t) := by unfold ε; field_simp

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
