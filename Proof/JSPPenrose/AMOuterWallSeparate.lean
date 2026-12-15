import JSPPenrose.AMOuterWallLower
import JSPPenrose.AMOuterWallTrace

/-! Both phases cannot occupy the same open piece of the obstacle once both admit zero-trace comparison sequences. -/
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

theorem translated_upper {Y : Set V} (hY : MeasurableSet Y) (hfin : dV Y ≠ ⊤) (v : V) :
    (dV).real (U ∩ {x | x+v ∈ Y}) ≤ (dV).real Y := by
  have he : dV ((fun x : V => x + v) ⁻¹' Y) = dV Y :=
    (measurePreserving_add_right dV _).measure_preimage hY.nullMeasurableSet
  rw [Measure.real,Measure.real,← he]
  exact ENNReal.toReal_mono (he.trans_ne hfin) (measure_mono inter_subset_right)

theorem shrink (hR : 0 < R) : region z (R/2) ⊆ region z R :=
  image_mono (inter_subset_inter (closedBall_subset_closedBall (half_le_self hR.le)) Subset.rfl)

theorem Patch.half (h : Patch z R) : Patch z (R/2) :=
  ⟨half_pos h.pos,(inter_subset_inter
    (closedBall_subset_closedBall (half_le_self h.pos.le)) Subset.rfl).trans h.target⟩

theorem separate (h : Patch z R) (e : AsymptoticEnd M) (hm : Minimizer D E)
    (ht : Trials D E S G κ) (hs : region z R ⊆ S)
    (hc : Covered D z R E) (hd : Covered D z R Eᶜ) : False := by
  obtain ⟨A,hA⟩ := h.bounds D
  obtain ⟨A',hA'⟩ := h.half.bounds D
  obtain ⟨C,hC,hsec⟩ := wall_sections hA' e ht ((shrink h.pos).trans hs)
    (fun p hp => hc p (shrink h.pos hp))
  obtain ⟨c,hc',hl⟩ := collar_lower z h.half.pos
  let B := (dV).real (closedBall (0:V) 2)
  have hB : 0 ≤ B := measureReal_nonneg
  let α := C*c / (B+1)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨δ,hδ,hsmall⟩ := zero_trace hA e hm hd α ha
  obtain ⟨t,ht',hδ'⟩ := exists_between
    (lt_min hδ (div_pos h.half.pos (by norm_num : (0:ℝ) < 16)))
  obtain ⟨hδ'',ht''⟩ := lt_min_iff.mp hδ'
  let Y := view z (R/2) E ∩ strip z (R/2) 0 t
  have hsub : Y ⊆ view z R E ∩ collar z (R/2) t := by
    intro x hx
    exact ⟨⟨disk_mono (half_le_self h.pos.le) hx.1.1,hx.1.2⟩,hx.1.1,hx.2.2⟩
  have hY : MeasurableSet Y :=
    (view_meas h.half ht.meas).inter (strip_compact _ _ _ _).measurableSet
  have hfin : dV Y ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (strip_compact _ _ _ _).measure_lt_top).ne
  have hu : (dV).real Y ≤ α * t :=
    (measureReal_mono hsub ((measure_mono inter_subset_right).trans_lt
      (lt_top_iff_ne_top.mpr (collar_finite _ _ _))).ne).trans (hsmall t ht' hδ'')
  have hk := section_count (collar_meas z (R/2/2) t) hY (collar_finite _ _ _) ht'
    hC.le (mul_nonneg ha.le ht'.le) (hsec t ht' (by linarith))
    (fun v _ => (translated_upper hY hfin v).trans hu)
  have hh : C * (c*t) ≤ α*t*B :=
    (mul_le_mul_of_nonneg_left (hl t ht' ht'') hC.le).trans hk
  apply hh.not_gt
  calc
    _ < α*t*(B+1) := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    _ = C * (c*t) := by unfold α; field_simp

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
