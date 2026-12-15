import JSPPenrose.AMOuterWallComparison
import JSPPenrose.AMOuterWallIterate

/-! Uniform three-dimensional density lower bounds for supported phases arbitrarily close to the physical wall. -/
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

theorem mass_mono (U : Set V) (x : V) : Monotone (mass U x) := by
  intro a b hab
  exact measureReal_mono (inter_subset_inter Subset.rfl (closedBall_subset_closedBall hab))
    (measure_mono inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne

theorem Bounds.mass_pos (h : Bounds D z R A) (e : AsymptoticEnd M) (hE : MeasurableSet E)
    (hx : x ∈ ball (base z) R) (hx' : 0 ≤ x 0) (hp : (ext z).symm x ∈ phase D E)
    (ht : 0 < t) : 0 < mass (view z R E) x t := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let p := (ext z).symm x
  let U := (ext z).source ∩ ext z ⁻¹' (ball (base z) R ∩ ball x t)
  have hx'' := h.patch.target (show x ∈ cap z R from ⟨ball_subset_closedBall hx,hx'⟩)
  have hs : p ∈ (ext z).source := (ext z).map_target hx''
  have hc : ContinuousAt (ext z) p :=
    (continuousOn_extChartAt z.val).continuousAt (extChartAt_source_mem_nhds' hs)
  have hu : U ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds' hs)
    (hc.preimage_mem_nhds ((isOpen_ball.inter isOpen_ball).mem_nhds
      (by unfold p; rw [(ext z).right_inv hx'']; exact ⟨hx,mem_ball_self ht⟩)))
  let W := view z R E ∩ closedBall x t
  have hw : MeasurableSet W := (view_meas h.patch hE).inter measurableSet_closedBall
  have hi : W ⊆ disk z R := inter_subset_left.trans inter_subset_left
  have hm : (U ∩ E) ∩ (𝓡∂ 3).interior M ⊆ (ext z).symm '' W := by
    rintro y ⟨⟨⟨hy,hb⟩,he⟩,hi⟩
    have hd := h.patch.view_of_mem hy hi hb.1
    exact ⟨ext z y,⟨⟨hd,show (ext z).symm (ext z y) ∈ E by rw [(ext z).left_inv hy]; exact he⟩,
      ball_subset_closedBall hb.2⟩,(ext z).left_inv hy⟩
  have hv := hp U hu
  rw [← D.volume_restrict_interior e,
    Measure.restrict_apply' ((𝓡∂ 3).isOpen_interior (n:=∞) (by simp)).measurableSet] at hv
  have hfin : D.volume ((ext z).symm '' W) < ⊤ := (measure_mono (show (ext z).symm '' W ⊆ region z R from
    image_mono (hi.trans disk_subset))).trans_lt h.patch.compact.measure_lt_top
  have hpos := ENNReal.toReal_pos (hv.trans_le (measure_mono hm)).ne' hfin.ne
  exact pos_of_mul_pos_right (hpos.trans_le (h.volume_comparison hw hi).1) h.pos.le

theorem Bounds.density (h : Bounds D z R A) (e : AsymptoticEnd M)
    (ht : Trials D E S G κ) (hs : region z R ⊆ S) :
    ∃ c > (0:ℝ), ∀ x ∈ ball (base z) R, 0 ≤ x 0 → (ext z).symm x ∈ phase D E →
      ∀ t > (0:ℝ), closedBall x t ⊆ ball (base z) R → c*t^3 ≤ mass (view z R E) x t := by
  obtain ⟨B,hB,hg⟩ := h.growth e ht hs
  let c := (4096*B)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro x hx hx' hp t hpos hi
  exact density_lower hc hB (mul_inv_cancel₀ (by positivity : (4096:ℝ)*B ≠ 0)).le hpos
    (mass_mono _ _) (h.mass_pos e ht.meas hx hx' hp (half_pos hpos))
      fun r s hr hs hu => hg x r s hr hs ((closedBall_subset_closedBall hu).trans hi)

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
