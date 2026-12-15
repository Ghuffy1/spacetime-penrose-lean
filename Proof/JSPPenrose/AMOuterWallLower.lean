import JSPPenrose.AMOuterWallCollar

/-! A vertical averaging argument yields a linear lower bound for the volume of a boundary collar. -/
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

theorem collar_lower (z : BoundaryPoint M) (hR : 0 < R) :
    ∃ c > (0:ℝ), ∀ t > (0:ℝ), t < R/16 → c*t ≤ (dV).real (collar z (R/2) t) := by
  let v := spatialDirection 0
  have hv : v 0 = 1 := by simp [v,spatialDirection]
  have hn : ‖v‖ = 1 := by simp [v,spatialDirection]
  let y := base z + (R/8) • v
  have hy : y 0 = R/8 := by simp [y,base_zero,hv]
  have hd : dist y (base z) = R/8 := by
    rw [dist_eq_norm,show y - base z = (R/8) • v from add_sub_cancel_left _ _,norm_smul,
      Real.norm_of_nonneg (by positivity),hn,mul_one]
  let U := ball y (R/16)
  have hu : 0 < (dV).real U :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne
  refine ⟨(dV).real U / R,div_pos hu hR,?_⟩
  intro t ht ht'
  let W := collar z (R/2) t
  have hm : MeasurableSet W := collar_meas _ _ _
  have hw := collar_finite z (R/2) t
  have hc : Continuous (fun p : V × ℝ => p.1 + (-p.2) • v) :=
    continuous_fst.add (continuous_snd.neg.smul continuous_const)
  have hl (x : V) (hx : x ∈ U) :
      t ≤ (volume : Measure ℝ).real (Icc (0:ℝ) R ∩ {a | x + (-a) • v ∈ W}) := by
    have hx' : dist x y < R/16 := hx
    have hab := abs_lt.mp ((coord_bound x y).trans_lt hx')
    rw [hy] at hab
    have hd' : dist x (base z) < 3*R/16 :=
      (dist_triangle x y _).trans_lt (by linarith)
    have ht'' : t = (volume : Measure ℝ).real (Ioo (x 0-t) (x 0)) := by
      rw [Real.volume_real_Ioo_of_le (sub_le_self _ ht.le),sub_sub_cancel]
    apply ht''.le.trans
    apply measureReal_mono _
      ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
    intro a ha
    have ha' : 0 < a := by linarith [ha.1]
    have h0 : (x + (-a) • v) 0 = x 0-a := by simp [hv,sub_eq_add_neg]
    have hdist : dist (x + (-a) • v) x = a := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_neg,Real.norm_of_nonneg ha'.le,hn,mul_one]
    have hdx : dist (x + (-a) • v) (base z) < R/2 :=
      (dist_triangle _ x _).trans_lt (by linarith [ha.2])
    exact ⟨⟨ha'.le,by linarith [ha.2]⟩,
      ⟨hdx,by
        change 0 < (x + (-a) • v) 0; rw [h0]; linarith [ha.2]⟩,
        by change (x + (-a) • v) 0 ≤ t; rw [h0]; linarith [ha.1]⟩
  have hr (a : ℝ) (ha : a ∈ Icc (0:ℝ) R) :
      (dV).real (U ∩ {x : V | x + (-a) • v ∈ W}) ≤ (dV).real W := by
    have he : dV ((fun x : V => x + (-a) • v) ⁻¹' W) = dV W :=
      (measurePreserving_add_right dV _).measure_preimage hm.nullMeasurableSet
    rw [Measure.real,Measure.real,← he]
    exact ENNReal.toReal_mono (he.trans_ne hw) (measure_mono inter_subset_right)
  have h := count_sections (P:=fun x a => x + (-a) • v ∈ W) measurableSet_ball measurableSet_Icc
    measure_ball_lt_top.ne measure_Icc_lt_top.ne (hc.measurable hm) ht.le measureReal_nonneg hl hr
  rw [Real.volume_real_Icc_of_le hR.le,sub_zero] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ hR,mul_comm]
  exact h

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
