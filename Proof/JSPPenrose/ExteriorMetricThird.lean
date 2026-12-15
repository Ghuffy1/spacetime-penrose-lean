import JSPPenrose.ExteriorThirdAxis
import JSPPenrose.ExteriorMetricSecond

/-! The third differentiated metric estimate supplies both background jets on every scale bounded by the radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem metric_rates (h : RegularEnd U D (1/2)) {q : ℝ}
    (hg : TensorDecay 3 q (fun y => U.g y - 1)) (hq : 1/2 < q)
    (hd : ∀ᶠ x in cocompact SpatialPoint, |d x| ≤ ‖x‖) :
    SlowRate d (3/2) (fderiv ℝ U.g) ∧ SlowRate d (3/2) (fderiv ℝ (fderiv ℝ U.g)) := by
  obtain ⟨h₁,h₂,h₃⟩ := second_small_metric h (tensorDecay_mono_order (by norm_num) hg) hq
  have he : (3:ℝ)/2+1 = 5/2 := by norm_num
  refine ⟨SlowRate.radial h₁ hd (h₃.mono fun _ hx => hx.1) ?_,
    SlowRate.radial (h₂.lower (by norm_num)) hd (h₃.mono fun _ hx => hx.2) ?_⟩
  · rw [he]
    exact fun i => h₂.axis i
  intro i
  obtain ⟨C,_,R,_,hb⟩ := hg
  apply third_axis_small U.g (1 : CovariantTensor) i (C:=C) (R:=R)
    (q:=q+(3:ℕ)) _ (by push_cast; linarith only [hq])
  exact hb 3 le_rfl

end JSPPenrose.FixedProfileJet.Exterior
