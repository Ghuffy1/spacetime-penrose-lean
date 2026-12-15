import JSPPenrose.BrayHalfShellBend

/-! The estimates hold for all sufficiently far interpolations of a fixed end. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}

variable {E : ℝ}

structure EndField (G : TensorField) (q E : ℝ) : Prop where
  rate : 1/2 < q
  decay : TensorDecay 2 q (fun x => G x - 1)
  smooth : ∃ r : ℝ, ∀ x : SpatialPoint, r < ‖x‖ → ContDiffAt ℝ ∞ G x
  symmetric : ∀ x i j, G x i j = G x j i
  charges : Tendsto (admEnergyFlux G) atTop (𝓝 E)

namespace EndField
variable (h : EndField G q E)
include h

theorem scaled (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ A > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ x : SpatialPoint, R*t ≤ ‖x‖ →
      ContDiffAt ℝ ∞ G x ∧ Scaled (fun y => G y - 1) R (A*R^(-q)) x := by
  obtain ⟨D,hD,hd⟩ := scaled_decay ht ht' (by linarith only [h.rate] : 0 < q) h.decay
  obtain ⟨a,ha⟩ := h.smooth
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_gt_atTop (a/t)] with R hR hr
  exact fun x hx => ⟨ha x (((div_lt_iff₀ ht).mp hr).trans_le hx),hR x hx⟩

theorem bend_scaled :
    ∃ A > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ x : SpatialPoint, R/3 < ‖x‖ →
      ContDiffAt ℝ ∞ (bend G R) x ∧ (‖x‖ ≤ R → Jet (bend G R) R (A*R^(-q)) x) := by
  obtain ⟨D,hD,hd⟩ := h.scaled (by norm_num : (0:ℝ) < 1/3) (by norm_num)
  obtain ⟨B,hB,hb⟩ := scaled_zoom blend.contDiff 1
  refine ⟨4*B*D,by positivity,?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℝ)] with R hR hr
  intro x hx
  obtain ⟨hg,hs⟩ := hR x (by linarith)
  refine ⟨smooth_bend hg R,fun hu => ?_⟩
  have hmul := Scaled.multiply hr (smooth_zoom blend.contDiff R).contDiffAt
    (hg.sub contDiffAt_const) (hb R hr x (by linarith)) hs
  apply Scaled.jet (smooth_bend hg R)
  simpa only [bend,add_sub_cancel_right,mul_assoc] using hmul

theorem bend_jets :
    ∃ A > (0:ℝ), ∀ᶠ R : ℝ in atTop, FieldShell (bend G R) R ∧
      ∀ x : SpatialPoint, R/2 ≤ ‖x‖ → ‖x‖ ≤ R → Jet (bend G R) R (A*R^(-q)) x := by
  obtain ⟨A,hA,ha⟩ := h.bend_scaled
  have hr := rate_tendsto (by linarith only [h.rate] : 0 < q) A
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    eventually_gt_atTop (0:ℝ)] with R hb he hR
  refine ⟨⟨hR,fun x hx => (hb x hx).1,?_,bend_symm h.symmetric R⟩,?_⟩
  · intro x hx
    by_cases hu : ‖x‖ ≤ R
    · exact (((hb x hx).2 hu).det he.le).ne'
    rw [bend_outer G hR (by linarith),Matrix.det_one]
    norm_num
  · intro x hx
    exact (hb x (by linarith)).2

end EndField

end JSPPenrose.BrayHalf.Shell
