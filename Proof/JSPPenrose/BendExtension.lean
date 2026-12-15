import JSPPenrose.BendCompact
import JSPPenrose.BoostRescale

/-! Smoothly extended data for dilation and the identities on the vacuum part. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {b : Boost} (W : BendWindow b) {x : E}

variable {m R : ℝ}

def BendWindow.g (W : BendWindow b) (m : ℝ) := extend 1 (W.frame m).metric
def BendWindow.k (W : BendWindow b) (m : ℝ) := extend 1 (W.frame m).form

theorem BendWindow.g_regular (hm : 0 < m) (hu : m ≤ 1) : Regular (W.g m) :=
  extend_regular one_pos fun _ hx => (W.regular hm (hu.trans_lt hx)).here.metric_smooth

theorem BendWindow.k_regular (hm : 0 < m) (hu : m ≤ 1) : Regular (W.k m) :=
  extend_regular one_pos fun _ hx => (W.regular hm (hu.trans_lt hx)).form_smooth

theorem BendWindow.g_symm (m : ℝ) : Symmetric (W.g m) :=
  extend_symm one_pos fun _ _ _ _ => lor_comm _ _

theorem BendWindow.k_symm (hm : 0 < m) (hu : m ≤ 1) : Symmetric (W.k m) :=
  extend_symm one_pos fun _ hx => (W.regular hm (hu.trans_lt hx)).here.symmetry

theorem BendWindow.g_germ (m : ℝ) (hx : 4 ≤ ‖x‖) :
    toTensor (W.g m) =ᶠ[𝓝 x] (W.frame m).metric :=
  coordinate_tail_germ _ (extend_equal one_pos _) (by linarith)

theorem BendWindow.k_germ (m : ℝ) (hx : 4 ≤ ‖x‖) :
    toTensor (W.k m) =ᶠ[𝓝 x] (W.frame m).form :=
  coordinate_tail_germ _ (extend_equal one_pos _) (by linarith)

theorem BendWindow.zero_margin (hm : 0 < m) (hu : m ≤ 1) (hx : 4 ≤ ‖x‖) :
    margin (W.g m) (W.k m) x = 0 := by
  obtain ⟨he,hk⟩ := W.vacuum hm (by linarith : m < ‖x‖)
  have hg := W.g_germ m hx
  have ht := W.k_germ m hx
  simp [margin,energyDensity_congr hg ht,he,momentumNormSq,momentumDensity_congr hg ht,hk]

theorem BendWindow.positive (hm : 0 < m) (hu : m ≤ 1) (hx : 4 ≤ ‖x‖) :
    (toTensor (W.g m) x).PosDef := by
  rw [(W.g_germ m hx).eq_of_nhds]
  exact (W.regular hm (by linarith : m < ‖x‖)).here.positive

theorem BendWindow.compact_member (hm : 0 < m) (hu : m ≤ 1)
    (hx : 4 ≤ ‖x‖) (hy : ‖x‖ ≤ W.outer+2) :
    firstData 1 (toTensor (W.g m)) (toTensor (W.k m)) x ∈ W.values := by
  rw [firstData_congr 1 (W.g_germ m hx) (W.k_germ m hx).eq_of_nhds]
  exact W.controls hm.le hu hx hy

end JSPPenrose.RestCorrection
