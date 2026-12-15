import JSPPenrose.TransitionFamily
import JSPPenrose.BendMassSlice

/-! One compact family with positive definite metric controls every mass in the normalized transition. -/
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

local notation "U" => ℝ × E
variable {m : ℝ}


def BendWindow.band (W : BendWindow b) : Set U :=
  Icc (0:ℝ) 1 ×ˢ {z : E | 4 ≤ ‖z‖ ∧ ‖z‖ ≤ W.outer+2}

def BendWindow.values (W : BendWindow b) : Set FirstData :=
  (fun d : U => firstData 1 (W.frame d.1).metric (W.frame d.1).form d.2) '' W.band

theorem BendWindow.band_compact : IsCompact W.band := by
  have hc : IsCompact {z : E | 4 ≤ ‖z‖ ∧ ‖z‖ ≤ W.outer+2} := by
    apply (isCompact_closedBall (0:E) (W.outer+2)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [mem_closedBall,dist_zero_right] using hz.2
  exact isCompact_Icc.prod hc

theorem BendWindow.band_point {d : U} (hd : d ∈ W.band) : BendPoint d.1 d.2 :=
  ⟨hd.1.1,lt_of_le_of_lt hd.1.2 ((by norm_num : (1:ℝ) < 4).trans_le hd.2.1)⟩

theorem BendWindow.values_compact : PositiveFamily W.values := by
  constructor
  · apply W.band_compact.image_of_continuousOn
    rintro ⟨s,z⟩ hd
    have h := W.band_point hd
    apply ContinuousAt.continuousWithinAt
    simp only [firstData,one_smul,one_mul]
    exact (h.metric W).continuousAt.prodMk ((h.form W).continuousAt.prodMk
      (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        continuousAt_pi.mpr fun k => (h.derivative W i j k).continuousAt))
  · rintro _ ⟨d,hd,rfl⟩
    exact (W.band_point hd).positive W

theorem BendWindow.controls (hm : 0 ≤ m) (hu : m ≤ 1)
    (hx : 4 ≤ ‖x‖) (hy : ‖x‖ ≤ W.outer+2) :
    firstData 1 (W.frame m).metric (W.frame m).form x ∈ W.values :=
  ⟨(m,x),⟨⟨hm,hu⟩,⟨hx,hy⟩⟩,rfl⟩

end JSPPenrose.RestCorrection
