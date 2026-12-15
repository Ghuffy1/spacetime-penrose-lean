import JSPPenrose.TwistRestriction
import JSPPenrose.AffineBallIntegrals
import JSPPenrose.EndCompactification

/-! Cubic volume control on the end annuli used in the twist test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

def band (e : AsymptoticEnd X) (L : ℝ) : Set X :=
  e.chart.symm '' {y : SpatialPoint | L ≤ ‖y‖ ∧ ‖y‖ ≤ 2*L}

def bandConstant := 2 * (volume (closedBall (0 : SpatialPoint) 2)).toReal

omit [T2Space X] in
lemma bandTarget (h : e.radius < L) :
    {y : SpatialPoint | L ≤ ‖y‖ ∧ ‖y‖ ≤ 2*L} ⊆ e.chart.target := by
  rw [e.chart_target]
  exact fun _ hy => lt_of_lt_of_le h hy.1

omit [T2Space X] in
lemma in_band (h : e.radius < L) (hx : x ∈ band e L) :
    x ∈ e.chart.source ∧ L ≤ ‖e.chart x‖ ∧ ‖e.chart x‖ ≤ 2*L := by
  obtain ⟨z,hz,rfl⟩ := hx
  have ht := bandTarget h hz
  rw [e.chart.right_inv ht]
  exact ⟨e.chart.map_target ht,hz⟩

omit [T2Space X] in
lemma bandCompact (h : e.radius < L) : IsCompact (band e L) :=
  (isCompact_norm_band _ _).image_of_continuousOn (e.chart.continuousOn_symm.mono (bandTarget h))

theorem bandVolume (d : SmoothInitialData X) (h : e.radius < L)
    (hd : ∀ z : SpatialPoint, L ≤ ‖z‖ → e.volumeDensity d z ≤ 2) :
    (d.volume (band e L)).toReal ≤ bandConstant * L^3 := by
  let U := {y : SpatialPoint | L ≤ ‖y‖ ∧ ‖y‖ ≤ 2*L}
  have hm : MeasurableSet U := (isCompact_norm_band L (2*L)).measurableSet
  have hs : U ⊆ closedBall (0 : SpatialPoint) (L*2) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right,mul_comm]
    exact hz.2
  have hL := e.radius_pos.trans h
  have hh : d.volume (band e L) ≤ ENNReal.ofReal 2 * volume (closedBall (0 : SpatialPoint) (L*2)) := by
    rw [band,e.volume_image_inverse d hm (bandTarget h)]
    calc
      _ ≤ ∫⁻ _ in U, ENNReal.ofReal 2 := by
        apply setLIntegral_mono' hm
        intro z hz
        exact ENNReal.ofReal_le_ofReal (hd z hz.1)
      _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_mul_right (measure_mono hs) _
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_closedBall_lt_top.ne)) hh).trans ?_
  rw [volume_closedBall_affine_rescale _ hL,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hL.le,bandConstant]
  exact le_of_eq (by ring)

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
