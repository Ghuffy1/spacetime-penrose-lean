import JSPPenrose.PhysicalShellFields

/-! The physical splice on R ≤ ‖z‖ ≤ 4R has deficit at most η/R³ for every fixed positive η and all sufficiently large parameters. -/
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

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

variable {l : Filter T}

variable (d : LinearRepair R B (A-G) (H-L))

theorem ScaledPair.physical_deficit (p : ScaledPair R B A G H L)
    (ha : Regular A) (hg : Regular G) (hh : Regular H) (hl : Regular L)
    (sa : Symmetric A) (sg : Symmetric G) (sh : Symmetric H) (sl : Symmetric L)
    (hr : Tendsto R l atTop) (hb : Tendsto B l (𝓝 0))
    (hs : Tendsto (fun t => R t * sqScale B t) l (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in l, ∀ z : E, R t ≤ ‖z‖ → ‖z‖ ≤ 4 * R t →
      0 ≤ margin (restore A) H z → 0 ≤ margin (restore G) L z →
      -η ≤ R t ^ 3 * margin (d.physicalMetric t) (d.physicalTensor t) z := by
  have he := p.deficit d sa sg sh sl hr hb hs hη
  filter_upwards [he,hr.eventually (eventually_gt_atTop 0)] with t ht hrt
  intro z hz hz' hi ho
  unfold LinearRepair.physicalMetric LinearRepair.physicalTensor
  rw [margin_unscale ((p.metric_bounds d).regular t) ((p.tensor_bounds d).regular t) hrt]
  apply ht _ (scaled_position hrt hz hz')
  · rw [margin_scaled_point ha hh hrt]
    exact mul_nonneg (sq_nonneg _) hi
  · rw [margin_scaled_point hg hl hrt]
    exact mul_nonneg (sq_nonneg _) ho

end JSPPenrose.RestCorrection
