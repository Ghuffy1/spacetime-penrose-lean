import JSPPenrose.ScaledPair

/-! The corrected linearized constraints equal the blend of the two linearized constraints, with all fixed-order errors small compared with inverse radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

variable (d : LinearRepair R B (A-G) (H-L))

def LinearRepair.blendedMetric (d : LinearRepair R B (A-G) (H-L)) (t : T) : Field :=
  combine (zoom (R t) 1 A) (zoom (R t) 1 G) (d.a t)

def LinearRepair.blendedTensor (d : LinearRepair R B (A-G) (H-L)) (t : T) : Field :=
  combine (zoom (R t) (R t) H) (zoom (R t) (R t) L) (d.b t)

theorem ScaledPair.metric_bounds (p : ScaledPair R B A G H L) :
    ShellField B window 2 d.blendedMetric :=
  p.innerMetric.combined p.outerMetric d.metric.estimates

theorem ScaledPair.tensor_bounds (p : ScaledPair R B A G H L) :
    ShellField B window 1 d.blendedTensor :=
  p.innerTensor.combined p.outerTensor d.tensor.estimates

theorem ScaledPair.linear_energy (p : ScaledPair R B A G H L) (n : ℕ) :
    Jet d.err n (fun t x => linearScalar (d.blendedMetric t) x -
      (cut x * linearScalar (zoom (R t) 1 A) x +
        (1-cut x) * linearScalar (zoom (R t) 1 G) x)) := by
  apply (d.scalar n).congr
  intro t x
  rw [zoom_sub]
  exact (combine_scalar (p.innerMetric.regular t) (p.outerMetric.regular t)
    (d.metric.estimates.regular t) x).symm

theorem ScaledPair.linear_momentum (p : ScaledPair R B A G H L) (i : I) (n : ℕ) :
    Jet d.err n (fun t x => linearMomentum (d.blendedTensor t) i x -
      (cut x * linearMomentum (zoom (R t) (R t) H) i x +
        (1-cut x) * linearMomentum (zoom (R t) (R t) L) i x)) := by
  apply (d.vector i n).congr
  intro t x
  rw [zoom_sub]
  exact (combine_vector (p.innerTensor.regular t) (p.outerTensor.regular t)
    (d.tensor.estimates.regular t) i x).symm

end JSPPenrose.RestCorrection
