import JSPPenrose.KillingSlice
import JSPPenrose.SchwarzschildClosedShift

/-! The global Schwarzschild chart expressed on the Euclidean exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}


namespace Static.Isotropic
open SchwarzschildGraph
variable (C : P.Isotropic m) {y : SpatialPoint} {p : M}

lemma mem (p : M) : p ∈ C.chart.chart.source := by rw [C.source]; exact mem_univ _
lemma map_ext (p : M) : C.chart.chart p ∈ exterior m := by
  have h := C.chart.chart.map_source (C.mem p)
  rw [C.target] at h
  exact h

lemma valid (hy : y ∈ exterior m) : y ∈ C.chart.chart.target := by rw [C.target]; exact hy

lemma norm_eq (hy : y ∈ exterior m) :
    P.s (C.chart.chart.symm y) = lapseSq m y := by
  rw [s,C.lapse,C.chart.chart.right_inv (C.valid hy)]
  rfl

lemma metric_eq (hy : y ∈ exterior m) (v w : SpatialPoint) :
    form C.chart P.h y v w = spatialFactor m y * inner ℝ v w := by
  have ht := C.valid hy
  have he (a : SpatialPoint) :
      push C.chart _ (C.chart.inverseDifferential y a) = a :=
    DFunLike.congr_fun (C.chart.chart_differentiable.comp_symm_deriv ht) a
  rw [form_at,C.metric,C.chart.chart.right_inv ht,he,he]
  rfl

lemma shift_eq (S : Slice P) (hy : y ∈ exterior m) :
    S.normalized C.chart y = staticShiftForm m (S.metric C.chart) (S.shift C.chart) y := by
  rw [Slice.normalized,C.norm_eq hy]
  rfl

lemma shift_smooth (S : Slice P) (hy : y ∈ exterior m) :
    ContDiffAt ℝ ∞ (staticShiftForm m (S.metric C.chart) (S.shift C.chart)) y := by
  apply (S.normalized_smooth C.chart (C.valid hy)).congr_of_eventuallyEq
  have ho : IsOpen (exterior m) := isOpen_lt continuous_const continuous_norm
  exact (ho.eventually_mem hy).mono fun _ h => (C.shift_eq S h).symm

end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
