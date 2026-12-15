import JSPPenrose.TwistDual

/-! Pass from the original asymptotic end estimates to convergence of the metric as a linear map. -/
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

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

structure End (e : AsymptoticEnd X) (d : SmoothInitialData X) : Prop where
  decay : e.HasRequiredDecay d
  core : e.compactSet.Nonempty

namespace End
variable (D : End e d)

omit [T2Space X] in
lemma cover (e : AsymptoticEnd X) : ∀ᶠ x in cocompact X, x ∈ e.chart.source := by
  rw [e.chart_source]
  exact e.compactSet_isCompact.compl_mem_cocompact

variable [ConnectedSpace X]
include D

lemma radius : Tendsto (fun x => ‖e.chart x‖) (cocompact X) atTop := by
  apply Filter.tendsto_atTop.2
  intro L
  let a := max L e.radius
  have hle : e.radius ≤ a := le_max_right _ _
  have h := (e.isCompact_compl_outerTail d D.decay D.core hle).compl_mem_cocompact
  rw [compl_compl] at h
  filter_upwards [h] with x hx
  obtain ⟨z,hz,rfl⟩ := hx
  have ht : z ∈ e.chart.target := by rw [e.chart_target]; exact hle.trans_lt hz
  rw [e.chart.right_inv ht]
  exact (le_max_left _ _).trans (le_of_lt hz)

lemma escape : Tendsto e.chart (cocompact X) (cocompact E) := by
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  exact D.radius

open scoped Matrix.Norms.Elementwise in
lemma metric : Tendsto (fun x => form e.toSmoothCoordinateChart d (e.chart x)) (cocompact X)
    (𝓝 (euclidean E)) := by
  have hm := (e.metricInCoordinates_tendsto_one d D.decay).comp D.escape
  have hl := (matrixL.continuous.tendsto _).comp hm
  have hid : matrixL 1 = ContinuousLinearMap.id ℝ E := by
    change Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ) 1 = _
    rw [map_one]
    rfl
  rw [hid] at hl
  let L := compL ℝ E E (Develop.Dual E) (euclidean E)
  have h0 : L (ContinuousLinearMap.id ℝ E) = euclidean E := rfl
  have ht := (L.continuous.tendsto _).comp hl
  rw [h0] at ht
  exact ht

lemma inverse : Tendsto (fun x => (form e.toSmoothCoordinateChart d (e.chart x)).inverse)
    (cocompact X) (𝓝 (euclidean E).inverse) :=
  (inverse_euclidean.contDiffAt_map_inverse (n := ∞)).continuousAt.tendsto.comp D.metric

end End
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
