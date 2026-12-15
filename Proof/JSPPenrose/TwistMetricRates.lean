import JSPPenrose.TwistPolynomial

/-! The original metric has the required weighted first derivatives in the asymptotic coordinates. -/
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



open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

open scoped Matrix.Norms.Elementwise

lemma far_target (e : AsymptoticEnd X) : ∀ᶠ y in cocompact E, y ∈ e.chart.target := by
  rw [e.chart_target]
  exact tendsto_norm_cocompact_atTop.eventually_gt_atTop _

lemma matrix_rates (h : e.HasRequiredDecay d) :
    Falloff (e.metricInCoordinates d) 1 := by
  obtain ⟨q,hq,⟨C,hC,r,_,hb⟩,_⟩ := h
  apply Power.falloff _ hq
  constructor
  · filter_upwards [far_target e] with y hy
    exact (e.toSmoothCoordinateChart.metricInCoordinates_contDiffAt d hy).differentiableAt (by simp)
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with y hy
  constructor
  · simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using hb 0 (by decide) y hy
  simpa only [norm_iteratedFDeriv_one,fderiv_sub_const,Nat.cast_one] using hb 1 (by decide) y hy

lemma form_rates (h : e.HasRequiredDecay d) :
    Falloff (form e.toSmoothCoordinateChart d) (euclidean E) := by
  let L := (compL ℝ E E (Develop.Dual E) (euclidean E)).comp matrixL
  have he : L 1 = euclidean E := by
    have h0 : matrixL 1 = ContinuousLinearMap.id ℝ E := by
      change Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ) 1 = _
      rw [map_one]
      rfl
    rw [show L 1 = (euclidean E).comp (matrixL 1) from rfl,h0,comp_id]
  have hm := (matrix_rates h).comp (L.contDiff.contDiffAt (n := 1))
  rw [he] at hm
  exact hm

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
