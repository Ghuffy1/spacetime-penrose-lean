import JSPPenrose.TwistPlateau

/-! A pair of nested radial cutoffs and the linear gauge in end coordinates. -/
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

variable {ℓ : Develop.Dual SpatialPoint}

def riseAt (e : AsymptoticEnd X) (L : ℝ) (x : X) :=
  e.chart.source.indicator (fun z => rise L ‖e.chart z‖) x

def testAt (e : AsymptoticEnd X) (L : ℝ) (x : X) := 1 - riseAt e L x

def gaugeAt (e : AsymptoticEnd X) (L : ℝ) (ℓ : Develop.Dual SpatialPoint) (x : X) :=
  riseAt e L x * ℓ (e.chart x)

lemma on_source (hs : x ∈ e.chart.source) :
    riseAt e L =ᶠ[𝓝 x] fun y => rise L ‖e.chart y‖ := by
  filter_upwards [e.chart.open_source.mem_nhds hs] with y hy using indicator_of_mem hy _

lemma radial_smooth (hs : x ∈ e.chart.source) (L : ℝ) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (riseAt e L) x := by
  have hp := e.chart.map_source hs
  rw [e.chart_target] at hp
  have ht : e.chart x ≠ 0 := norm_pos_iff.mp (e.radius_pos.trans hp)
  have hd := ((rise_smooth L).contDiffAt.comp (e.chart x) (contDiffAt_norm ℝ ht)).contMDiffAt
  apply ContMDiffAt.congr_of_eventuallyEq _ (on_source hs)
  exact hd.comp x (e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hs))

lemma test_range (e : AsymptoticEnd X) (L : ℝ) (x : X) : testAt e L x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ e.chart.source
  · rw [testAt,(on_source h).self_of_nhds]
    exact ⟨sub_nonneg.mpr (rise_range _ _).2,sub_le_self _ (rise_range _ _).1⟩
  simp [testAt,riseAt,h]

namespace Plateau
variable (A : Plateau e R L)
include A

lemma inner_zero (hx : x ∈ insideRadius e L) : riseAt e L =ᶠ[𝓝 x] 0 := by
  filter_upwards [A.near hx] with y hy
  by_cases hs : y ∈ e.chart.source
  · exact (on_source hs).self_of_nhds.trans (rise_zero A.positive (hy hs)).self_of_nhds
  exact indicator_of_notMem hs _

lemma outside_one (hs : x ∈ e.chart.source) (ht : 2*L < ‖e.chart x‖) :
    riseAt e L =ᶠ[𝓝 x] fun _ => 1 :=
  (on_source hs).trans ((e.chart.continuousAt hs).norm.eventually (rise_one A.positive ht))

lemma test_reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (testAt e L) := by
  intro x
  apply ContMDiffAt.sub contMDiffAt_const
  by_cases hs : x ∈ e.chart.source
  · exact radial_smooth hs _
  exact contMDiffAt_const.congr_of_eventuallyEq (A.inner_zero fun h => (hs h).elim)

lemma gauge_reg (ℓ : Develop.Dual SpatialPoint) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (gaugeAt e L ℓ) := by
  intro x
  by_cases hs : x ∈ e.chart.source
  · exact (radial_smooth hs _).mul (ℓ.contDiff.contDiffAt.contMDiffAt.comp x
      (e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hs)))
  apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [A.inner_zero (x := x) fun h => (hs h).elim] with y hy
  rw [gaugeAt,hy,Pi.zero_apply,zero_mul]

lemma gauge_zero (ℓ : Develop.Dual SpatialPoint) (hn : R.N x ≤ 1/2) :
    d.gradient (gaugeAt e L ℓ) x = 0 := by
  have he : gaugeAt e L ℓ =ᶠ[𝓝 x] 0 := by
    filter_upwards [A.inner_zero (A.low _ hn)] with y hy
    rw [gaugeAt,hy,Pi.zero_apply,zero_mul]
  rw [d.gradient_eq_zero_iff,mvfderiv_eq_of_eventuallyEq he,mvfderiv_zero]

end Plateau
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
