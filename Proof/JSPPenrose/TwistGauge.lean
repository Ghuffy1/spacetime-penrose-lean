import JSPPenrose.TwistCutTest
import JSPPenrose.ConformalBaseDerivative

/-! Cancellation of a gradient flux by symmetry of the spatial Hessian. -/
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

variable {η : X → ℝ} {a : ℝ}

variable {f : X → ℝ}

lemma axes_symmetric (d : SmoothInitialData X) (c : SmoothCoordinateChart X)
    {y : SpatialPoint} (hy : y ∈ c.chart.target)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (v w : SpatialTangent (c.chart.symm y)) :
    d.hessianTensor f (c.chart.symm y) v w = d.hessianTensor f (c.chart.symm y) w v := by
  let b := c.coordinateBasis hy
  have hh (i j) : d.hessianTensor f (c.chart.symm y) (b i) (b j) =
      d.hessianTensor f (c.chart.symm y) (b j) (b i) := by
    simp only [b,← c.coordinateVector_eq_basis _ hy,c.hessianTensor_eq_coordinates d f hf _ _ hy]
    exact CoordinateConformal.hessian_symmetric _ _
      (fun i j => funext fun z => c.metricInCoordinates_symmetric d z i j)
      (c.scalar_contDiffAt_of_contMDiffAt_two f hy ((hf _).of_le (by simp))) _ _
  rw [← b.sum_repr v,← b.sum_repr w]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hh,mul_left_comm]

lemma hess_symm (d : SmoothInitialData X) (hx : x ∈ (𝓡∂ 3).interior X)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (v w : SpatialTangent x) :
    d.metric.inner x (d.connection (d.gradient f) x v) w =
      d.metric.inner x (d.connection (d.gradient f) x w) v := by
  let c := interiorSmoothCoordinateChart x
  have hy : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hx
  have hh := axes_symmetric d c (c.chart.map_source hy) hf
  rw [c.chart.left_inv hy] at hh
  rw [← d.hessianTensor_apply,← d.hessianTensor_apply]
  exact hh v w

def correction (R : Potentials d) (η f : X → ℝ) (x : X) :=
  mvfderiv (I := 𝓡∂ 3) η x (flux R (d.gradient f) x)

lemma correction_eq (H : Equations R)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hn : ∀ x ∉ (𝓡∂ 3).interior X, R.N x = 0) (ha : 0 < a)
    (hz : ∀ x, R.N x ≤ 2*a → d.gradient f x = 0) :
    d.vectorGreenIntegrand (flux R (d.gradient f)) (η * (rise a ∘ R.N)) =
      correction R η f := by
  have hg : Regular (d.gradient f) := fun y => d.gradient_smooth (hf y)
  funext y
  by_cases hy : y ∈ (𝓡∂ 3).interior X
  · rw [vectorGreenIntegrand,H.gauge _ hg (hess_symm d hy hf),mul_zero,add_zero,correction]
    rcases le_or_gt (R.N y) (2*a) with h|h
    · rw [flux_value,hz y h]
      simp [q]
    refine congrArg (fun L : SpatialTangent y →L[ℝ] ℝ => L (flux R (d.gradient f) y)) ?_
    apply mvfderiv_eq_of_eventuallyEq
    filter_upwards [R.regular.continuous.continuousAt.eventually (rise_one ha h)]
      with z he
    rw [Pi.mul_apply,Function.comp_apply,he,mul_one]
  have h := hn y hy
  have he : η * (rise a ∘ R.N) =ᶠ[𝓝 y] 0 := by
    filter_upwards [R.regular.continuous.continuousAt.eventually
      (rise_zero ha (lt_of_eq_of_lt h ha))] with z he
    rw [Pi.mul_apply,Function.comp_apply,he,mul_zero,Pi.zero_apply]
  rw [vectorGreenIntegrand,he.self_of_nhds,mvfderiv_eq_of_eventuallyEq he,mvfderiv_zero,
    correction,flux_value,hz y (by rw [h]; positivity)]
  simp [q]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
