import JSPPenrose.StationaryMinimum
import JSPPenrose.TwistEquations
import JSPPenrose.TwistOriginalDecay

/-! Control of the drift term by causality and interior positivity from any nonzero lapse. -/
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

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


lemma causal_gradient (hn : 0 ≤ R.N x) (hu : 0 ≤ R.u x) (f : X → ℝ) :
    -δ f x (R.Y x) ≤ Real.sqrt (pair d (d.gradient f) (d.gradient f) x) * R.u x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have hy : ‖R.Y x‖ ≤ R.u x := by
    have h : inner ℝ (R.Y x) (R.Y x) ≤ (R.u x)^2 := sub_nonneg.mp hn
    rw [real_inner_self_eq_norm_sq] at h
    exact le_of_sq_le_sq h hu
  rw [← d.gradient_pairing f]
  change -inner ℝ (d.gradient f x) (R.Y x) ≤
    Real.sqrt (inner ℝ (d.gradient f x) (d.gradient f x)) * _
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))

theorem Equations.positive [PreconnectedSpace X] (H : Equations R)
    (nn : ∀ z, 0 ≤ R.u z) (nz : ∃ z, R.u z ≠ 0) :
    ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x := by
  let V := d.gradient (tau d)
  let c := fun z => max (d.intrinsicEnergyDensity z +
    d.intrinsicTensorNormSq d.secondFundamentalForm z + Real.sqrt (pair d V V z)) 0
  have hv : Regular V := fun z => d.gradient_smooth (tau_reg d z)
  have ht : Continuous (d.intrinsicTensorNormSq d.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr fun z =>
      (d.intrinsicTensorNormSq_smoothAt d.tensor_smooth.contMDiffAt).continuousAt
  have hc : Continuous c := ((d.intrinsicEnergyDensity_smooth.continuous.add ht).add
    (pair_reg d hv hv).continuous.sqrt).max continuous_const
  have hs (z : X) (_ : z ∈ (𝓡∂ 3).interior X) :
      d.laplacian R.u z ≤ c z * R.u z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (nn z))
    have h := causal_gradient (H.active z).2.1 (nn z) (tau d)
    dsimp only [V]
    linarith only [H.scalar z,h]
  intro z hz
  refine (nn z).lt_of_ne ?_
  intro h
  obtain ⟨y,hy⟩ := nz
  exact hy (zero_all d R.u R.lapse c hc (fun _ => le_max_right _ _) nn hs z hz h.symm y)

lemma StationaryEnd.lapse_nonzero [T2Space X]
    {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
    (A : StationaryEnd e R t v) : ∃ z, R.u z ≠ 0 := by
  obtain ⟨y,hy⟩ := (A.lapse.limit.eventually_const_lt A.time).exists
  exact ⟨_,hy.ne'⟩

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
