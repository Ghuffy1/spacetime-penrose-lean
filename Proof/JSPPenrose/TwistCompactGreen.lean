import JSPPenrose.TwistInequality
import JSPPenrose.AmbientVectorGreen
import JSPPenrose.IntrinsicConormalExtension

/-! Scalar cutoff tests against a smooth field in the original measure. -/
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

lemma compact_green (d : SmoothInitialData X) (e : AsymptoticEnd X)
    {f : X → ℝ} (h : Regular V) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport f) (hb : ∀ x ∈ (𝓡∂ 3).boundary X, f x = 0) :
    Integrable (d.vectorGreenIntegrand V f) d.volume ∧
      (∫ x, d.vectorGreenIntegrand V f x ∂d.volume) = 0 := by
  have hs : Regular (f • V) := fun x => (hf x).smul_section (h x)
  have hk : IsCompact (closure {x | (f • V) x ≠ 0}) := by
    refine hc.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx hz
    exact hx (show f x • V x = 0 by rw [hz,zero_smul])
  have he : d.vectorGreenIntegrand (f • V) (fun _ => 1) = d.vectorGreenIntegrand V f := by
    funext x
    simp only [vectorGreenIntegrand,mvfderiv_const,zero_apply,one_mul,zero_add]
    rw [d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
      ((h x).mdifferentiableAt (by simp)),add_comm]
  obtain ⟨hi,_,ht⟩ := d.integral_vectorGreenIntegrand_eq_boundary e _ (fun _ => 1) hs hk
    contMDiff_const
  rw [he] at hi ht
  refine ⟨hi,?_⟩
  have hz : (∫ x in (𝓡∂ 3).boundary X, (1:ℝ) * d.boundaryNormalPairing (f • V) x
      ∂d.surfaceAreaMeasure) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [boundaryNormalPairing,dite_eq_left hx,show (f • V) x = 0 by
      change f x • V x = 0; rw [hb x hx,zero_smul],map_zero,zero_apply,mul_zero]
  rwa [hz,neg_zero] at ht

lemma continuous_numerator (R : Potentials d) : Continuous (numerator R) := by
  have hc : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (d.vectorDivergence (current R)) :=
    fun x => d.vectorDivergence_smoothAt (current_reg R x)
  have hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := 𝓡∂ 3) R.N x (current R x)) :=
    fun x => (R.regular x).mvfderiv (current_reg R x) (by simp)
  exact (R.regular.continuous.mul hc.continuous).sub hd.continuous

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
