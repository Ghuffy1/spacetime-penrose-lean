import JSPPenrose.VariableTraceData

/-! The momentum covector changes by twice the negative differential of the added trace coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}


open FiberBundle RestCorrection
variable {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ)
set_option maxHeartbeats 450000


theorem traceField.divergence (x : M) (w : SpatialTangent x) :
    (traceField data hψ).intrinsicDivergence x w =
      data.intrinsicDivergence x w + mvfderiv (I:=𝓡∂ 3) ψ x w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let B := stdOrthonormalBasis ℝ (SpatialTangent x)
  have hc := congrArg (mvfderiv (I:=𝓡∂ 3) ψ x) (B.sum_repr' w)
  rw [map_sum] at hc
  simp only [map_smul,smul_eq_mul] at hc
  rw [(traceField data hψ).intrinsicDivergence_eq_sum x B,
    data.intrinsicDivergence_eq_sum x B, ← hc]
  simp only [traceField.derivative, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  rfl

theorem traceField.trace_derivative (x : M) (u : SpatialTangent x) :
    mvfderiv (I:=𝓡∂ 3) (traceValue (traceField data hψ)) x u =
      mvfderiv (I:=𝓡∂ 3) (traceValue data) x u + 3 * mvfderiv (I:=𝓡∂ 3) ψ x u := by
  have ht : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (traceValue data) x :=
    (data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))).mdifferentiableAt
      (by simp)
  have hp := hψ.mdifferentiableAt (x:=x) (by simp)
  have hm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => 3 * ψ y) x :=
    mdifferentiableAt_const.mul hp
  rw [show traceValue (traceField data hψ) = fun y => traceValue data y + 3*ψ y from
        funext (traceField.trace (data:=data) hψ)]
  rw [mvfderiv_fun_add ht hm, mvfderiv_fun_mul (f:=fun _ : M => (3:ℝ)) mdifferentiableAt_const hp]
  simp only [mvfderiv_const, add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero, add_zero]

theorem traceField.momentum (x : M) (u : SpatialTangent x) :
    (traceField data hψ).momentumCovector x u =
      data.momentumCovector x u - 2 * mvfderiv (I:=𝓡∂ 3) ψ x u := by
  rw [SmoothInitialData.momentumCovector_apply, SmoothInitialData.momentumCovector_apply,
    traceField.divergence]
  have ht := traceField.trace_derivative (data:=data) hψ x u
  unfold traceValue at ht
  rw [ht]
  ring

theorem traceField.level (σ : HorizonSign)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    lev (traceField data hψ) σ f p = lev data σ f p + σ.factor * 2 * ψ p := by
  unfold lev SmoothInitialData.levelTensorTrace
  have hg : (traceField data hψ).unitGradient f p = data.unitGradient f p := rfl
  have hh : (traceField data hψ).levelMeanCurvature f p = data.levelMeanCurvature f p := rfl
  rw [hg,hh,traceField.apply,data.unitGradient_unit hv]
  change _ + _ * (traceValue (traceField data hψ) p - _) = _
  rw [traceField.trace]
  unfold traceValue
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData
