import JSPPenrose.TraceSlackTranslation
import JSPPenrose.ConstantTraceConstraints
import JSPPenrose.PhysicalWarpedData

/-! Variable trace changes on a fixed metric, including the spatial derivative. -/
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
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 195000
open SmoothInitialData


def traceField (data : SmoothInitialData M) {ψ : M → ℝ}
    (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ) : SmoothInitialData M where
  metric := data.metric
  secondFundamentalForm := fun p => data.secondFundamentalForm p + ψ p • data.metric.inner p
  tensor_symmetric p v w := by
    change data.secondFundamentalForm p v w + ψ p * data.metric.inner p v w =
      data.secondFundamentalForm p w v + ψ p * data.metric.inner p w v
    rw [data.tensor_symmetric p v w, data.metric.symm p v w]
  tensor_smooth := data.tensor_smooth.add_section (hψ.smul_section data.metric.contMDiff)
  compact_boundary := data.compact_boundary

theorem traceField.apply (p : M) (v w : SpatialTangent p) :
    (traceField data hψ).secondFundamentalForm p v w =
      data.secondFundamentalForm p v w + ψ p * data.metric.inner p v w := rfl

theorem traceField.trace (p : M) :
    traceValue (traceField data hψ) p = traceValue data p + 3*ψ p := by
  have ht := data.affineSecondFundamental_trace 1 (ψ p) p
  simp only [one_mul] at ht
  refine Eq.trans ?_ ht
  unfold traceValue SmoothInitialData.intrinsicTrace
  simp only [traceField,SmoothInitialData.affineSecondFundamental,one_smul]

theorem traceField.energy (p : M) :
    (traceField data hψ).intrinsicEnergyDensity p =
      data.intrinsicEnergyDensity p + 2*ψ p*traceValue data p + 3*(ψ p)^2 := by
  have ht := data.affineSecondFundamental_energy 1 (ψ p) p
  simp only [one_pow,one_mul,mul_one] at ht
  refine Eq.trans ?_ (Eq.trans ht ?_)
  · have hc : (traceField data hψ).scalarCurvature p = data.scalarCurvature p := rfl
    unfold SmoothInitialData.intrinsicEnergyDensity
    rw [hc, data.affineSecondFundamental_scalarCurvature]
    unfold SmoothInitialData.intrinsicTrace
      SmoothInitialData.intrinsicTensorNormSq
    simp only [traceField,SmoothInitialData.affineSecondFundamental,one_smul]
  · unfold SmoothInitialData.intrinsicEnergyDensity traceValue
    ring

theorem traceField.derivativeOnFields {x : M} (u : SpatialTangent x) {X Y : SpatialVectorField M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    (traceField data hψ).tensorDerivativeOnFields
        (traceField data hψ).secondFundamentalForm x u X Y =
      data.tensorDerivativeOnFields data.secondFundamentalForm x u X Y +
        mvfderiv (I:=𝓡∂ 3) ψ x u * data.metric.inner x (X x) (Y x) := by
  have hk := tensorEvaluation_mdifferentiableAt
    (data.tensor_smooth.mdifferentiableAt (by simp)) hX hY
  have hg := tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (by simp)) hX hY
  have hf := hψ.mdifferentiableAt (x:=x) (by simp)
  have hbg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun y => ψ y * data.metric.inner y (X y) (Y y)) x := hf.mul hg
  have hsum := congrArg (fun derivative => derivative u) (mvfderiv_fun_add hk hbg)
  have hmul := congrArg (fun derivative => derivative u) (mvfderiv_fun_mul hf hg)
  simp only [add_apply, smul_apply, smul_eq_mul] at hsum hmul
  have hz := data.connection_metricDerivative_zero u hX hY
  have hc : (traceField data hψ).connection = data.connection := rfl
  simp only [SmoothInitialData.tensorDerivativeOnFields, hc, traceField.apply] at hz ⊢
  rw [hsum,hmul]
  linear_combination ψ x * hz

theorem traceField.derivative (x : M) (u v w : SpatialTangent x) :
    (traceField data hψ).secondFundamentalDerivative x u v w =
      data.secondFundamentalDerivative x u v w +
        mvfderiv (I:=𝓡∂ 3) ψ x u * data.metric.inner x v w := by
  rw [(traceField data hψ).secondFundamentalDerivative_eq_extend,
    data.secondFundamentalDerivative_eq_extend]
  simpa only [extend_apply_self] using
    traceField.derivativeOnFields (data:=data) hψ u
      (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint v)
      (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint w)

end JSPPenrose.FixedProfileJet.ExhaustionData
