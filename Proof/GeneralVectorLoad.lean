import GeneralLoadFields
import JSPPenrose.FiniteHessianContinuity

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open Bundle FiberBundle Filter Manifold Set CoupledWarp
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

theorem tensorDrift_contMDiffAt_one (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other
        (tensorDrift data prescribed function scale hscale other)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let e := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := e.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hp : point ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let raised : SpatialVectorField M := fun other =>
    MetricContraction.raiseIndex (data.secondFundamentalForm other)
      (slopeVector data prescribed function scale hscale other)
  have hraised : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (raised other)) point := by
    apply data.section_contMDiffAt_one_of_metric_pairings hframe e.open_baseSet hp
    intro index
    have h := tensorEvaluation_contMDiffAt_one
      ((data.tensor_smooth.contMDiffAt (x := point)).of_le (by simp))
      (slopeVector_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction)
      ((hframe.contMDiffAt e.open_baseSet hp index).of_le (by simp))
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun other => by
      change inner ℝ (MetricContraction.raiseIndex (data.secondFundamentalForm other)
        (slopeVector data prescribed function scale hscale other)) _ = _
      exact MetricContraction.raiseIndex_inner _ _ _
  apply data.section_contMDiffAt_one_of_metric_pairings hframe e.open_baseSet hp
  intro index
  have hv := (hframe.contMDiffAt e.open_baseSet hp index).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hpair := tensorEvaluation_contMDiffAt_one ((data.metric.contMDiff point).of_le (by simp)) hraised hv
  have hc := (scalar_fields_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction).2.2.1
  have hd := hfunction.mvfderiv hraised (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hdv := hfunction.mvfderiv hv (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have h := hpair.sub (hc.mul (hd.mul hdv))
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun other => by
    change inner ℝ (MetricContraction.raiseIndex
      (principalTensor data prescribed function scale hscale other) (raised other)) _ = _
    exact MetricContraction.raiseIndex_inner _ _ _

theorem vectorLoad_contMDiffAt_one (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other
        (vectorLoad data prescribed function scale hscale homotopy other)) point :=
  (contMDiffAt_const.mul
    (scalar_fields_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction).1).smul_section
      (tensorDrift_contMDiffAt_one data prescribed function scale hscale hprescribed hfunction)

end JSPPenrose.IntrinsicFixedProfileSecondMap
