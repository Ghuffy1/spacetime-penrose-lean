module

public import JSPPenrose.CapillaryCoreComparison
public import JSPPenrose.LocalNormalizedScalarEquation

/-! Stability under an intrinsic residual error on a compact comparison region. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CapillaryTrace

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_add_const (data : SmoothInitialData M) (function : M → ℝ)
    (constant : ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.gradient (fun other => function other + constant) point = data.gradient function point := by
  simpa only [one_mul, one_smul, add_comm] using data.gradient_affine hfunction constant 1

theorem slopeNormSq_add_const (data : SmoothInitialData M) (function : M → ℝ)
    (constant : ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    slopeNormSq data (fun other => function other + constant) point = slopeNormSq data function point := by
  simp only [slopeNormSq, gradient_add_const data function constant hfunction]

theorem height_add_const (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (constant : ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    height data prescribed (fun other => function other + constant) scale hscale point =
      height data prescribed function scale hscale point := by
  simp only [height, slopeNormSq_add_const data function constant hfunction]

theorem fluxWeight_add_const (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (constant : ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    fluxWeight data prescribed (fun other => function other + constant) scale hscale point =
      fluxWeight data prescribed function scale hscale point := by
  simp only [fluxWeight, height_add_const data prescribed function scale hscale constant hfunction,
    slopeNormSq_add_const data function constant hfunction]

theorem correction_add_const (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (constant : ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    correction data prescribed (fun other => function other + constant) scale hscale point =
      correction data prescribed function scale hscale point := by
  simp only [correction, height_add_const data prescribed function scale hscale constant hfunction,
    slopeNormSq_add_const data function constant hfunction]

theorem traceValue_add_const (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (constant : ℝ) {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    traceValue data prescribed (fun other => function other + constant) scale hscale point =
      traceValue data prescribed function scale hscale point := by
  have hfirst := hfunction.mdifferentiableAt (by norm_num)
  have hlaplacian : data.laplacian (fun other => function other + constant) point =
      data.laplacian function point := by
    simpa only [one_mul, add_comm] using data.laplacian_affine_at function hfunction constant 1
  have hhessian (first second : SpatialTangent point) :
      data.hessianTensor (fun other => function other + constant) point first second =
        data.hessianTensor function point first second := by
    simpa only [one_mul, add_comm] using
      data.hessianTensor_affine_at function hfunction constant 1 first second
  simp only [traceValue, gradient_add_const data function constant hfirst,
    fluxWeight_add_const data prescribed function scale hscale constant hfirst,
    correction_add_const data prescribed function scale hscale constant hfirst,
    hlaplacian, hhessian]
theorem profile_residual_stability_on_compact_domain
    (data : SmoothInitialData M) (region : Set M) (hcompact : IsCompact region)
    (approximate referenceFunction prescribed : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (viscosity capillarity : ℝ) (hviscosity : 0 ≤ viscosity) (hcapillarity : 0 < capillarity)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (happroximate : ContinuousOn approximate region) (hexact : ContinuousOn referenceFunction region)
    (happroximateC2 : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 approximate point)
    (hexactC2 : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 referenceFunction point)
    (hboundary : ∀ point ∈ region,
      (point ∉ interior region ∨ (𝓡∂ 3).IsBoundaryPoint point) →
        |approximate point - referenceFunction point| ≤ bound)
    (happroximateEquation : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      |traceValue data prescribed approximate scale hscale point +
        viscosity * data.laplacian approximate point - capillarity * approximate point| ≤ capillarity * bound)
    (hexactEquation : ∀ point ∈ interior region ∩ (𝓡∂ 3).interior M,
      traceValue data prescribed referenceFunction scale hscale point +
        viscosity * data.laplacian referenceFunction point = capillarity * referenceFunction point) :
    ∀ point ∈ region, |approximate point - referenceFunction point| ≤ bound := by
  have hupper := profile_residual_comparison_on_compact_domain data region hcompact
    approximate referenceFunction prescribed scale hscale viscosity capillarity hviscosity hcapillarity bound
    happroximate hexact happroximateC2 hexactC2
    (fun point hp hside => (abs_le.mp (hboundary point hp hside)).2)
    (fun point hp => by
      have h := (abs_le.mp (happroximateEquation point hp)).1
      linarith)
    (fun point hp => (hexactEquation point hp).le)
  let shifted := fun point => approximate point + bound
  have hshiftedC2 (point : M) (hp : point ∈ interior region ∩ (𝓡∂ 3).interior M) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 shifted point :=
    (happroximateC2 point hp).add contMDiffAt_const
  have hlower := profile_subsolution_le_supersolution_on_compact_domain data region hcompact
    referenceFunction shifted prescribed scale hscale viscosity capillarity hviscosity hcapillarity
    hexact (happroximate.add continuousOn_const) hexactC2 hshiftedC2
    (fun point hp hside => by
      have h := (abs_le.mp (hboundary point hp hside)).1
      dsimp only [shifted]
      linarith)
    (fun point hp => (hexactEquation point hp).ge)
    (fun point hp => by
      have h := (abs_le.mp (happroximateEquation point hp)).2
      have htrace := traceValue_add_const data prescribed approximate scale hscale bound
        (happroximateC2 point hp)
      have hlap : data.laplacian shifted point = data.laplacian approximate point := by
        simpa only [shifted, one_mul, add_comm] using
          data.laplacian_affine_at approximate (happroximateC2 point hp) bound 1
      change traceValue data prescribed shifted scale hscale point + viscosity * data.laplacian shifted point ≤ _
      rw [htrace, hlap]
      dsimp only [shifted]
      nlinarith only [h])
  intro point hp
  apply abs_le.mpr
  constructor
  · have h := hlower point hp
    dsimp only [shifted] at h
    linarith
  · exact hupper point hp

end

end JSPPenrose.CapillaryTrace
