module

public import ContinuationBochner.IntrinsicBochner
public import JSPPenrose.InteriorGreen

@[expose] public section

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- The weak Bochner identity uses only the first two derivatives of the
function and the first derivative of the test. -/
def bochnerGreenIntegrand (data : SmoothInitialData M)
    (function test : M → ℝ) (point : M) : ℝ :=
  data.hessianTensor function point (data.gradient function point) (data.gradient test point) -
    data.laplacian function point *
      mvfderiv (I := 𝓡∂ 3) test point (data.gradient function point) +
    test point * (data.intrinsicTensorNormSq (data.hessianTensor function) point -
      data.laplacian function point ^ 2 +
      data.ricciValue point (data.gradient function point) (data.gradient function point))

omit [T2Space M] in
private theorem bochnerGreen_from_scalarGreen (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    data.bochnerGreenIntegrand function test point =
      data.scalarGreenIntegrand (data.gradientEnergy function) test point -
        data.scalarGreenIntegrand function (fun x => test x * data.laplacian function x) point := by
  have hpairing :
      mvfderiv (I := 𝓡∂ 3) test point (data.gradient (data.gradientEnergy function) point) =
        data.hessianTensor function point (data.gradient function point) (data.gradient test point) := by
    rw [← data.gradient_pairing, data.gradientEnergy_gradient_in_chart chart hpoint function hfunction,
      data.metric.symm]
    rfl
  have hproduct :
      mvfderiv (I := 𝓡∂ 3) (fun x => test x * data.laplacian function x) point
          (data.gradient function point) =
        test point * mvfderiv (I := 𝓡∂ 3) (data.laplacian function) point (data.gradient function point) +
          data.laplacian function point * mvfderiv (I := 𝓡∂ 3) test point (data.gradient function point) := by
    rw [mvfderiv_fun_mul (htest.mdifferentiableAt (by simp))
      ((data.laplacian_smoothAt (hfunction point)).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
  unfold bochnerGreenIntegrand scalarGreenIntegrand
  rw [hpairing, hproduct, data.bochner_identity_in_chart chart hpoint function hfunction]
  ring

/-- Integration by parts twice gives the compactly supported weak Bochner
identity for a smooth function on the actual Riemannian manifold. -/
theorem integral_bochnerGreenIntegrand_on_compact_eq_zero_of_smooth
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    {region : Set M} (hregion : IsCompact region) (hsource : region ⊆ chart.chart.source)
    (hsupport : tsupport test ⊆ region) :
    IntegrableOn (data.bochnerGreenIntegrand function test) region data.volume ∧
      (∫ point in region, data.bochnerGreenIntegrand function test point ∂data.volume) = 0 := by
  let laplacianTest := fun x => test x * data.laplacian function x
  have htestCompact : HasCompactSupport test :=
    hregion.of_isClosed_subset isClosed_closure hsupport
  have hsecondCompact : HasCompactSupport laplacianTest := htestCompact.mul_right
  have hsecondSupport : tsupport laplacianTest ⊆ region :=
    tsupport_mul_subset_left.trans hsupport
  have hsecondSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ laplacianTest :=
    htest.mul (fun point => data.laplacian_smoothAt (hfunction point))
  have hfirst := chart.integral_scalarGreenIntegrand_on_compact_eq_zero data hinterior
    (data.gradientEnergy function) test (data.gradientEnergy_smooth function hfunction) htest
      htestCompact (hsupport.trans hsource) hregion hsupport
  have hsecond := chart.integral_scalarGreenIntegrand_on_compact_eq_zero data hinterior
    function laplacianTest hfunction hsecondSmooth hsecondCompact
    (hsecondSupport.trans hsource) hregion hsecondSupport
  have hequal :
      data.bochnerGreenIntegrand function test =ᵐ[data.volume.restrict region]
        fun point => data.scalarGreenIntegrand (data.gradientEnergy function) test point -
          data.scalarGreenIntegrand function laplacianTest point := by
    filter_upwards [ae_restrict_mem hregion.isClosed.measurableSet] with point hp
    exact data.bochnerGreen_from_scalarGreen chart function test hfunction htest (hsource hp)
  refine ⟨(hfirst.1.sub hsecond.1).congr hequal.symm, ?_⟩
  rw [integral_congr_ae hequal, integral_sub hfirst.1 hsecond.1, hfirst.2, hsecond.2, sub_self]

end

end JSPPenrose.SmoothInitialData
