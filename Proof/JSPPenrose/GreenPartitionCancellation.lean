module

public import JSPPenrose.EnclosureLocalization
public import JSPPenrose.IntegrableConstraints
public import JSPPenrose.GradientDecay

/-!
Finite partition identities for the scalar Green integrand. Derivatives
cancel pointwise on the neighborhood where the partition equals one.
The volume integral is recovered by summing the localized integrands.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance greenPartitionMeasurableSpace : MeasurableSpace M := borel M
local instance greenPartitionBorelSpace : BorelSpace M := ⟨rfl⟩

def scalarGreenIntegrand (data : SmoothInitialData M)
    (function test : M → ℝ) (point : M) : ℝ :=
  mvfderiv (I := 𝓡∂ 3) test point (data.gradient function point) +
    test point * data.laplacian function point

theorem scalarGreenIntegrand_continuous (data : SmoothInitialData M)
    {function test : M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test) :
    Continuous (data.scalarGreenIntegrand function test) := by
  have hpairing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun point => mvfderiv (I := 𝓡∂ 3) test point (data.gradient function point)) := by
    intro point
    exact htest.contMDiffAt.mvfderiv
      (data.gradient_smooth (hfunction.contMDiffAt (x := point))) (by simp)
  have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian function) :=
    fun point => data.laplacian_smoothAt (hfunction.contMDiffAt (x := point))
  exact hpairing.continuous.add (htest.continuous.mul hlaplacian.continuous)

theorem sum_scalarGreenIntegrand (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (tests : index → M → ℝ)
    (htests : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (tests i))
    (function : M → ℝ) {neighborhood : Set M} (hopen : IsOpen neighborhood)
    (hsum : ∀ point ∈ neighborhood, ∑ i, tests i point = 1)
    {point : M} (hpoint : point ∈ neighborhood) :
    ∑ i, data.scalarGreenIntegrand function (tests i) point = data.laplacian function point := by
  have hgerm : (fun other => ∑ i, tests i other) =ᶠ[𝓝 point] (fun _ => (1 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hpoint] with other hother
    exact hsum other hother
  have hderivative := mvfderiv_eq_of_eventuallyEq hgerm
  rw [mvfderiv_finset_sum Finset.univ tests point (fun i _ => htests i),
    mvfderiv_const] at hderivative
  have hpairing : (∑ i, mvfderiv (I := 𝓡∂ 3) (tests i) point
      (data.gradient function point)) = 0 := by
    have hvalue := congrArg
      (fun derivative : SpatialTangent point →L[ℝ] ℝ => derivative (data.gradient function point))
      hderivative
    simpa only [sum_apply, ContinuousLinearMap.zero_apply] using hvalue
  simp only [scalarGreenIntegrand, Finset.sum_add_distrib, ← Finset.sum_mul,
    hpairing, hsum point hpoint, one_mul, zero_add]

theorem sum_integral_scalarGreenIntegrand (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (tests : index → M → ℝ)
    (htests : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (tests i))
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {region neighborhood : Set M} (hcompact : IsCompact region)
    (hopen : IsOpen neighborhood) (hsubset : region ⊆ neighborhood)
    (hsum : ∀ point ∈ neighborhood, ∑ i, tests i point = 1) :
    (∑ i, ∫ point in region, data.scalarGreenIntegrand function (tests i) point ∂data.volume) =
      ∫ point in region, data.laplacian function point ∂data.volume := by
  classical
  have hintegrable (i : index) :
      IntegrableOn (data.scalarGreenIntegrand function (tests i)) region data.volume :=
    data.continuous_integrableOn_compact
      (data.scalarGreenIntegrand_continuous hfunction (htests i)) hcompact
  rw [← integral_finsetSum Finset.univ (fun i _ => hintegrable i)]
  apply setIntegral_congr_fun hcompact.isClosed.measurableSet
  intro point hpoint
  exact data.sum_scalarGreenIntegrand tests htests function hopen hsum (hsubset hpoint)

end

end JSPPenrose.SmoothInitialData
