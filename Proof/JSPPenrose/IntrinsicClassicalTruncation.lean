module

public import JSPPenrose.IntrinsicNonlinearExistence
public import JSPPenrose.IntrinsicClosedTruncationRegularity
public import JSPPenrose.IntrinsicClassicalEquation

/-!
The intrinsic variational solution on an actual coordinate truncation
gives a classical solution with zero artificial Dirichlet value and
prescribed physical Neumann value. The lift is added to the same regular
representative used in the variational-to-classical equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance classicalTruncationMeasurableSpace : MeasurableSpace M := borel M
local instance classicalTruncationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_classical_solution_on_actual_truncation
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftOuter : ∀ point ∈ (endChart.outerTail radius)ᶜ,
      point ∉ interior (endChart.outerTail radius)ᶜ → lift point = 0)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    ∃ solution : M → ℝ,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 solution (endChart.outerTail radius)ᶜ ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ solution (interior (endChart.outerTail radius)ᶜ) ∧
      (∀ point ∈ (endChart.outerTail radius)ᶜ,
        point ∉ interior (endChart.outerTail radius)ᶜ → solution point = 0) ∧
      (∀ point : BoundaryPoint M, point.val ∈ interior (endChart.outerTail radius)ᶜ →
        mvfderiv (I := 𝓡∂ 3) solution point.val (data.boundaryUnitNormal.value point) = -1) ∧
      ∀ point ∈ interior (endChart.outerTail radius)ᶜ, (𝓡∂ 3).IsInteriorPoint point →
        data.laplacian solution point + data.regularizedLaplacianSource solution
          drift regularizer forcing point = 0 := by
  let correctedForcing := fun point => forcing point + data.laplacian lift point
  have hcorrectedForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ correctedForcing :=
    hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
  obtain ⟨hcompact, function, hequation⟩ :=
    IntrinsicH1.exists_regularized_variational_solution_on_actual_truncation
      data endChart hdecay hcoreNonempty radius hlarge.le
      drift regularizer correctedForcing lift
      hdrift.continuous hregularizer.continuous hcorrectedForcing.continuous hlift
  obtain ⟨representative, hC2, hsmooth, hvalue, hzero, hnormal⟩ :=
    exists_regular_representative_on_closed_truncation data endChart radius hlarge hcore hcompact
      drift regularizer forcing lift hdrift hregularizer hforcing hlift hregularizerPositive
      function hequation
  have htotalEquation :=
    IntrinsicLocalPDE.total_classical_equation_of_smooth_variational_representative
      data hcompact isOpen_interior drift regularizer forcing lift
      hdrift.continuous hregularizer.continuous hforcing.continuous hlift
      function hequation representative (hsmooth.of_le (by norm_num)) hvalue
  let solution := fun point => representative point + lift point
  refine ⟨solution, hC2.add ((hlift.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffOn),
    hsmooth.add hlift.contMDiffOn, ?_, ?_, ?_⟩
  · intro point hpoint hnot
    change representative point + lift point = 0
    rw [hzero point hpoint hnot, hliftOuter point hpoint hnot, zero_add]
  · intro point hpoint
    have hrepresentativeDifferentiable :=
      (hsmooth.contMDiffAt (isOpen_interior.mem_nhds hpoint)).mdifferentiableAt (by simp)
    have hliftDifferentiable := (hlift.contMDiffAt (x := point.val)).mdifferentiableAt (by simp)
    change mvfderiv (I := 𝓡∂ 3) (fun other => representative other + lift other) point.val
      (data.boundaryUnitNormal.value point) = -1
    rw [mvfderiv_fun_add hrepresentativeDifferentiable hliftDifferentiable]
    simp only [add_apply, hnormal point hpoint, hliftNeumann point, zero_add]
  · intro point hpoint hinterior
    have h := htotalEquation point hpoint hinterior
    change data.laplacian (fun other => representative other + lift other) point +
      data.regularizedLaplacianSource (fun other => representative other + lift other)
        drift regularizer forcing point = 0
    linarith

end JSPPenrose.ManifoldMixedGraph
