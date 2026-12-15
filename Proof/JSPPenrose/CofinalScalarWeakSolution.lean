module

public import JSPPenrose.CofinalInteriorWeakSolution
public import JSPPenrose.RegionalBoundaryWeakLimit
public import JSPPenrose.TruncatedScalarCommonTail

/-!
Given cofinal classical truncated solutions, their common C1 limit solves
the actual scalar equation in interior and boundary weak coordinates.
The boundary residual retains the prescribed Neumann contribution.
Existence of the classical truncated solutions remains a hypothesis.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure LocalScalarWeakEquations (data : SmoothInitialData M)
    (function coefficient regularizer forcing : M → ℝ) : Prop where
  interior_equation : ∀ point, (𝓡∂ 3).IsInteriorPoint point →
    ∃ chart : SmoothCoordinateChart M, point ∈ chart.chart.source ∧
      ∃ radius > (0 : ℝ), closedBall (chart.chart point) radius ⊆ chart.chart.target ∧
        LocalWeakSol (ball (chart.chart point) radius)
          (weightedInverseMetric (chart.metricInCoordinates data)) (fun _ _ => 0) (fun _ => 0)
          (fun coordinate => Real.sqrt (chart.metricInCoordinates data coordinate).det *
            data.regularizedLaplacianSource function coefficient regularizer forcing (chart.chart.symm coordinate))
          (function ∘ chart.chart.symm) (fun direction => partialD direction (function ∘ chart.chart.symm))
  boundary_equation : ∀ point : BoundaryPoint M,
    ∃ patch : BoundaryScalarPatch data, patch.center = point ∧ ∃ radius > (0 : ℝ),
      closedBall patch.base radius ∩ range (𝓡∂ 3) ⊆ patch.coordinates.target ∧
      let metric := BoundaryShear.pulledBackMetric 0 patch.coefficient
        (BoundaryPoint.metricInBoundaryCoordinates patch.center data)
      let source := fun coordinate => Real.sqrt (metric coordinate).det *
        data.regularizedLaplacianSource function coefficient regularizer forcing
          (patch.coordinates.parametrization coordinate)
      ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
        tsupport test ⊆ ball patch.base radius →
        Integrable (fun coordinate : Fin 2 → ℝ =>
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
            BoundaryPoint.coordinateBoundaryDensity patch.center data
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) volume ∧
        IntegrableOn (coordinateWeakResidual
          (fun coordinate row column => weightedInverseMetric metric coordinate column row)
          (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test)
          (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume ∧
        (∫ coordinate in NeumannReflection.upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
          (fun coordinate row column => weightedInverseMetric metric coordinate column row)
          (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test coordinate) =
            ∫ coordinate : Fin 2 → ℝ,
              test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
                BoundaryPoint.coordinateBoundaryDensity patch.center data
                  (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)

theorem exists_C1_weak_limit_of_cofinal_classical_scalar_solutions
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (coefficient regularizer forcing lift : M → ℝ)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (domain : ℕ → Set M) (sequence : ℕ → M → ℝ)
    (hcofinal : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, compact ⊆ interior (domain index))
    (hregular : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hequation : ∀ index point, point ∈ interior (domain index) →
      (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point =
        data.regularizedLaplacianSource (sequence index) coefficient regularizer forcing point)
    (hneumann : ∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1)
    (tailBound : M → ℝ) (htailContinuous : Continuous tailBound)
    (htail : ∀ index point, point ∈ domain index → |sequence index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0)) :
    ∃ centers : Set M, centers.Countable ∧ ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point)) ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit ∧
        TendstoLocallyUniformly
          (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
          limit atTop ∧
        (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
          atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
        (∀ patch,
          TendstoUniformlyOn
            (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm)
            (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) atTop (region patch) ∧
          TendstoUniformlyOn
            (fun index => fderivWithin ℝ
              (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            atTop (region patch)) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto limit (cocompact M) (𝓝 0) ∧
        (∀ point, |limit point| ≤ tailBound point) ∧
        LocalScalarWeakEquations data limit coefficient regularizer forcing := by
  obtain ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover,
      subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, hcoordinate, hnormal, hdecay, hbound, hinterior⟩ :=
    exists_C1_limit_with_interior_weak_equations_of_cofinal_scalar_solutions endChart data
      coefficient regularizer forcing lift hcoefficient hregularizer hforcing hlift hregularizerPositive
      hliftNeumann domain sequence hcofinal hregular hequation hneumann tailBound htailContinuous htail htailDecay
  have hselectedRegular (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence (subsequence index)) point := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hcofinal compact hcompact)] with index hindex
    intro point hpoint
    exact (hregular (subsequence index)).contMDiffAt (mem_interior_iff_mem_nhds.mp (hindex hpoint))
  have hselectedEquation (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (sequence (subsequence index)) point =
          data.regularizedLaplacianSource (sequence (subsequence index)) coefficient
            (fun other => (1 : ℝ) * regularizer other) (fun other => (1 : ℝ) * forcing other) point := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hcofinal compact hcompact)] with index hindex
    intro point hpoint hinteriorPoint
    simpa only [one_mul] using hequation (subsequence index) point (hindex hpoint) hinteriorPoint
  have hselectedNeumann (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point.val
          (data.boundaryUnitNormal.value point) = -(1 : ℝ) := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hcofinal compact hcompact)] with index hindex
    intro point hpoint
    exact hneumann (subsequence index) point (hindex hpoint)
  have hboundary := boundary_weak_equations_of_regional_C1_limit_at_scale data
    (fun patch : centers => patch.val) region hcompact htarget hcover (sequence ∘ subsequence)
    limit coefficient regularizer forcing lift hcoefficient.continuous hregularizer.continuous
    hforcing.continuous hlift hliftNeumann (fun _ => 1) 1 tendsto_const_nhds
    hselectedRegular hselectedEquation hselectedNeumann hlimit
    (fun patch => (hcoordinate patch).1) (fun patch => (hcoordinate patch).2)
  refine ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover,
    subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, hcoordinate, hnormal, hdecay, hbound,
    ?_⟩
  exact {
    interior_equation := hinterior
    boundary_equation := by simpa only [one_mul] using hboundary
  }

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M} [T2Space M] [ConnectedSpace M]

theorem exists_decaying_C1_weak_limit_of_cofinal_classical_truncated_solutions
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ domain : ℕ → Set M, (∀ index, IsCompact (domain index)) →
        (∀ index, (endChart.outerTail radius)ᶜ ⊆ domain index) →
        (∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
          compact ⊆ interior (domain index)) →
        ∀ sequence : ℕ → M → ℝ,
        (∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index)) →
        (∀ index point, point ∈ domain index → point ∉ interior (domain index) → sequence index point = 0) →
        (∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
          mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1) →
        (∀ index point, point ∈ interior (domain index) → (𝓡∂ 3).IsInteriorPoint point →
          data.laplacian (sequence index) point + data.regularizedLaplacianSource (sequence index)
            coefficients.drift coefficients.regularizer coefficients.forcing point = 0) →
        ∃ limit : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit ∧
          (∀ point : BoundaryPoint M,
            mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = -1) ∧
          Tendsto limit (cocompact M) (𝓝 0) ∧
          LocalScalarWeakEquations data limit coefficients.drift coefficients.regularizer coefficients.forcing ∧
          ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
            TendstoLocallyUniformly
              (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
              limit atTop ∧
            ∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
              atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)) := by
  obtain ⟨radius, hradius, hrend, htail⟩ :=
    coefficients.exists_common_tail_for_cofinal_truncated_solutions hdecay hcoreNonempty
  obtain ⟨lift, hlift, _, _, _, hliftNeumann⟩ := data.exists_compact_neumann_lift endChart
  refine ⟨radius, hradius, hrend, ?_⟩
  intro domain hdomain hcontains hcofinal sequence hregular houter hneumann hequation
  obtain ⟨tailBound, htailContinuous, _htailNonnegative, htailDecay, htailBound⟩ :=
    htail domain hdomain hcontains hcofinal sequence hregular houter hneumann hequation
  have hequation' (index : ℕ) (point : M) (hpoint : point ∈ interior (domain index))
      (hinterior : (𝓡∂ 3).IsInteriorPoint point) :
      -data.laplacian (sequence index) point = data.regularizedLaplacianSource (sequence index)
        coefficients.drift coefficients.regularizer coefficients.forcing point := by
    have h := hequation index point hpoint hinterior
    linarith
  obtain ⟨_centers, _hcountable, _region, _hcompact, _hconvex, _hunique, _htarget, _hcover,
      subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, _hcoordinate,
      hnormal, hlimitDecay, _hbound, hweak⟩ :=
    exists_C1_weak_limit_of_cofinal_classical_scalar_solutions endChart data
      coefficients.drift coefficients.regularizer coefficients.forcing lift
      coefficients.drift_smooth coefficients.regularizer_smooth coefficients.forcing_smooth hlift
      coefficients.regularizer_pos hliftNeumann domain sequence hcofinal hregular hequation' hneumann
      tailBound htailContinuous htailBound htailDecay
  exact ⟨limit, hlimit, hnormal, hlimitDecay, hweak, subsequence, hsubsequence, hlocal, hintrinsic⟩

end ScalarEquationCoefficients

end

end JSPPenrose
