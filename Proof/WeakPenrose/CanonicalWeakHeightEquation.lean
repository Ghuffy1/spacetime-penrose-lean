module

public import WeakPenrose.CanonicalBochnerWeight
public import WeakPenrose.WeakHeightFlux

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Set
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped BigOperators ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Given the weak second equation and its coordinate flux decomposition,
the height has the local H1 weak equation with an explicit L2 source. -/
theorem exists_weak_height_solution_of_canonical_flux
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (scale : ℝ) (hscale : 0 < scale)
    {region : Set SpatialPoint} (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    (operator : FullEllipticOp 3) (htransport : operator.b = fun _ _ => 0)
    (hpotential : operator.c = fun _ => 0)
    {value function bulkSource : SpatialPoint → ℝ}
    (hvalue : ContDiffOn ℝ 1 value region) (hfunction : ContDiffOn ℝ 2 function region)
    (flux regularFlux : SpatialIndex → SpatialPoint → ℝ)
    (hregular : ∀ column, ContDiffOn ℝ 1 (regularFlux column) region)
    (hbulk : MemLp bulkSource 2 (volume.restrict region))
    (hflux : ∀ column, MemLp (flux column) 2 (volume.restrict region))
    (hregularFlux : ∀ column, MemLp (regularFlux column) 2 (volume.restrict region))
    (hregularDiv : ∀ column, MemLp (partialD column (regularFlux column)) 2 (volume.restrict region)) :
    let height := chart.profileHeightInChart data scale hscale value function
    let weight := chart.profileBochnerWeightInChart data scale hscale value function
    let bochnerFlux := fun column point =>
      weight point * chart.bochnerFluxDensity data function column point
    let bochnerDiv := fun point => weight point * chart.bochnerDivergenceDensity data function point +
      ∑ column, chart.bochnerFluxDensity data function column point *
        partialD column weight point
    MemLp height 2 (volume.restrict region) →
    (∀ row, MemLp (partialD row height) 2 (volume.restrict region)) →
    (∀ column, MemLp (bochnerFlux column) 2 (volume.restrict region)) →
    MemLp bochnerDiv 2 (volume.restrict region) →
    (∀ column, ∀ᵐ point ∂volume.restrict region,
      flux column point =
        (∑ row, operator.a point row column * partialD row height point) +
          (bochnerFlux column point + regularFlux column point)) →
    (∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ region →
      (∑ column, ∫ point in region, flux column point * partialD column test point) =
        ∫ point in region, bulkSource point * test point) →
    ∃ (weakHeight : H1amb region) (source : L2D region),
      (weakHeight 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] height ∧
      source =ᵐ[volume.restrict region] (fun point =>
        bulkSource point + (bochnerDiv point + ∑ column, partialD column (regularFlux column) point)) ∧
      IsLocalWeakSolution operator region weakHeight source := by
  dsimp only
  intro hheightLp hheightGradLp hbochnerFluxLp hbochnerDivLp hdecomposition hbulkWeak
  let height := chart.profileHeightInChart data scale hscale value function
  let weight := chart.profileBochnerWeightInChart data scale hscale value function
  let bochnerFlux := fun column point => weight point * chart.bochnerFluxDensity data function column point
  let bochnerDiv := fun point => weight point * chart.bochnerDivergenceDensity data function point +
    ∑ column, chart.bochnerFluxDensity data function column point * partialD column weight point
  let regularDiv := fun point => ∑ column, partialD column (regularFlux column) point
  let correction := fun column point => bochnerFlux column point + regularFlux column point
  let correctionSource := fun point => -(bochnerDiv point + regularDiv point)
  have hheight := chart.profileHeightInChart_contDiffOn data scale hscale hregion htarget hvalue hfunction
  have hregularDivLp : MemLp regularDiv 2 (volume.restrict region) :=
    memLp_finsetSum _ fun column _ => hregularDiv column
  have hcorrectionLp (column : SpatialIndex) : MemLp (correction column) 2 (volume.restrict region) :=
    (hbochnerFluxLp column).add (hregularFlux column)
  have hcorrectionSourceLp : MemLp correctionSource 2 (volume.restrict region) :=
    (hbochnerDivLp.add hregularDivLp).neg
  have hcorrectionWeak (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
      (hcompact : HasCompactSupport test) (hinside : tsupport test ⊆ region) :
      (∑ column, ∫ point in region, correction column point * partialD column test point) =
        ∫ point in region, correctionSource point * test point := by
    have htestLp : MemLp test 2 (volume.restrict region) :=
      memLp_two_restrict_of_continuous_hasCompactSupport htest.continuous hcompact
    have hpartialTest (column : SpatialIndex) :
        MemLp (partialD column test) 2 (volume.restrict region) :=
      memLp_two_restrict_of_continuous_hasCompactSupport
        (contDiff_partialD htest column).continuous
        (hcompact.mono' ((subset_tsupport _).trans (tsupport_partialD_subset column test)))
    have htestOne : ContDiffOn ℝ 1 test region := (htest.of_le (by simp)).contDiffOn
    have hbochnerWeak : (∑ column, ∫ point in region, bochnerFlux column point *
        partialD column test point) = -(∫ point in region, bochnerDiv point * test point) := by
      have h := chart.integral_canonical_bochnerFlux_eq_neg_divergence data hinterior
        scale hscale hregion htarget hvalue hfunction htestOne hcompact hinside
      dsimp only at h
      have hpartial (column : SpatialIndex) (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
          partialDerivative column scalar point = partialD column scalar point := by
        rw [partialD_apply]
        rfl
      simpa only [neg_mul, integral_neg, hpartial, bochnerFlux, bochnerDiv, weight] using h
    have hregularWeak : (∑ column, ∫ point in region, regularFlux column point *
        partialD column test point) = -(∫ point in region, regularDiv point * test point) := by
      simp_rw [fun column => setIntegral_mul_partialD_eq_neg hregion (hregular column)
        htest hcompact hinside column, Finset.sum_neg_distrib]
      congr 1
      unfold regularDiv
      simp only [Finset.sum_mul]
      exact (integral_finsetSum Finset.univ (fun column _ =>
        (hregularDiv column).integrable_mul htestLp)).symm
    have hsplit (column : SpatialIndex) :
        (∫ point in region, correction column point * partialD column test point) =
        (∫ point in region, bochnerFlux column point * partialD column test point) +
        (∫ point in region, regularFlux column point * partialD column test point) := by
      simp only [correction, add_mul]
      exact integral_add ((hbochnerFluxLp column).integrable_mul (hpartialTest column))
        ((hregularFlux column).integrable_mul (hpartialTest column))
    simp only [hsplit, Finset.sum_add_distrib, hbochnerWeak, hregularWeak, correctionSource,
      neg_mul, add_mul, integral_neg]
    rw [integral_add (f := fun point => bochnerDiv point * test point)
      (g := fun point => regularDiv point * test point)
      (hbochnerDivLp.integrable_mul htestLp) (hregularDivLp.integrable_mul htestLp)]
    ring
  obtain ⟨weakHeight, source, hheightAe, hsourceAe, hweak⟩ :=
    WeakComparison.exists_weak_height_solution_of_flux_subtraction hregion operator htransport hpotential
      height bulkSource correctionSource flux correction hheight hheightLp hheightGradLp hbulk
      hcorrectionSourceLp hflux hcorrectionLp hdecomposition hbulkWeak hcorrectionWeak
  exact ⟨weakHeight, source, hheightAe, by simpa only [correctionSource, sub_neg_eq_add] using hsourceAe,
    hweak⟩

end

end JSPPenrose.SmoothCoordinateChart
