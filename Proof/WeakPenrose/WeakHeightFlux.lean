module

public import JSPPenrose.SmoothWeakBarrier

@[expose] public section

namespace JSPPenrose.WeakComparison

noncomputable section

open Filter MeasureTheory Set
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

/-- Subtraction of a correction flux with known weak divergence gives the
actual height graph and source class for the principal divergence equation. -/
theorem exists_weak_height_solution_of_flux_subtraction
    {region : Set SpatialPoint} (hregion : IsOpen region) (operator : FullEllipticOp 3)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (height bulkSource correctionSource : SpatialPoint → ℝ)
    (flux correction : SpatialIndex → SpatialPoint → ℝ)
    (hheight : ContDiffOn ℝ 1 height region)
    (hvalue : MemLp height 2 (volume.restrict region))
    (hgradient : ∀ row, MemLp (partialD row height) 2 (volume.restrict region))
    (hbulk : MemLp bulkSource 2 (volume.restrict region))
    (hcorrectionSource : MemLp correctionSource 2 (volume.restrict region))
    (hflux : ∀ column, MemLp (flux column) 2 (volume.restrict region))
    (hcorrection : ∀ column, MemLp (correction column) 2 (volume.restrict region))
    (hdecomposition : ∀ column, ∀ᵐ point ∂volume.restrict region,
      flux column point = (∑ row, operator.a point row column * partialD row height point) +
        correction column point)
    (hbulkWeak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ region →
      (∑ column, ∫ point in region, flux column point * partialD column test point) =
        ∫ point in region, bulkSource point * test point)
    (hcorrectionWeak : ∀ test : SpatialPoint → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ region →
      (∑ column, ∫ point in region, correction column point * partialD column test point) =
        ∫ point in region, correctionSource point * test point) :
    ∃ (value : H1amb region) (source : L2D region),
      (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] height ∧
      source =ᵐ[volume.restrict region] (fun point => bulkSource point - correctionSource point) ∧
      IsLocalWeakSolution operator region value source := by
  have hgradWeak : HasWeakGradOn region height (fun row => partialD row height) := by
    intro test htest hcompact hins row
    exact setIntegral_mul_partialD_eq_neg hregion hheight htest hcompact hins row
  have hsource := hbulk.sub hcorrectionSource
  have hweightedGradient (row column : SpatialIndex) :
      MemLp (fun point => operator.a point row column * partialD row height point) 2
        (volume.restrict region) := by
    let gradient := (hgradient row).toLp (partialD row height)
    have hmem : MemLp (operator.toEllipticCoeff.actL row column gradient : SpatialPoint → ℝ)
        2 (volume.restrict region) := Lp.memLp _
    refine (memLp_congr_ae ?_).1 hmem
    filter_upwards [operator.toEllipticCoeff.actL_coeFn row column gradient,
      (hgradient row).coeFn_toLp] with point hact hgrad
    change gradient point = partialD row height point at hgrad
    rw [hact, hgrad]
  have hweak : LocalWeakSol region operator.a operator.b operator.c
      (fun point => bulkSource point - correctionSource point) height (fun row => partialD row height) := by
    intro test htest hcompact hins
    have htestLp : MemLp test 2 (volume.restrict region) :=
      memLp_two_restrict_of_continuous_hasCompactSupport htest.continuous hcompact
    have hpartialTest (column : SpatialIndex) :
        MemLp (partialD column test) 2 (volume.restrict region) :=
      memLp_two_restrict_of_continuous_hasCompactSupport
        (contDiff_partialD htest column).continuous
        (hcompact.mono' ((subset_tsupport _).trans (tsupport_partialD_subset column test)))
    have hcolumn (column : SpatialIndex) :
        (∑ row, ∫ point in region,
          operator.a point row column * partialD row height point * partialD column test point) =
        (∫ point in region, flux column point * partialD column test point) -
          ∫ point in region, correction column point * partialD column test point := by
      rw [← integral_finsetSum Finset.univ
        (f := fun row point =>
          operator.a point row column * partialD row height point * partialD column test point)
        (fun row _ =>
        (hweightedGradient row column).integrable_mul (hpartialTest column)),
        ← integral_sub (f := fun point => flux column point * partialD column test point)
          (g := fun point => correction column point * partialD column test point)
          ((hflux column).integrable_mul (hpartialTest column))
          ((hcorrection column).integrable_mul (hpartialTest column))]
      apply integral_congr_ae
      filter_upwards [hdecomposition column] with point hpoint
      rw [← Finset.sum_mul, hpoint]
      ring
    rw [htransport, hpotential]
    simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_comm]
    simp_rw [hcolumn, Finset.sum_sub_distrib, hbulkWeak test htest hcompact hins,
      hcorrectionWeak test htest hcompact hins]
    rw [← integral_sub (f := fun point => bulkSource point * test point)
      (g := fun point => correctionSource point * test point)
      (hbulk.integrable_mul htestLp) (hcorrectionSource.integrable_mul htestLp)]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by ring
  let value : H1amb region := WithLp.toLp 2
    (Fin.cons (hvalue.toLp height) (fun row => (hgradient row).toLp (partialD row height)))
  refine ⟨value, hsource.toLp (fun point => bulkSource point - correctionSource point),
    ?_, hsource.coeFn_toLp, ?_⟩
  · change hvalue.toLp height =ᵐ[volume.restrict region] height
    exact hvalue.coeFn_toLp
  · exact isLocalWeakSolution_of_localWeakSol operator hvalue hgradient hsource hgradWeak hweak

end

end JSPPenrose.WeakComparison

#print axioms JSPPenrose.WeakComparison.exists_weak_height_solution_of_flux_subtraction

