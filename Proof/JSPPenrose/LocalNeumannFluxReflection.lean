module

public import JSPPenrose.ReflectedScalarWeakSolution

/-! Local integrable fluxes and scalar sources give the actual even Neumann reflection. -/

@[expose] public section

namespace JSPPenrose.NeumannReflection

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology

theorem local_neumann_flux_weakForm_reflection
    {dimension : ℕ} (normal : Fin dimension) (base : CoordinateSpace dimension)
    (hbase : base normal = 0) (radius : ℝ)
    (flux : Fin dimension → CoordinateSpace dimension → ℝ)
    (source : CoordinateSpace dimension → ℝ)
    (hflux : ∀ column, IntegrableOn (flux column)
      (ball base radius ∩ upperHalfSpace normal) volume)
    (hsource : IntegrableOn source (ball base radius ∩ upperHalfSpace normal) volume)
    (hequation : ∀ test : CoordinateSpace dimension → ℝ, IsTest (ball base radius) test →
      (∑ column, ∫ point in ball base radius ∩ upperHalfSpace normal,
        flux column point * partialDerivative column test point) =
          ∫ point in ball base radius ∩ upperHalfSpace normal, source point * test point) :
    ∀ test : CoordinateSpace dimension → ℝ, IsTest (ball base radius) test →
      (∑ column, ∫ point in ball base radius,
        signedExtension normal (reflectionSign normal column) (flux column) point *
          partialDerivative column test point) =
            ∫ point in ball base radius, evenExtension normal source point * test point := by
  let region := ball base radius
  let localizedFlux : Fin dimension → CoordinateSpace dimension → ℝ :=
    fun column => region.indicator (flux column)
  let localizedSource := region.indicator source
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hlocalizedFlux (column : Fin dimension) :
      IntegrableOn (localizedFlux column) (upperHalfSpace normal) volume :=
    (integrableOn_indicator_iff hregion.nullMeasurableSet).mpr (hflux column)
  have hlocalizedSource : IntegrableOn localizedSource (upperHalfSpace normal) volume :=
    (integrableOn_indicator_iff hregion.nullMeasurableSet).mpr hsource
  have hneumann (test : CoordinateSpace dimension → ℝ) (htest : IsTest region test) :
      (∑ column, ∫ point in upperHalfSpace normal,
        localizedFlux column point * partialDerivative column test point) =
          ∫ point in upperHalfSpace normal, localizedSource point * test point := by
    have hfluxIntegral (column : Fin dimension) :
        (∫ point in upperHalfSpace normal,
          localizedFlux column point * partialDerivative column test point) =
            ∫ point in region ∩ upperHalfSpace normal,
              flux column point * partialDerivative column test point := by
      have hproduct : (fun point => localizedFlux column point * partialDerivative column test point) =
          region.indicator (fun point => flux column point * partialDerivative column test point) := by
        funext point
        by_cases hpoint : point ∈ region <;> simp [localizedFlux, hpoint]
      rw [hproduct, integral_indicator hregion, Measure.restrict_restrict hregion]
    have hsourceIntegral :
        (∫ point in upperHalfSpace normal, localizedSource point * test point) =
          ∫ point in region ∩ upperHalfSpace normal, source point * test point := by
      have hproduct : (fun point => localizedSource point * test point) =
          region.indicator (fun point => source point * test point) := by
        funext point
        by_cases hpoint : point ∈ region <;> simp [localizedSource, hpoint]
      rw [hproduct, integral_indicator hregion, Measure.restrict_restrict hregion]
    simp_rw [hfluxIntegral]
    rw [hsourceIntegral]
    exact hequation test htest
  intro test htest
  have hreflect : ∀ point, reflection normal point ∈ region → point ∈ region := by
    intro point hpoint
    simpa only [region, mem_ball, reflection_dist_center normal base hbase] using hpoint
  have h := neumann_flux_weakForm_reflection normal hreflect localizedFlux localizedSource
    hlocalizedFlux hlocalizedSource hneumann test htest
  have hfluxIdentity (column : Fin dimension) :
      signedExtension normal (reflectionSign normal column) (localizedFlux column) =
        region.indicator (signedExtension normal (reflectionSign normal column) (flux column)) :=
    signedExtension_indicator_ball normal (reflectionSign normal column) radius base hbase (flux column)
  have hsourceIdentity : evenExtension normal localizedSource =
      region.indicator (evenExtension normal source) :=
    signedExtension_indicator_ball normal 1 radius base hbase source
  have hfluxIntegral (column : Fin dimension) :
      (∫ point, signedExtension normal (reflectionSign normal column) (localizedFlux column) point *
        partialDerivative column test point) =
          ∫ point in region, signedExtension normal (reflectionSign normal column) (flux column) point *
            partialDerivative column test point := by
    rw [hfluxIdentity]
    have hproduct : (fun point => region.indicator
        (signedExtension normal (reflectionSign normal column) (flux column)) point *
          partialDerivative column test point) =
        region.indicator (fun point => signedExtension normal (reflectionSign normal column)
          (flux column) point * partialDerivative column test point) := by
      funext point
      by_cases hpoint : point ∈ region <;> simp [hpoint]
    rw [hproduct, integral_indicator hregion]
  have hsourceIntegral : (∫ point, evenExtension normal localizedSource point * test point) =
      ∫ point in region, evenExtension normal source point * test point := by
    rw [hsourceIdentity]
    have hproduct : (fun point => region.indicator (evenExtension normal source) point * test point) =
        region.indicator (fun point => evenExtension normal source point * test point) := by
      funext point
      by_cases hpoint : point ∈ region <;> simp [hpoint]
    rw [hproduct, integral_indicator hregion]
  simp_rw [hfluxIntegral] at h
  rw [hsourceIntegral] at h
  exact h

end

end JSPPenrose.NeumannReflection
