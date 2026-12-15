module

public import JSPPenrose.IntrinsicCoordinateEnergy
public import JSPPenrose.InteriorGeneratorGraph

/-!
The actual zero-extended interior generator graph has its Euclidean H1
norm controlled by intrinsic energy. The coordinate support is fixed by
the cutoff, and the comparison constant precedes the smooth generator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem zeroExtendedScalar_coordinateH1Density_support
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ chart.chart.source) :
    Function.support (coordinateH1Density (zeroExtendedScalar chart function)) ⊆
      chart.chart '' tsupport function := by
  intro point hpoint
  by_contra houtside
  have hsupport : point ∉ tsupport (zeroExtendedScalar chart function) :=
    fun hmember => houtside (zeroExtendedScalar_tsupport_subset chart function hcompact hsource hmember)
  have hzero : zeroExtendedScalar chart function point = 0 :=
    image_eq_zero_of_notMem_tsupport hsupport
  have hderivative : gradient (zeroExtendedScalar chart function) point = 0 := by
    unfold gradient
    rw [fderiv_of_notMem_tsupport ℝ hsupport, map_zero]
  exact hpoint (by simp only [coordinateH1Density, hzero, hderivative, norm_zero,
    zero_pow two_ne_zero, add_zero])

theorem zeroExtendedScalar_coordinateH1Density_eq_on_target
    (chart : SmoothCoordinateChart M) (function : M → ℝ) :
    EqOn (coordinateH1Density (zeroExtendedScalar chart function))
      (coordinateH1Density (function ∘ chart.chart.symm)) chart.chart.target := by
  intro point hpoint
  unfold coordinateH1Density
  rw [zeroExtendedScalar_eq_on_target chart function hpoint]
  have hgradient : gradient (zeroExtendedScalar chart function) point =
      gradient (function ∘ chart.chart.symm) point := by
    unfold gradient
    rw [zeroExtendedScalar_fderiv_on_target chart function hpoint]
  rw [hgradient]

theorem interiorGeneratorGraph_norm_sq_eq_coordinateH1Integral
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    {domain : Set M} (function : smoothGenerators domain) :
    ‖interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function‖ ^ 2 =
      ∫ point, coordinateH1Density
        (zeroExtendedScalar chart (localizedScalar cutoff function)) point := by
  let coordinate := zeroExtendedScalar chart (localizedScalar cutoff function)
  let htest := localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function
  have hvalue : Integrable (fun point => coordinate point ^ 2) volume := by
    have hmem : MemLp coordinate 2 volume := by
      simpa only [Measure.restrict_univ] using htest.mem_lp
    exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hpartial (direction : SpatialIndex) :
      Integrable (fun point => partialD direction coordinate point ^ 2) volume := by
    have hmem : MemLp (partialD direction coordinate) 2 volume := by
      simpa only [Measure.restrict_univ] using htest.memLp_partialD direction
    exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hgradient (point : SpatialPoint) :
      ‖gradient coordinate point‖ ^ 2 = ∑ direction : SpatialIndex,
        (partialD direction coordinate point ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro direction _
    have h := gradient_coordinate_apply coordinate point direction
    change gradient coordinate point direction = partialD direction coordinate point at h
    rw [h]
  rw [interiorGeneratorGraph_norm_sq chart cutoff hcutoff hcompact hsource function]
  change (∫ point, coordinate point ^ 2) +
    (∑ direction : SpatialIndex, ∫ point, partialD direction coordinate point ^ 2) = _
  calc
    _ = ∫ point, coordinate point ^ 2 +
        ∑ direction : SpatialIndex, (partialD direction coordinate point ^ 2) := by
      rw [integral_add hvalue (integrable_finsetSum _ (fun direction _ => hpartial direction)),
        integral_finsetSum _ (fun direction _ => hpartial direction)]
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        rw [coordinateH1Density, hgradient]

theorem interiorGeneratorGraph_norm_sq_eq_compact_coordinateH1Integral
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    {domain : Set M} (function : smoothGenerators domain) :
    ‖interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function‖ ^ 2 =
      ∫ point in chart.chart '' tsupport cutoff,
        coordinateH1Density (localizedScalar cutoff function ∘ chart.chart.symm) point := by
  rw [interiorGeneratorGraph_norm_sq_eq_coordinateH1Integral chart cutoff hcutoff hcompact hsource function]
  have hzero : ∀ point, point ∉ chart.chart '' tsupport cutoff →
      coordinateH1Density (zeroExtendedScalar chart (localizedScalar cutoff function)) point = 0 := by
    intro point hpoint
    by_contra hnonzero
    obtain ⟨original, horiginal, rfl⟩ := zeroExtendedScalar_coordinateH1Density_support
      chart (localizedScalar cutoff function)
      (localizedScalar_hasCompactSupport cutoff hcompact function)
      ((localizedScalar_tsupport cutoff function).trans hsource) hnonzero
    exact hpoint ⟨original, localizedScalar_tsupport cutoff function horiginal, rfl⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply setIntegral_congr_fun
  · exact (hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hsource)).measurableSet
  · rintro point ⟨original, horiginal, rfl⟩
    exact zeroExtendedScalar_coordinateH1Density_eq_on_target chart (localizedScalar cutoff function)
      (chart.chart.map_source (hsource horiginal))

section Intrinsic

variable [T2Space M]

local instance interiorGeneratorEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance interiorGeneratorEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_localized_scalar_energy_bound
    (data : SmoothInitialData M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (domain : Set M), IsCompact (closure domain) →
        ∀ function : smoothGenerators domain,
          data.scalarH1Energy (localizedScalar cutoff function) ≤
            constant * data.scalarH1Energy (function : M → ℝ) := by
  obtain ⟨rawBound, hrawBound⟩ := hcompact.exists_bound_of_continuousOn hcutoff.continuous.continuousOn
  let valueBound := max 0 rawBound
  have hvalueBound : 0 ≤ valueBound := le_max_left _ _
  have hvalue (point : M) : |cutoff point| ≤ valueBound := by
    by_cases hpoint : point ∈ tsupport cutoff
    · exact (hrawBound point hpoint).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hpoint, abs_zero]
      exact hvalueBound
  obtain ⟨gradientBound, hgradientBound, hgradient⟩ :=
    data.exists_global_gradient_bound_of_compact_support cutoff hcutoff hcompact
  let constant := 3 * valueBound ^ 2 + 2 * gradientBound ^ 2
  have hconstant : 0 ≤ constant := by dsimp only [constant]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro domain hdomain function
  have hpointwise (point : M) :
      data.scalarH1Density (localizedScalar cutoff function) point ≤
        constant * data.scalarH1Density (function : M → ℝ) point := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hvalueSquare : (localizedScalar cutoff function point) ^ 2 ≤
        valueBound ^ 2 * (function : M → ℝ) point ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) hvalueBound).mpr (hvalue point)
      rw [sq_abs] at h
      change (cutoff point * (function : M → ℝ) point) ^ 2 ≤ _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have hgradientPoint : data.tangentNorm point
        (data.gradient (localizedScalar cutoff function) point) ≤
          valueBound * data.tangentNorm point (data.gradient (function : M → ℝ) point) +
            |(function : M → ℝ) point| * gradientBound := by
      change data.tangentNorm point
        (data.gradient (fun other => cutoff other * (function : M → ℝ) other) point) ≤ _
      rw [data.gradient_product_at cutoff (function : M → ℝ) point
        (hcutoff.mdifferentiableAt (by simp)) (function.property.1.mdifferentiableAt (by simp))]
      simp_rw [data.tangentNorm_eq_bundle_norm]
      calc
        _ ≤ |cutoff point| * ‖data.gradient (function : M → ℝ) point‖ +
            |(function : M → ℝ) point| * ‖data.gradient cutoff point‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
            (cutoff point • data.gradient (function : M → ℝ) point)
            ((function : M → ℝ) point • data.gradient cutoff point)
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (hvalue point) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left
            (by simpa only [data.tangentNorm_eq_bundle_norm] using hgradient point) (abs_nonneg _))
    have hgradientSquare := (sq_le_sq₀ (data.tangentNorm_nonneg _ _)
      (add_nonneg (mul_nonneg hvalueBound (data.tangentNorm_nonneg _ _))
        (mul_nonneg (abs_nonneg _) hgradientBound))).mpr hgradientPoint
    have hcross := sq_nonneg
      (valueBound * data.tangentNorm point (data.gradient (function : M → ℝ) point) -
        |(function : M → ℝ) point| * gradientBound)
    have hextraValue := mul_nonneg (sq_nonneg valueBound) (sq_nonneg ((function : M → ℝ) point))
    have hextraGradient := mul_nonneg (sq_nonneg gradientBound)
      (sq_nonneg (data.tangentNorm point (data.gradient (function : M → ℝ) point)))
    have hextraValueGradient := mul_nonneg (sq_nonneg valueBound)
      (sq_nonneg (data.tangentNorm point (data.gradient (function : M → ℝ) point)))
    dsimp only [SmoothInitialData.scalarH1Density, constant]
    nlinarith [sq_abs ((function : M → ℝ) point)]
  have hfunction := data.scalarH1Density_integrable (function : M → ℝ) function.property.1
    (generator_compact_support hdomain function)
  have hlocalized := data.scalarH1Density_integrable (localizedScalar cutoff function)
    (localizedScalar_contMDiff cutoff hcutoff function)
    (localizedScalar_hasCompactSupport cutoff hcompact function)
  calc
    data.scalarH1Energy (localizedScalar cutoff function) ≤
        ∫ point, constant * data.scalarH1Density (function : M → ℝ) point ∂data.volume :=
      integral_mono hlocalized (hfunction.const_mul constant) hpointwise
    _ = constant * data.scalarH1Energy (function : M → ℝ) := integral_const_mul _ _

theorem exists_interior_generator_graph_energy_neighborhood
    (data : SmoothInitialData M) (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      ∃ hsource : neighborhood ⊆ (interiorSmoothCoordinateChart center).chart.source,
      ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
        (hcompact : HasCompactSupport cutoff) (hsubordinate : tsupport cutoff ⊆ neighborhood),
          ∃ constant : ℝ, 0 ≤ constant ∧
            ∀ (domain : Set M) (function : smoothGenerators domain),
              ‖interiorGeneratorGraph (interiorSmoothCoordinateChart center) cutoff
                hcutoff hcompact (hsubordinate.trans hsource) function‖ ^ 2 ≤
                constant * data.scalarH1Energy (localizedScalar cutoff function) := by
  obtain ⟨neighborhood, hopen, hmem, hsource, henergy⟩ :=
    exists_interior_coordinate_H1_energy_neighborhood data center hcenter
  refine ⟨neighborhood, hopen, hmem, hsource, ?_⟩
  intro cutoff hcutoff hcompact hsubordinate
  obtain ⟨constant, hconstant, hbound⟩ := henergy (tsupport cutoff) hcompact hsubordinate
  refine ⟨constant, hconstant, ?_⟩
  intro domain function
  rw [interiorGeneratorGraph_norm_sq_eq_compact_coordinateH1Integral]
  exact hbound (localizedScalar cutoff function) (localizedScalar_contMDiff cutoff hcutoff function)
    (localizedScalar_hasCompactSupport cutoff hcompact function)

theorem exists_interior_generator_graph_bound_by_global_energy
    (data : SmoothInitialData M) (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      ∃ hsource : neighborhood ⊆ (interiorSmoothCoordinateChart center).chart.source,
      ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
        (hcompact : HasCompactSupport cutoff) (hsubordinate : tsupport cutoff ⊆ neighborhood),
          ∃ constant : ℝ, 0 ≤ constant ∧
            ∀ (domain : Set M), IsCompact (closure domain) →
              ∀ function : smoothGenerators domain,
                ‖interiorGeneratorGraph (interiorSmoothCoordinateChart center) cutoff
                  hcutoff hcompact (hsubordinate.trans hsource) function‖ ^ 2 ≤
                    constant * data.scalarH1Energy (function : M → ℝ) := by
  obtain ⟨neighborhood, hopen, hmem, hsource, hgraph⟩ :=
    exists_interior_generator_graph_energy_neighborhood data center hcenter
  refine ⟨neighborhood, hopen, hmem, hsource, ?_⟩
  intro cutoff hcutoff hcompact hsubordinate
  obtain ⟨graphBound, hgraphBound, hgraphEstimate⟩ := hgraph cutoff hcutoff hcompact hsubordinate
  obtain ⟨localBound, hlocalBound, hlocalEstimate⟩ :=
    exists_localized_scalar_energy_bound data cutoff hcutoff hcompact
  refine ⟨graphBound * localBound, mul_nonneg hgraphBound hlocalBound, ?_⟩
  intro domain hdomain function
  exact (hgraphEstimate domain function).trans
    ((mul_le_mul_of_nonneg_left (hlocalEstimate domain hdomain function) hgraphBound).trans_eq
      (by ring))

end Intrinsic

end

end JSPPenrose.ManifoldMixedGraph
