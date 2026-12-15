module

public import JSPPenrose.BoundaryCoordinateH1Energy
public import JSPPenrose.SourceEvenExtensionH1
public import EllipticPdes.Regularity.Caccioppoli

/-!
The fixed radial cutoff and even reflection used by the boundary
generator graph define a bounded map from one-sided H1 energy. Combining
this estimate with the actual sheared measure and metric comparisons
controls that graph by intrinsic scalar energy.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

theorem exists_boundary_generator_graph_bound_by_upper_energy
    (patch : BoundaryScalarPatch data) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
        (domain : Set M) (function : smoothGenerators domain),
        ‖boundaryGeneratorGraph patch cutoff hcutoff function‖ ^ 2 ≤
          constant *
            ((∫ point in ball patch.base (3 * patch.radius) ∩ upperHalfSpace (0 : SpatialIndex),
                boundaryCoordinateScalar patch cutoff function point ^ 2) +
              (∫ point in ball patch.base (3 * patch.radius) ∩ upperHalfSpace (0 : SpatialIndex),
                ‖gradient (boundaryCoordinateScalar patch cutoff function) point‖ ^ 2)) := by
  let radial := boundaryGraphCutoff patch
  let region := ball patch.base (3 * patch.radius)
  have hradial : IsTestFn (univ : Set SpatialPoint) radial :=
    ⟨radial.contDiff, radial.hasCompactSupport, subset_univ _⟩
  let derivativeBound := ∑ direction : SpatialIndex, hradial.partialSupNorm direction
  let multiplierBound := max 1 derivativeBound
  have hmultiplier : 0 ≤ multiplierBound :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hradialBound (point : SpatialPoint) : ‖radial point‖ ≤ multiplierBound := by
    rw [Real.norm_eq_abs, abs_of_nonneg radial.nonneg]
    exact radial.le_one.trans (le_max_left _ _)
  have hpartialBound (direction : SpatialIndex) (point : SpatialPoint) :
      ‖partialD direction radial point‖ ≤ multiplierBound := by
    have hsum : hradial.partialSupNorm direction ≤ derivativeBound := by
      exact Finset.single_le_sum
        (s := (Finset.univ : Finset SpatialIndex))
        (f := fun index : SpatialIndex => hradial.partialSupNorm index)
        (fun index _ => hradial.partialSupNorm_nonneg index) (Finset.mem_univ direction)
    exact (hradial.abs_partialD_le direction point).trans (hsum.trans (le_max_right _ _))
  refine ⟨14 * multiplierBound ^ 2, by positivity, ?_⟩
  intro cutoff hcutoff domain function
  let scalar := boundaryCoordinateScalar patch cutoff function
  let reflected := evenExtension (0 : SpatialIndex) scalar
  let reflectedGradient := gradientExtension 0 (fun index => partialD index scalar)
  let graph := boundaryGeneratorGraph patch cutoff hcutoff function
  have hbaseRange : patch.base ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact patch.base_normal.ge
  have hunique : UniqueDiffOn ℝ
      (closedBall patch.base (3 * patch.radius) ∩ {point : SpatialPoint | 0 ≤ point 0}) := by
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange
        (mul_pos (by norm_num) patch.radius_pos)
  obtain ⟨hscalar, hpartial⟩ := memLp_partialD_on_upperHalfBall_of_contDiffOn
    (0 : SpatialIndex) patch.base (3 * patch.radius) hunique
    (boundaryCoordinateScalar_contDiff patch cutoff hcutoff function)
  obtain ⟨hreflected, hreflectedNorm⟩ := memLp_evenExtension_norm_sq_on_ball
    (0 : SpatialIndex) (3 * patch.radius) patch.base patch.base_normal hscalar
  have hgradientExists (direction : SpatialIndex) :=
    memLp_gradientExtension_norm_sq_on_ball (0 : SpatialIndex) direction
      (3 * patch.radius) patch.base patch.base_normal
      (fun index => partialD index scalar) (hpartial direction)
  choose hgradient hgradientNorm using hgradientExists
  have hvalueAE : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume]
      boundaryGeneratorValue patch cutoff function := by
    simpa only [Measure.restrict_univ] using
      boundaryGeneratorGraph_value_ae patch cutoff hcutoff function
  have hpartialAE (direction : SpatialIndex) :
      (graph direction.succ : SpatialPoint → ℝ) =ᵐ[volume]
        boundaryGeneratorGradient patch cutoff function direction := by
    simpa only [Measure.restrict_univ] using
      boundaryGeneratorGraph_partial_ae patch cutoff hcutoff function direction
  have hvalueEn := EllipticPdes.Extension.eLpNorm_cutoff_mul_le
    (S := univ) (W := region) (T := region)
    (η := radial) (v := reflected)
    MeasurableSet.univ isOpen_ball.measurableSet hradialBound
    radial.continuous.aestronglyMeasurable hreflected.aestronglyMeasurable
    (fun point hpoint => image_eq_zero_of_notMem_tsupport
      (fun hmember => hpoint (boundaryGraphCutoff_support patch hmember)))
    inter_subset_right (p := (2 : ℝ≥0∞))
  rw [Measure.restrict_univ] at hvalueEn
  have hvalueNorm : ‖graph 0‖ ≤ multiplierBound * ‖hreflected.toLp reflected‖ := by
    calc
      _ = (eLpNorm (boundaryGeneratorValue patch cutoff function) 2 volume).toReal := by
        simp only [Lp.norm_def, Measure.restrict_univ]
        rw [eLpNorm_congr_ae hvalueAE]
      _ ≤ (ENNReal.ofReal multiplierBound *
          eLpNorm reflected 2 (volume.restrict region)).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hreflected.eLpNorm_ne_top) hvalueEn
      _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmultiplier, Lp.norm_toLp]
  have hgradientNormBound (direction : SpatialIndex) :
      ‖graph direction.succ‖ ≤ multiplierBound *
        (‖(hgradient direction).toLp (reflectedGradient direction)‖ +
          ‖hreflected.toLp reflected‖) := by
    have hEn := EllipticPdes.Extension.eLpNorm_cutOp_snd_le
      (S := univ) (W := region) (T := region)
      (η := radial) (u := reflected) (g := reflectedGradient direction)
      MeasurableSet.univ isOpen_ball.measurableSet radial.contDiff
      (boundaryGraphCutoff_support patch) hradialBound direction (hpartialBound direction)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hreflected.aestronglyMeasurable (hgradient direction).aestronglyMeasurable
      inter_subset_right
    rw [Measure.restrict_univ] at hEn
    calc
      _ = (eLpNorm (boundaryGeneratorGradient patch cutoff function direction) 2 volume).toReal := by
        simp only [Lp.norm_def, Measure.restrict_univ]
        rw [eLpNorm_congr_ae (hpartialAE direction)]
      _ ≤ (ENNReal.ofReal multiplierBound *
          (eLpNorm (reflectedGradient direction) 2 (volume.restrict region) +
            eLpNorm reflected 2 (volume.restrict region))).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
            ⟨(hgradient direction).eLpNorm_ne_top, hreflected.eLpNorm_ne_top⟩)) hEn
      _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_add
          (hgradient direction).eLpNorm_ne_top hreflected.eLpNorm_ne_top,
          ENNReal.toReal_ofReal hmultiplier, Lp.norm_toLp, Lp.norm_toLp]
  have hvalueSquare : ‖graph 0‖ ^ 2 ≤
      multiplierBound ^ 2 * ‖hreflected.toLp reflected‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmultiplier (norm_nonneg _))).mpr hvalueNorm
  have hgradientSquare (direction : SpatialIndex) : ‖graph direction.succ‖ ^ 2 ≤
      2 * multiplierBound ^ 2 *
        (‖(hgradient direction).toLp (reflectedGradient direction)‖ ^ 2 +
          ‖hreflected.toLp reflected‖ ^ 2) := by
    have hsquare := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hmultiplier (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr
        (hgradientNormBound direction)
    have hcross := mul_nonneg (sq_nonneg multiplierBound)
      (sq_nonneg (‖(hgradient direction).toLp (reflectedGradient direction)‖ -
        ‖hreflected.toLp reflected‖))
    nlinarith only [hsquare, hcross]
  have hpartialIntegral : (∫ point in region ∩ upperHalfSpace (0 : SpatialIndex),
      ‖gradient scalar point‖ ^ 2) =
        ∑ direction : SpatialIndex,
          ‖(hpartial direction).toLp (partialD direction scalar)‖ ^ 2 := by
    have hpointwise (point : SpatialPoint) : ‖gradient scalar point‖ ^ 2 =
        ∑ direction : SpatialIndex, partialD direction scalar point ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro direction _
      have h := gradient_coordinate_apply scalar point direction
      change gradient scalar point direction = partialD direction scalar point at h
      rw [h]
    simp_rw [hpointwise]
    rw [integral_finsetSum _ (fun direction _ => (hpartial direction).integrable_sq)]
    apply Finset.sum_congr rfl
    intro direction _
    exact (lp_norm_sq_eq_integral_sq (hpartial direction)).symm
  have hgradientSum :
      (∑ direction : SpatialIndex, ‖(hgradient direction).toLp (reflectedGradient direction)‖ ^ 2) =
        2 * ∑ direction : SpatialIndex, ‖(hpartial direction).toLp (partialD direction scalar)‖ ^ 2 := by
    calc
      _ = ∑ direction : SpatialIndex,
          2 * ‖(hpartial direction).toLp (partialD direction scalar)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro direction _
        exact hgradientNorm direction
      _ = _ := (Finset.mul_sum ..).symm
  have hreflectionEnergy : ‖hreflected.toLp reflected‖ ^ 2 +
      (∑ direction : SpatialIndex, ‖(hgradient direction).toLp (reflectedGradient direction)‖ ^ 2) =
        2 * ((∫ point in region ∩ upperHalfSpace (0 : SpatialIndex), scalar point ^ 2) +
          (∫ point in region ∩ upperHalfSpace (0 : SpatialIndex), ‖gradient scalar point‖ ^ 2)) := by
    rw [hreflectedNorm, lp_norm_sq_eq_integral_sq hscalar, hpartialIntegral, hgradientSum]
    ring
  rw [H1amb.norm_sq_eq]
  change ‖graph 0‖ ^ 2 + (∑ direction : SpatialIndex, ‖graph direction.succ‖ ^ 2) ≤ _
  calc
    _ ≤ multiplierBound ^ 2 * ‖hreflected.toLp reflected‖ ^ 2 +
        ∑ direction : SpatialIndex, 2 * multiplierBound ^ 2 *
          (‖(hgradient direction).toLp (reflectedGradient direction)‖ ^ 2 +
            ‖hreflected.toLp reflected‖ ^ 2) :=
      add_le_add hvalueSquare (Finset.sum_le_sum (fun direction _ => hgradientSquare direction))
    _ = 7 * multiplierBound ^ 2 * ‖hreflected.toLp reflected‖ ^ 2 +
        2 * multiplierBound ^ 2 *
          (∑ direction : SpatialIndex, ‖(hgradient direction).toLp (reflectedGradient direction)‖ ^ 2) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ 7 * multiplierBound ^ 2 *
        (‖hreflected.toLp reflected‖ ^ 2 +
          ∑ direction : SpatialIndex, ‖(hgradient direction).toLp (reflectedGradient direction)‖ ^ 2) := by
      have hnonnegative : 0 ≤ ∑ direction : SpatialIndex,
          ‖(hgradient direction).toLp (reflectedGradient direction)‖ ^ 2 :=
        Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex))
          (fun direction _ => sq_nonneg _)
      have h := mul_nonneg (sq_nonneg multiplierBound) hnonnegative
      nlinarith only [h]
    _ = _ := by rw [hreflectionEnergy]; ring

section Intrinsic

variable [T2Space M]

local instance boundaryGeneratorEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryGeneratorEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_smaller_boundary_generator_graph_bound_by_global_energy
    (patch : BoundaryScalarPatch data) :
    ∃ smaller : BoundaryScalarPatch data,
      smaller.center = patch.center ∧ smaller.change = patch.change ∧
        smaller.coordinates.coordinate = patch.coordinates.coordinate ∧
        smaller.coordinates.parametrization = patch.coordinates.parametrization ∧
        ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff),
          HasCompactSupport cutoff → ∃ constant : ℝ, 0 ≤ constant ∧
            ∀ (domain : Set M), IsCompact (closure domain) →
              ∀ function : smoothGenerators domain,
                ‖boundaryGeneratorGraph smaller cutoff hcutoff function‖ ^ 2 ≤
                  constant * data.scalarH1Energy (function : M → ℝ) := by
  obtain ⟨smaller, hcenter, hchange, hcoordinate, hparametrization,
    coordinateBound, hcoordinateBound, hcoordinateEnergy⟩ :=
      patch.exists_smaller_patch_coordinate_H1_energy_bound
  obtain ⟨reflectionBound, hreflectionBound, hreflection⟩ :=
    exists_boundary_generator_graph_bound_by_upper_energy smaller
  refine ⟨smaller, hcenter, hchange, hcoordinate, hparametrization, ?_⟩
  intro cutoff hcutoff hcompact
  obtain ⟨cutoffBound, hcutoffBound, hcutoffEnergy⟩ :=
    exists_localized_scalar_energy_bound data cutoff hcutoff hcompact
  refine ⟨reflectionBound * coordinateBound * cutoffBound,
    mul_nonneg (mul_nonneg hreflectionBound hcoordinateBound) hcutoffBound, ?_⟩
  intro domain hdomain function
  have hlocal := hcoordinateEnergy (localizedScalar cutoff function)
    (localizedScalar_contMDiff cutoff hcutoff function)
    (localizedScalar_hasCompactSupport cutoff hcompact function)
  calc
    _ ≤ reflectionBound *
        ((∫ point in ball smaller.base (3 * smaller.radius) ∩ upperHalfSpace (0 : SpatialIndex),
            boundaryCoordinateScalar smaller cutoff function point ^ 2) +
          (∫ point in ball smaller.base (3 * smaller.radius) ∩ upperHalfSpace (0 : SpatialIndex),
            ‖gradient (boundaryCoordinateScalar smaller cutoff function) point‖ ^ 2)) :=
      hreflection cutoff hcutoff domain function
    _ ≤ reflectionBound * (coordinateBound *
        data.scalarH1Energy (localizedScalar cutoff function)) :=
      mul_le_mul_of_nonneg_left hlocal hreflectionBound
    _ ≤ reflectionBound * (coordinateBound *
        (cutoffBound * data.scalarH1Energy (function : M → ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcutoffEnergy domain hdomain function) hcoordinateBound)
        hreflectionBound
    _ = _ := by ring

end Intrinsic

end

end JSPPenrose.ManifoldMixedGraph
