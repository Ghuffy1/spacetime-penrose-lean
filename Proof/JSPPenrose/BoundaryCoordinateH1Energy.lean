module

public import JSPPenrose.BoundaryCoordinateGradientEnergy
public import JSPPenrose.InteriorGeneratorEnergy

/-!
The value and gradient parts of an actual sheared coordinate H1 energy
are controlled together by intrinsic energy. The smaller patch and its
constant are selected before the scalar function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {data : SmoothInitialData M}

local instance boundaryH1EnergyMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryH1EnergyBorelSpace : BorelSpace M := ⟨rfl⟩

theorem coordinate_value_square_integral_le_of_inverse_measure_bound
    (patch : BoundaryScalarPatch data) (radius : ℝ)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex),
      inverse point = patch.coordinates.parametrization point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
        (volume.restrict (ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex))) ≤
      measureBound • data.volume)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : HasCompactSupport function) :
    (∫ point in ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex),
      (function (patch.coordinates.parametrization point)) ^ 2) ≤
      measureBound.toReal * ∫ point, function point ^ 2 ∂data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  let region := ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex)
  have hregion : MeasurableSet region :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hvalue : MemLp function 2 data.volume :=
    hfunction.continuous.memLp_of_hasCompactSupport hsupport
  have hintegrable := hvalue.integrable_sq
  have hscaled := hintegrable.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hdomination
  have hequal : (fun point => function (patch.coordinates.parametrization point) ^ 2)
      =ᵐ[volume.restrict region] (fun point => function (inverse point) ^ 2) := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    rw [hinverseEq point hpoint]
  calc
    _ = ∫ point in region, function (inverse point) ^ 2 := integral_congr_ae hequal
    _ = ∫ point, function point ^ 2 ∂Measure.map inverse (volume.restrict region) :=
      (integral_map hinverse.aemeasurable hmapped.aestronglyMeasurable).symm
    _ ≤ ∫ point, function point ^ 2 ∂measureBound • data.volume :=
      integral_mono_measure hdomination
        (Eventually.of_forall fun point => sq_nonneg _) hscaled
    _ = _ := by
      rw [integral_smul_measure]
      rfl

theorem exists_smaller_patch_coordinate_H1_energy_bound
    (patch : BoundaryScalarPatch data) :
    ∃ smaller : BoundaryScalarPatch data,
      smaller.center = patch.center ∧ smaller.change = patch.change ∧
        smaller.coordinates.coordinate = patch.coordinates.coordinate ∧
        smaller.coordinates.parametrization = patch.coordinates.parametrization ∧
        ∃ constant : ℝ, 0 ≤ constant ∧
          ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
            HasCompactSupport function →
            (∫ point in ball smaller.base (3 * smaller.radius) ∩ upperHalfSpace (0 : SpatialIndex),
              function (smaller.coordinates.parametrization point) ^ 2) +
              (∫ point in ball smaller.base (3 * smaller.radius) ∩ upperHalfSpace (0 : SpatialIndex),
                ‖gradient (function ∘ smaller.coordinates.parametrization) point‖ ^ 2) ≤
              constant * data.scalarH1Energy function := by
  obtain ⟨neighborhood, hopen, hcenter, _hdomain, forward, _reverse, hforward, _hreverse,
    _coordinate, inverse, _hcoordinate, hinverse, _hcoordinateEq, hinverseEq,
    _hforwardMap, hinverseMap⟩ := patch.exists_local_measure_dominations
  obtain ⟨smaller, hsameCenter, hsameChange, hsameCoordinate, hsameParametrization,
    hsmall, hmaps⟩ := patch.exists_smaller_patch_parametrization_in_neighborhood neighborhood
      (hopen.mem_nhds hcenter)
  have hbase : smaller.base = patch.base := by
    unfold base
    rw [hsameCenter]
  let region := ball smaller.base (3 * smaller.radius) ∩ upperHalfSpace (0 : SpatialIndex)
  have htarget : region ⊆ patch.coordinates.coordinate '' neighborhood := by
    intro point hpoint
    have hhalf : point ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < point 0 from hpoint.2).le
    have htargetOld : point ∈ patch.coordinates.target := by
      refine ⟨?_, hhalf⟩
      apply closedBall_subset_closedBall hsmall
      rw [← hbase]
      exact ball_subset_closedBall hpoint.1
    refine ⟨smaller.coordinates.parametrization point,
      hmaps ⟨ball_subset_closedBall hpoint.1, hhalf⟩, ?_⟩
    rw [hsameParametrization]
    exact patch.coordinates.coordinate_parametrization point htargetOld
  have hinverseRegion : ∀ point ∈ region, inverse point = smaller.coordinates.parametrization point := by
    intro point hpoint
    rw [hsameParametrization]
    exact hinverseEq point (htarget hpoint)
  have hdomination : Measure.map inverse (volume.restrict region) ≤ forward • data.volume := by
    calc
      _ ≤ Measure.map inverse (volume.restrict (patch.coordinates.coordinate '' neighborhood)) :=
        Measure.map_mono (Measure.restrict_mono htarget le_rfl) hinverse
      _ ≤ forward • data.volume.restrict neighborhood := hinverseMap
      _ ≤ forward • data.volume := by
        gcongr
        exact Measure.restrict_le_self
  obtain ⟨gradientBound, hgradientBound, hgradient⟩ :=
    smaller.coordinate_gradient_square_integral_le_of_inverse_measure_bound
      (3 * smaller.radius) (mul_pos (by norm_num) smaller.radius_pos)
      (by dsimp only [radius]; nlinarith [smaller.outerRadius_pos])
      inverse hinverse hinverseRegion forward hforward hdomination
  refine ⟨smaller, hsameCenter, hsameChange, hsameCoordinate, hsameParametrization,
    forward.toReal + gradientBound, add_nonneg ENNReal.toReal_nonneg hgradientBound, ?_⟩
  intro function hfunction hsupport
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  have hvalue : MemLp function 2 data.volume :=
    hfunction.continuous.memLp_of_hasCompactSupport hsupport
  have henergy := data.scalarH1Density_integrable function hfunction hsupport
  have hvalueEnergy : (∫ point, function point ^ 2 ∂data.volume) ≤
      data.scalarH1Energy function := by
    apply integral_mono hvalue.integrable_sq henergy
    intro point
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hgradientEnergy : (∫ point, data.tangentNorm point
      (data.gradient function point) ^ 2 ∂data.volume) ≤ data.scalarH1Energy function := by
    apply integral_mono (data.gradient_square_integrable function hfunction hsupport) henergy
    intro point
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hvalueBound := smaller.coordinate_value_square_integral_le_of_inverse_measure_bound
    (3 * smaller.radius) inverse hinverse hinverseRegion forward hforward hdomination
    function hfunction hsupport
  have hgradientEstimate := hgradient function hfunction hsupport
  calc
    _ ≤ forward.toReal * (∫ point, function point ^ 2 ∂data.volume) +
        gradientBound * (∫ point, data.tangentNorm point
          (data.gradient function point) ^ 2 ∂data.volume) :=
      add_le_add hvalueBound hgradientEstimate
    _ ≤ forward.toReal * data.scalarH1Energy function +
        gradientBound * data.scalarH1Energy function := add_le_add
      (mul_le_mul_of_nonneg_left hvalueEnergy ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left hgradientEnergy hgradientBound)
    _ = _ := by ring

end

end JSPPenrose.BoundaryScalarPatch
