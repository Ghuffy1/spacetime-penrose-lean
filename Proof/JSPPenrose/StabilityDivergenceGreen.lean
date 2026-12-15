import JSPPenrose.SurfaceVectorDivergenceCoordinates
import JSPPenrose.StabilityGreenIdentity

/-!
Integration by parts for arbitrary smooth tangent vector fields on an
actual compact induced surface.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance stabilityDivergenceGreenInstance0 : MeasurableSpace M := borel M
local instance stabilityDivergenceGreenInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityDivergenceGreenInstance2 : MeasurableSpace S := borel S
local instance stabilityDivergenceGreenInstance3 : BorelSpace S := ⟨rfl⟩

def surfaceVectorGreenIntegrand (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (test : S → ℝ) (point : S) : ℝ :=
  mvfderiv (I := 𝓡 2) test point (field point) +
    test point * surface.surfaceDivergence data field point

omit [T2Space M] [T2Space S] in
theorem surfaceVectorGreenIntegrand_continuous (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {field : SurfaceVectorField S} {test : S → ℝ}
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    Continuous (surface.surfaceVectorGreenIntegrand data field test) := by
  have hpairing : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun point => mvfderiv (I := 𝓡 2) test point (field point)) :=
    fun point => htest.contMDiffAt.mvfderiv hfield.contMDiffAt (by simp)
  have hdivergence : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceDivergence data field) :=
    fun point => surface.surfaceDivergence_smoothAt data (hfield.contMDiffAt (x := point))
  exact hpairing.continuous.add (htest.continuous.mul hdivergence.continuous)

omit [T2Space M] in
theorem surfaceVectorGreenIntegrand_eq_zero_of_notMem_tsupport
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (test : S → ℝ)
    {point : S} (hpoint : point ∉ tsupport test) :
    surface.surfaceVectorGreenIntegrand data field test point = 0 := by
  have hderivative : mvfderiv (I := 𝓡 2) test point = 0 := by
    rw [surface_mvfderiv_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hpoint)]
    exact mvfderiv_const (0 : ℝ)
  simp only [surfaceVectorGreenIntegrand, hderivative, _root_.zero_apply,
    image_eq_zero_of_notMem_tsupport hpoint, zero_mul, add_zero]

theorem integral_surfaceVectorGreenIntegrand_of_support_in_chart
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (center : S)
    (field : SurfaceVectorField S) (test : S → ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡 2) center).source) :
    (∫ point, surface.surfaceVectorGreenIntegrand data field test point
      ∂surface.inducedAreaMeasure data) = 0 := by
  let coordinate : SurfacePoint → ℝ := surfaceCoordinateTest center test
  let metric := surface.surfaceChartMetric data center
  let covector := surface.surfaceVectorCovector data center field
  let flux := SurfaceCalculus.covectorFlux metric covector
  let coordinateIntegrand : SurfacePoint → ℝ := fun point =>
    (∑ index, SurfaceCalculus.partialDerivative index coordinate point * flux point index) +
      coordinate point * SurfaceCalculus.divergence flux point
  have hcoordinate : ContDiff ℝ 1 coordinate :=
    (surfaceCoordinateTest_contDiff center test htest hsupport hsource).of_le (by simp)
  have hcoordinateSupport : HasCompactSupport coordinate :=
    surfaceCoordinateTest_hasCompactSupport center test hsupport hsource
  have htarget : tsupport coordinate ⊆ (extChartAt (𝓡 2) center).target :=
    surfaceCoordinateTest_tsupport_subset_target center test hsupport hsource
  have htargetChart {point : SurfacePoint} (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
      point ∈ (chartAt SurfacePoint center).target := by
    rwa [surfaceChart_target_eq center] at hpoint
  have hflux (point : SurfacePoint) (hpoint : point ∈ tsupport coordinate) :
      ContDiffAt ℝ 1 flux point :=
    SurfaceCalculus.covectorFlux_contDiffAt_one
      (surface.surfaceChartMetric_contDiffAt data center (htargetChart (htarget hpoint)))
      ((surface.surfaceVectorCovector_contDiffAt data center field hfield
        (htargetChart (htarget hpoint))).of_le (by simp))
      (surface.surfaceChartMetric_posDef data center (htargetChart (htarget hpoint))).det_pos
  have hzeroCoordinate : (∫ point, coordinateIntegrand point) = 0 :=
    SurfaceCalculus.integral_integrationByParts_of_support hcoordinate hflux hcoordinateSupport
  have hcoordinateZeroOutside : ∀ point, point ∉ (extChartAt (𝓡 2) center).target →
      coordinateIntegrand point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport coordinate := fun h => hpoint (htarget h)
    change (∑ index, SurfaceCalculus.partialDerivative index coordinate point * flux point index) +
      coordinate point * SurfaceCalculus.divergence flux point = 0
    simp only [SurfaceCalculus.partialDerivative, fderiv_of_notMem_tsupport ℝ houtside,
      _root_.zero_apply, zero_mul, Finset.sum_const_zero,
      image_eq_zero_of_notMem_tsupport houtside, add_zero]
  have hcoordinateIdentity (point : SurfacePoint) (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
      surface.chartAreaDensity data center point *
        surface.surfaceVectorGreenIntegrand data field test ((extChartAt (𝓡 2) center).symm point) =
      coordinateIntegrand point := by
    have hderivative := (surfaceCoordinateTest_eventuallyEq center test hpoint).fderiv_eq (𝕜 := ℝ)
    have hpartial (index : Fin 2) : SurfaceCalculus.partialDerivative index coordinate point =
        SurfaceCalculus.partialDerivative index (test ∘ (extChartAt (𝓡 2) center).symm) point := by
      change fderiv ℝ (surfaceCoordinateTest center test) point (SurfaceCalculus.direction index) = _
      rw [hderivative]
      rfl
    have hvalue : coordinate point = test ((extChartAt (𝓡 2) center).symm point) :=
      surfaceCoordinateTest_eq_on_target center test hpoint
    have hdensity : Real.sqrt (metric point).det = surface.chartAreaDensity data center point :=
      surface.surfaceChartMetric_density data center point
    have hfluxPairing :
        (∑ index, SurfaceCalculus.partialDerivative index coordinate point * flux point index) =
        surface.chartAreaDensity data center point *
          (∑ first, ∑ second, (metric point)⁻¹ first second *
            SurfaceCalculus.partialDerivative first (test ∘ (extChartAt (𝓡 2) center).symm) point *
            covector point second) := by
      simp only [flux, SurfaceCalculus.covectorFlux, SurfaceCalculus.weightedInverseMetric,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, hpartial]
      rw [← hdensity]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      ring
    have hdivergence : SurfaceCalculus.divergence flux point =
        surface.chartAreaDensity data center point *
          surface.surfaceDivergence data field ((extChartAt (𝓡 2) center).symm point) :=
      surface.divergence_surfaceVectorFlux data center field hfield hpoint
    change surface.chartAreaDensity data center point *
      (mvfderiv (I := 𝓡 2) test ((extChartAt (𝓡 2) center).symm point)
        (field ((extChartAt (𝓡 2) center).symm point)) +
      test ((extChartAt (𝓡 2) center).symm point) *
        surface.surfaceDivergence data field ((extChartAt (𝓡 2) center).symm point)) = _
    have hpair := surface.surfaceVectorCovector_pairing data center field test
      (htargetChart hpoint) (htest.mdifferentiableAt (by simp))
    change mvfderiv (I := 𝓡 2) test ((extChartAt (𝓡 2) center).symm point)
      (field ((extChartAt (𝓡 2) center).symm point)) = _ at hpair
    rw [hpair]
    dsimp only [coordinateIntegrand]
    rw [hfluxPairing, hvalue, hdivergence]
    simp only [metric, covector, extChartAt_coe_symm,
      modelWithCornersSelf_coe_symm, Function.comp_id]
    ring
  have houtside : ∀ point, point ∉ (extChartAt (𝓡 2) center).source →
      surface.surfaceVectorGreenIntegrand data field test point = 0 := by
    intro point hpoint
    exact surface.surfaceVectorGreenIntegrand_eq_zero_of_notMem_tsupport data field test
      (fun h => hpoint (hsource h))
  calc
    _ = ∫ point in (extChartAt (𝓡 2) center).source,
        surface.surfaceVectorGreenIntegrand data field test point ∂surface.inducedAreaMeasure data :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houtside).symm
    _ = ∫ point in (extChartAt (𝓡 2) center).target, surface.chartAreaDensity data center point *
        surface.surfaceVectorGreenIntegrand data field test ((extChartAt (𝓡 2) center).symm point) :=
      surface.integral_inducedArea_coordinates data center _
        (surface.surfaceVectorGreenIntegrand_continuous data hfield htest)
    _ = ∫ point in (extChartAt (𝓡 2) center).target, coordinateIntegrand point :=
      setIntegral_congr_fun (isOpen_extChartAt_target center).measurableSet hcoordinateIdentity
    _ = ∫ point, coordinateIntegrand point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hcoordinateZeroOutside
    _ = 0 := hzeroCoordinate

omit [T2Space M] in
theorem surfaceVectorGreenIntegrand_sum (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (tests : index → S → ℝ)
    (htests : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (tests i))
    (field : SurfaceVectorField S) (point : S) :
    surface.surfaceVectorGreenIntegrand data field (fun other => ∑ i, tests i other) point =
      ∑ i, surface.surfaceVectorGreenIntegrand data field (tests i) point := by
  classical
  simp only [surfaceVectorGreenIntegrand]
  rw [surface_mvfderiv_finset_sum Finset.univ tests point (fun i _ => htests i)]
  simp only [sum_apply, Finset.sum_add_distrib, Finset.sum_mul]

theorem integral_surfaceVectorGreenIntegrand_eq_zero [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (test : S → ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    (∫ point, surface.surfaceVectorGreenIntegrand data field test point
      ∂surface.inducedAreaMeasure data) = 0 := by
  classical
  obtain ⟨indices, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun center : S => (extChartAt (𝓡 2) center).source)
    (fun center => isOpen_extChartAt_source center) (by
      intro point _
      exact mem_iUnion.mpr ⟨point, mem_extChartAt_source point⟩)
  have hfiniteCover : (univ : Set S) ⊆ ⋃ center : indices, (extChartAt (𝓡 2) center.val).source := by
    intro point hpoint
    obtain ⟨center, hcenter, hsource⟩ := mem_iUnion₂.mp (hcover hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hcenter⟩, hsource⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 2) isClosed_univ (fun center : indices => (extChartAt (𝓡 2) center.val).source)
    (fun center => isOpen_extChartAt_source center.val) hfiniteCover
  have hsum (point : S) : ∑ center, partition center point = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one (mem_univ point)
  let tests : indices → S → ℝ := fun center point => partition center point * test point
  have htests (center : indices) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (tests center) :=
    (partition center).contMDiff.mul htest
  have hsumTests : (fun point => ∑ center, tests center point) = test := by
    funext point
    simp only [tests, ← Finset.sum_mul, hsum point, one_mul]
  have hsumIntegrands :
      (fun point => ∑ center, surface.surfaceVectorGreenIntegrand data field (tests center) point) =
        surface.surfaceVectorGreenIntegrand data field test := by
    funext point
    rw [← surface.surfaceVectorGreenIntegrand_sum data tests htests field point, hsumTests]
  calc
    _ = ∫ point, ∑ center, surface.surfaceVectorGreenIntegrand data field (tests center) point
        ∂surface.inducedAreaMeasure data := by rw [hsumIntegrands]
    _ = ∑ center, ∫ point, surface.surfaceVectorGreenIntegrand data field (tests center) point
        ∂surface.inducedAreaMeasure data :=
      integral_finsetSum Finset.univ (fun center _ =>
        surface.continuous_integrable_inducedArea data
          (surface.surfaceVectorGreenIntegrand_continuous data hfield (htests center)))
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro center _
      apply surface.integral_surfaceVectorGreenIntegrand_of_support_in_chart data center.val field
        (tests center) hfield (htests center) (isClosed_tsupport (tests center)).isCompact
      change tsupport ((partition center : S → ℝ) * test) ⊆ _
      exact tsupport_mul_subset_left.trans (hsubordinate center)

theorem integral_surfaceDivergence_eq_zero [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    (∫ point, surface.surfaceDivergence data field point ∂surface.inducedAreaMeasure data) = 0 := by
  have hzero := surface.integral_surfaceVectorGreenIntegrand_eq_zero data field (fun _ => 1)
    hfield contMDiff_const
  simpa only [surfaceVectorGreenIntegrand, mvfderiv_const, _root_.zero_apply,
    zero_add, one_mul] using hzero

theorem integral_surfaceDivergence_smul_eq_zero [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (test : S → ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test) :
    (∫ point, surface.surfaceDivergence data (test • field) point ∂surface.inducedAreaMeasure data) = 0 := by
  apply surface.integral_surfaceDivergence_eq_zero data
  exact fun point => htest.contMDiffAt.smul_section hfield.contMDiffAt

private theorem square_integrals {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a b : Z → ℝ) (ha : Integrable a μ) (hb : Integrable b μ)
    (hz : (∫ z, 2 * a z + b z ∂μ) = 0) :
    (∫ z, b z ∂μ) = -2 * (∫ z, a z ∂μ) := by
  rw [integral_add (ha.const_mul (2:ℝ)) hb, integral_const_mul] at hz
  linarith

set_option maxHeartbeats 430000 in
theorem integral_square_mul_surfaceDivergence [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (function : S → ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) :
    (∫ point, function point ^ 2 * surface.surfaceDivergence data field point
      ∂surface.inducedAreaMeasure data) =
      -2 * ∫ point, function point * mvfderiv (I := 𝓡 2) function point (field point)
        ∂surface.inducedAreaMeasure data := by
  have hdirection : Continuous (fun point =>
      mvfderiv (I := 𝓡 2) function point (field point)) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from
      fun point => hfunction.contMDiffAt.mvfderiv hfield.contMDiffAt (by simp)).continuous
  have hdivergence : Continuous (surface.surfaceDivergence data field) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ _ from
      fun point => surface.surfaceDivergence_smoothAt data hfield.contMDiffAt).continuous
  have hfirst := surface.continuous_integrable_inducedArea data (hfunction.continuous.mul hdirection)
  have hsecond := surface.continuous_integrable_inducedArea data
    ((hfunction.continuous.pow 2).mul hdivergence)
  have hpointwise : surface.surfaceVectorGreenIntegrand data field (function * function) =
      (fun point => 2 * (function point * mvfderiv (I := 𝓡 2) function point (field point)) +
        function point ^ 2 * surface.surfaceDivergence data field point) := by
    funext point
    change mvfderiv (I := 𝓡 2) (function * function) point (field point) +
      function point * function point * surface.surfaceDivergence data field point = _
    rw [mvfderiv_mul (hfunction.mdifferentiableAt (by simp)) (hfunction.mdifferentiableAt (by simp))]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hzero := surface.integral_surfaceVectorGreenIntegrand_eq_zero data field
    (function * function) hfield (hfunction.mul hfunction)
  rw [hpointwise] at hzero
  exact square_integrals (surface.inducedAreaMeasure data)
    (fun point => function point * mvfderiv (I := 𝓡 2) function point (field point))
    (fun point => function point ^ 2 * surface.surfaceDivergence data field point)
    hfirst hsecond hzero

end

end JSPPenrose.EmbeddedSurface
