module

public import JSPPenrose.SurfaceLaplacianCoordinates
public import JSPPenrose.SurfaceEnergySpace
public import JSPPenrose.SurfaceCoordinateTest

/-!
Smooth compact Euclidean tests inside a surface chart lift to genuine
smooth surface generators. The induced Dirichlet pairing has its exact
density-weighted coordinate expression.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators RealInnerProductSpace

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def surfaceTestLift (center : S) (test : SurfacePoint → ℝ) : S → ℝ :=
  (extChartAt (𝓡 2) center).source.indicator (test ∘ (extChartAt (𝓡 2) center))

theorem surfaceTestLift_eq_on_source (center : S) (test : SurfacePoint → ℝ)
    {point : S} (hpoint : point ∈ (extChartAt (𝓡 2) center).source) :
    surfaceTestLift center test point = test ((extChartAt (𝓡 2) center) point) :=
  indicator_of_mem hpoint _

theorem surfaceTestLift_eventuallyEq (center : S) (test : SurfacePoint → ℝ)
    {point : S} (hpoint : point ∈ (extChartAt (𝓡 2) center).source) :
    surfaceTestLift center test =ᶠ[𝓝 point] test ∘ (extChartAt (𝓡 2) center) := by
  filter_upwards [(isOpen_extChartAt_source center).mem_nhds hpoint] with other hother
  exact surfaceTestLift_eq_on_source center test hother

theorem surfaceTestLift_pullback (center : S) (test : SurfacePoint → ℝ)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    surfaceTestLift center test ((extChartAt (𝓡 2) center).symm coordinate) = test coordinate := by
  rw [surfaceTestLift_eq_on_source center test
    ((extChartAt (𝓡 2) center).map_target hcoordinate),
    (extChartAt (𝓡 2) center).right_inv hcoordinate]

theorem surfaceTestLift_pullback_eventuallyEq (center : S) (test : SurfacePoint → ℝ)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    surfaceTestLift center test ∘ (extChartAt (𝓡 2) center).symm =ᶠ[𝓝 coordinate] test := by
  filter_upwards [(isOpen_extChartAt_target center).mem_nhds hcoordinate] with other hother
  exact surfaceTestLift_pullback center test hother

theorem surfaceTestLift_support_subset (center : S) (test : SurfacePoint → ℝ) :
    Function.support (surfaceTestLift center test) ⊆
      (extChartAt (𝓡 2) center).symm '' tsupport test := by
  intro point hpoint
  by_cases hsource : point ∈ (extChartAt (𝓡 2) center).source
  · refine ⟨(extChartAt (𝓡 2) center) point, ?_,
      (extChartAt (𝓡 2) center).left_inv hsource⟩
    apply subset_tsupport test
    intro hzero
    apply hpoint
    rw [surfaceTestLift_eq_on_source center test hsource, hzero]
  · exact False.elim (hpoint (indicator_of_notMem hsource _))

theorem surfaceTestLift_tsupport_subset (center : S) (test : SurfacePoint → ℝ)
    (hcompact : HasCompactSupport test)
    (htarget : tsupport test ⊆ (extChartAt (𝓡 2) center).target) :
    tsupport (surfaceTestLift center test) ⊆
      (extChartAt (𝓡 2) center).symm '' tsupport test := by
  apply closure_minimal (surfaceTestLift_support_subset center test)
  exact (hcompact.image_of_continuousOn ((continuousOn_extChartAt_symm center).mono htarget)).isClosed

theorem surfaceTestLift_tsupport_subset_source (center : S) (test : SurfacePoint → ℝ)
    (hcompact : HasCompactSupport test)
    (htarget : tsupport test ⊆ (extChartAt (𝓡 2) center).target) :
    tsupport (surfaceTestLift center test) ⊆ (extChartAt (𝓡 2) center).source := by
  rintro point hpoint
  obtain ⟨coordinate, hcoordinate, rfl⟩ :=
    surfaceTestLift_tsupport_subset center test hcompact htarget hpoint
  exact (extChartAt (𝓡 2) center).map_target (htarget hcoordinate)

theorem surfaceTestLift_contMDiff (center : S) (test : SurfacePoint → ℝ)
    (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (htarget : tsupport test ⊆ (extChartAt (𝓡 2) center).target) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surfaceTestLift center test) := by
  intro point
  by_cases hsource : point ∈ (extChartAt (𝓡 2) center).source
  · exact (htest.contMDiff.contMDiffAt.comp point
      (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsource))).congr_of_eventuallyEq
        (surfaceTestLift_eventuallyEq center test hsource)
  · have houtside : point ∉ tsupport (surfaceTestLift center test) :=
      fun h => hsource (surfaceTestLift_tsupport_subset_source center test hcompact htarget h)
    have hzero : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ => (0 : ℝ)) point := contMDiffAt_const
    exact hzero.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp houtside)

def surfaceTestGenerator (center : S) (test : SurfacePoint → ℝ)
    (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test)
    (htarget : tsupport test ⊆ (extChartAt (𝓡 2) center).target) :
    SurfaceEnergy.smoothFunctions S :=
  ⟨surfaceTestLift center test, surfaceTestLift_contMDiff center test htest hcompact htarget⟩

theorem surfaceTestLift_partial_pullback (center : S) (test : SurfacePoint → ℝ)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target)
    (index : Fin 2) :
    SurfaceCalculus.partialDerivative index
        (surfaceTestLift center test ∘ (extChartAt (𝓡 2) center).symm) coordinate =
      SurfaceCalculus.partialDerivative index test coordinate := by
  unfold SurfaceCalculus.partialDerivative
  rw [(surfaceTestLift_pullback_eventuallyEq center test hcoordinate).fderiv_eq]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace S]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩

theorem generator_dirichletForm_surfaceTest (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S)
    (function : SurfaceEnergy.EnergyGenerator surface data)
    (test : SurfacePoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test)
    (htarget : tsupport test ⊆ (extChartAt (𝓡 2) center).target) :
    SurfaceEnergy.H1.dirichletForm surface data
        (function : SurfaceEnergy.H1 surface data)
        ((show SurfaceEnergy.EnergyGenerator surface data from
          surfaceTestGenerator center test htest hcompact htarget) : SurfaceEnergy.H1 surface data) =
      ∫ coordinate in (extChartAt (𝓡 2) center).target,
        surface.chartAreaDensity data center coordinate *
          (∑ i, ∑ j, (surface.surfaceChartMetric data center coordinate)⁻¹ i j *
            SurfaceCalculus.partialDerivative i
              ((SurfaceEnergy.EnergyGenerator.toSmooth surface data function : S → ℝ) ∘
                (extChartAt (𝓡 2) center).symm) coordinate *
            SurfaceCalculus.partialDerivative j test coordinate) := by
  let first : SurfaceEnergy.smoothFunctions S := SurfaceEnergy.EnergyGenerator.toSmooth surface data function
  let second : SurfaceEnergy.smoothFunctions S := surfaceTestGenerator center test htest hcompact htarget
  have hzero : ∀ point, point ∉ (extChartAt (𝓡 2) center).source →
      SurfaceEnergy.gradientPairing surface data first second point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport (second : S → ℝ) :=
      fun h => hpoint (surfaceTestLift_tsupport_subset_source center test hcompact htarget h)
    have hderivative : mvfderiv (I := 𝓡 2) (second : S → ℝ) point = 0 := by
      rw [surface_mvfderiv_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp houtside)]
      exact mvfderiv_const (0 : ℝ)
    have hgradient : surface.surfaceGradient data second point = 0 := by
      apply (surface.surfaceGradient_eq_zero_iff data (second : S → ℝ) point).mpr
      exact hderivative
    change surface.inducedMetric data point (surface.surfaceGradient data first point)
      (surface.surfaceGradient data second point) = 0
    rw [hgradient, map_zero]
  rw [SurfaceEnergy.H1.dirichletForm_coe]
  change (∫ point, SurfaceEnergy.gradientPairing surface data first second point
    ∂surface.inducedAreaMeasure data) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    surface.integral_inducedArea_coordinates data center _
      (SurfaceEnergy.gradientPairing_continuous surface data first second)]
  apply setIntegral_congr_fun (isOpen_extChartAt_target center).measurableSet
  intro coordinate hcoordinate
  change surface.chartAreaDensity data center coordinate *
    surface.inducedMetric data ((extChartAt (𝓡 2) center).symm coordinate)
      (surface.surfaceGradient data first ((extChartAt (𝓡 2) center).symm coordinate))
      (surface.surfaceGradient data second ((extChartAt (𝓡 2) center).symm coordinate)) = _
  rw [surface.surfaceGradient_pairing_eq_coordinates data center first second hcoordinate
    (first.property.mdifferentiable (by simp) _) (second.property.mdifferentiable (by simp) _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show SurfaceCalculus.partialDerivative j
      ((second : S → ℝ) ∘ (extChartAt (𝓡 2) center).symm) coordinate =
      SurfaceCalculus.partialDerivative j test coordinate from
    surfaceTestLift_partial_pullback center test hcoordinate j]

end

end JSPPenrose.EmbeddedSurface
