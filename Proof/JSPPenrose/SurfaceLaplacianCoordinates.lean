module

public import JSPPenrose.SurfaceCoordinateFrame

/-!
The intrinsic induced-surface Hessian and Laplacian equal the concrete
two-dimensional Christoffel and inverse-metric coordinate formulas.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Module Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceConnection_coordinate_pairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (first second lower : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
      (surface.surfaceConnection data (surfaceCoordinateVector center second)
        ((chartAt SurfacePoint center).symm coordinate)
        (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)))
      (surfaceCoordinateVector center lower ((chartAt SurfacePoint center).symm coordinate)) =
      (SurfaceCalculus.partialDerivative first
          (fun x => surface.surfaceChartMetric data center x lower second) coordinate +
        SurfaceCalculus.partialDerivative second
          (fun x => surface.surfaceChartMetric data center x first lower) coordinate -
        SurfaceCalculus.partialDerivative lower
          (fun x => surface.surfaceChartMetric data center x first second) coordinate) / 2 := by
  have hpoint := (chartAt SurfacePoint center).map_target hcoordinate
  have hfield (index : Fin 2) :=
    (surfaceCoordinateVector_smoothAt center index hpoint).mdifferentiableAt (by simp)
  rw [surface.surfaceConnection_pairing_eq_koszul data (hfield first) (hfield second) (hfield lower)]
  simp only [surfaceKoszulExpression,
    surface.surfaceCoordinateMetric_derivative data center first second lower hcoordinate,
    surface.surfaceCoordinateMetric_derivative data center second lower first hcoordinate,
    surface.surfaceCoordinateMetric_derivative data center lower first second hcoordinate,
    surfaceCoordinateVector_commute center first lower hpoint,
    surfaceCoordinateVector_commute center second first hpoint,
    surfaceCoordinateVector_commute center lower second hpoint, map_zero, sub_zero, add_zero]
  have hsecondLower : (fun x => surface.surfaceChartMetric data center x second lower) =
      (fun x => surface.surfaceChartMetric data center x lower second) := by
    funext x
    exact surface.surfaceChartMetric_symmetric data center x second lower
  have hlowerFirst : (fun x => surface.surfaceChartMetric data center x lower first) =
      (fun x => surface.surfaceChartMetric data center x first lower) := by
    funext x
    exact surface.surfaceChartMetric_symmetric data center x lower first
  rw [hsecondLower, hlowerFirst]

theorem surfaceConnection_coordinate_formula (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceConnection data (surfaceCoordinateVector center second)
      ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)) =
      ∑ upper, SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
        coordinate upper first second •
          surfaceCoordinateVector center upper ((chartAt SurfacePoint center).symm coordinate) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let basis := surfaceCoordinateBasis center hcoordinate
  let vector := surface.surfaceConnection data (surfaceCoordinateVector center second)
    ((chartAt SurfacePoint center).symm coordinate)
    (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))
  have hrepr (upper : Fin 2) : basis.repr vector upper =
      SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
        coordinate upper first second := by
    rw [congrFun (MetricContraction.basis_repr_eq_inverse_gram basis vector) upper]
    change ∑ lower, (Matrix.gram ℝ (surfaceCoordinateBasis center hcoordinate))⁻¹ upper lower *
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate) vector
        (surfaceCoordinateBasis center hcoordinate lower) = _
    rw [surface.surfaceChartMetric_gram data center hcoordinate]
    simp only [← surfaceCoordinateVector_eq_basis center hcoordinate]
    simp_rw [vector, surface.surfaceConnection_coordinate_pairing data center first second _ hcoordinate]
    unfold SurfaceCalculus.coordinateChristoffel
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro lower _
    ring
  calc
    vector = ∑ upper, basis.repr vector upper • basis upper := (basis.sum_repr vector).symm
    _ = _ := by
      simp only [hrepr, basis, ← surfaceCoordinateVector_eq_basis center hcoordinate]

theorem surfaceScalar_secondDerivative_inCoordinates (center : S) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) (first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    mvfderiv (I := 𝓡 2)
      (fun point => mvfderiv (I := 𝓡 2) function point (surfaceCoordinateVector center second point))
      ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.partialDerivative first
        (SurfaceCalculus.partialDerivative second (function ∘ (chartAt SurfacePoint center).symm))
        coordinate := by
  letI : IsManifold (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 2 S)
  letI : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  have hvector := surfaceCoordinateVector_smoothAt center second
    ((chartAt SurfacePoint center).map_target hcoordinate)
  have hderivative := hfunction.contMDiffAt.mvfderiv hvector (by simp)
  apply surfaceCoordinateVector_derivative_of_eq center first hcoordinate
    (hderivative.mdifferentiableAt (by simp))
  intro x hx
  exact surfaceCoordinateVector_derivative center second hx
    (hfunction.mdifferentiableAt (by simp))

theorem surfaceHessian_eq_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) (first second : Fin 2)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceHessian data function ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate))
      (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) =
      SurfaceCalculus.coordinateHessian (surface.surfaceChartMetric data center)
        (function ∘ (chartAt SurfacePoint center).symm) coordinate first second := by
  have hvector := (surfaceCoordinateVector_smoothAt center second
    ((chartAt SurfacePoint center).map_target hcoordinate)).mdifferentiableAt (by simp)
  rw [surface.surfaceHessian_apply_of_field data hfunction.contMDiffAt hvector,
    surfaceScalar_secondDerivative_inCoordinates center function hfunction first second hcoordinate,
    surface.surfaceConnection_coordinate_formula data center first second hcoordinate]
  simp only [map_sum, map_smul, smul_eq_mul, SurfaceCalculus.coordinateHessian]
  apply congrArg (fun value => SurfaceCalculus.partialDerivative first
    (SurfaceCalculus.partialDerivative second (function ∘ (chartAt SurfacePoint center).symm))
      coordinate - value)
  apply Finset.sum_congr rfl
  intro upper _
  rw [surfaceCoordinateVector_derivative center upper hcoordinate
    (hfunction.mdifferentiableAt (by simp))]

theorem surfaceLaplacian_eq_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    surface.surfaceLaplacian data function ((extChartAt (𝓡 2) center).symm coordinate) =
      SurfaceCalculus.coordinateLaplacian (surface.surfaceChartMetric data center)
        (function ∘ (extChartAt (𝓡 2) center).symm) coordinate := by
  have htarget : coordinate ∈ (chartAt SurfacePoint center).target := by
    rwa [surfaceChart_target_eq center] at hcoordinate
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_id]
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [surface.surfaceLaplacian_eq_trace_hessian data function _]
  have htrace := MetricContraction.trace_eq_inverse_gram (surfaceCoordinateBasis center htarget)
    (surface.surfaceHessian data function ((chartAt SurfacePoint center).symm coordinate))
  rw [surface.surfaceChartMetric_gram data center htarget] at htrace
  rw [htrace]
  change (∑ first, ∑ second, (surface.surfaceChartMetric data center coordinate)⁻¹ first second *
    surface.surfaceHessian data function ((chartAt SurfacePoint center).symm coordinate)
      (surfaceCoordinateBasis center htarget first) (surfaceCoordinateBasis center htarget second)) = _
  simp only [← surfaceCoordinateVector_eq_basis center htarget]
  unfold SurfaceCalculus.coordinateLaplacian
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rw [surface.surfaceHessian_eq_coordinates data center function hfunction first second htarget]

theorem surfaceGradient_pairing_eq_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (first second : S → ℝ)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target)
    (hfirst : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) first
      ((extChartAt (𝓡 2) center).symm coordinate))
    (hsecond : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) second
      ((extChartAt (𝓡 2) center).symm coordinate)) :
    surface.inducedMetric data ((extChartAt (𝓡 2) center).symm coordinate)
      (surface.surfaceGradient data first ((extChartAt (𝓡 2) center).symm coordinate))
      (surface.surfaceGradient data second ((extChartAt (𝓡 2) center).symm coordinate)) =
      ∑ i, ∑ j, (surface.surfaceChartMetric data center coordinate)⁻¹ i j *
        SurfaceCalculus.partialDerivative i (first ∘ (extChartAt (𝓡 2) center).symm) coordinate *
        SurfaceCalculus.partialDerivative j (second ∘ (extChartAt (𝓡 2) center).symm) coordinate := by
  have htarget : coordinate ∈ (chartAt SurfacePoint center).target := by
    rwa [surfaceChart_target_eq center] at hcoordinate
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_id] at hfirst hsecond ⊢
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hinner := MetricContraction.inner_eq_inverse_gram (surfaceCoordinateBasis center htarget)
    (surface.surfaceGradient data first ((chartAt SurfacePoint center).symm coordinate))
    (surface.surfaceGradient data second ((chartAt SurfacePoint center).symm coordinate))
  rw [surface.surfaceChartMetric_gram data center htarget] at hinner
  change surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
      (surface.surfaceGradient data first ((chartAt SurfacePoint center).symm coordinate))
      (surface.surfaceGradient data second ((chartAt SurfacePoint center).symm coordinate)) =
    ∑ i, ∑ j, (surface.surfaceChartMetric data center coordinate)⁻¹ i j *
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (surface.surfaceGradient data first ((chartAt SurfacePoint center).symm coordinate))
        (surfaceCoordinateBasis center htarget i) *
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (surface.surfaceGradient data second ((chartAt SurfacePoint center).symm coordinate))
        (surfaceCoordinateBasis center htarget j) at hinner
  simp only [← surfaceCoordinateVector_eq_basis center htarget,
    surface.surfaceGradient_pairing,
    surfaceCoordinateVector_derivative center _ htarget hfirst,
    surfaceCoordinateVector_derivative center _ htarget hsecond] at hinner
  simpa only [surface.surfaceGradient_pairing] using hinner

theorem surfaceChartMetric_density (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (coordinate : SurfacePoint) :
    Real.sqrt (surface.surfaceChartMetric data center coordinate).det =
      surface.chartAreaDensity data center coordinate := rfl

end

end JSPPenrose.EmbeddedSurface
