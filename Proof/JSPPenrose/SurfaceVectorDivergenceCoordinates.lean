module

public import JSPPenrose.SurfaceLaplacianCoordinates
public import JSPPenrose.SurfaceCovectorDivergence

/-!
A smooth intrinsic vector field determines its metric-dual coordinate
covector. Its actual Levi-Civita divergence equals the raised covector
divergence in these coordinates.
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

def surfaceVectorCovector (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (field : SurfaceVectorField S) :
    SurfacePoint → SurfaceCalculus.CartesianSurfacePoint :=
  fun coordinate index => surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
    (field ((chartAt SurfacePoint center).symm coordinate))
    (surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate))

theorem surfaceVectorCovector_contDiffAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    ContDiffAt ℝ ∞ (surface.surfaceVectorCovector data center field) coordinate := by
  apply contDiffAt_pi.mpr
  intro index
  have hinverse := (contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
    ((chartAt SurfacePoint center).open_target.mem_nhds hcoordinate)
  have hpairing := surface.contMDiffAt_inducedMetric_apply data
    (hfield.contMDiffAt (x := (chartAt SurfacePoint center).symm coordinate))
    (surfaceCoordinateVector_smoothAt center index ((chartAt SurfacePoint center).map_target hcoordinate))
  exact (hpairing.comp coordinate hinverse).contDiffAt

theorem surfaceConnection_covector_pairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (first second : Fin 2) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
      (surface.surfaceConnection data field ((chartAt SurfacePoint center).symm coordinate)
        (surfaceCoordinateVector center first ((chartAt SurfacePoint center).symm coordinate)))
      (surfaceCoordinateVector center second ((chartAt SurfacePoint center).symm coordinate)) =
    SurfaceCalculus.partialDerivative first
      (fun other => surface.surfaceVectorCovector data center field other second) coordinate -
      ∑ upper, SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
        coordinate upper first second * surface.surfaceVectorCovector data center field coordinate upper := by
  let point := (chartAt SurfacePoint center).symm coordinate
  have hpoint := (chartAt SurfacePoint center).map_target hcoordinate
  have hvector := (surfaceCoordinateVector_smoothAt center second hpoint).mdifferentiableAt (by simp)
  have hcompatibility := surface.surfaceConnection_metricDerivative data
    (surfaceCoordinateVector center first point) (hfield.mdifferentiableAt (by simp)) hvector
  have hscalar := surface.contMDiffAt_inducedMetric_apply data
    (hfield.contMDiffAt (x := point)) (surfaceCoordinateVector_smoothAt center second hpoint)
  have hcoordinateDerivative := surfaceCoordinateVector_derivative_of_eq center first hcoordinate
    (hscalar.mdifferentiableAt (by simp))
    (coordinateFunction := fun other => surface.surfaceVectorCovector data center field other second)
    (fun _ _ => rfl)
  rw [hcoordinateDerivative,
    surface.surfaceConnection_coordinate_formula data center first second hcoordinate] at hcompatibility
  have hconnectionTerm :
      surface.inducedMetric data point (field point)
        (∑ upper, SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
          coordinate upper first second • surfaceCoordinateVector center upper point) =
      ∑ upper, SurfaceCalculus.coordinateChristoffel (surface.surfaceChartMetric data center)
        coordinate upper first second * surface.surfaceVectorCovector data center field coordinate upper := by
    simp only [map_sum, map_smul, smul_eq_mul, surfaceVectorCovector, point]
  rw [hconnectionTerm] at hcompatibility
  linarith

theorem surfaceDivergence_eq_covectorDivergence (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    surface.surfaceDivergence data field ((chartAt SurfacePoint center).symm coordinate) =
      SurfaceCalculus.covectorDivergence (surface.surfaceChartMetric data center)
        (surface.surfaceVectorCovector data center field) coordinate := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [surfaceDivergence, MetricContraction.linearMap_trace_eq_inverse_gram
    (surfaceCoordinateBasis center hcoordinate), surface.surfaceChartMetric_gram data center hcoordinate]
  change (∑ first, ∑ second, (surface.surfaceChartMetric data center coordinate)⁻¹ first second *
    surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
      (surface.surfaceConnection data field ((chartAt SurfacePoint center).symm coordinate)
        (surfaceCoordinateBasis center hcoordinate first))
      (surfaceCoordinateBasis center hcoordinate second)) = _
  simp only [← surfaceCoordinateVector_eq_basis center hcoordinate]
  unfold SurfaceCalculus.covectorDivergence
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rw [surface.surfaceConnection_covector_pairing data center field hfield first second hcoordinate]

theorem surfaceVectorCovector_pairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (function : S → ℝ) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function
      ((chartAt SurfacePoint center).symm coordinate)) :
    mvfderiv (I := 𝓡 2) function ((chartAt SurfacePoint center).symm coordinate)
        (field ((chartAt SurfacePoint center).symm coordinate)) =
      ∑ first, ∑ second, (surface.surfaceChartMetric data center coordinate)⁻¹ first second *
        SurfaceCalculus.partialDerivative first (function ∘ (chartAt SurfacePoint center).symm) coordinate *
          surface.surfaceVectorCovector data center field coordinate second := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [← surface.surfaceGradient_pairing data function]
  have hinner := MetricContraction.inner_eq_inverse_gram (surfaceCoordinateBasis center hcoordinate)
    (surface.surfaceGradient data function ((chartAt SurfacePoint center).symm coordinate))
    (field ((chartAt SurfacePoint center).symm coordinate))
  rw [surface.surfaceChartMetric_gram data center hcoordinate] at hinner
  change surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
      (surface.surfaceGradient data function ((chartAt SurfacePoint center).symm coordinate))
      (field ((chartAt SurfacePoint center).symm coordinate)) =
    ∑ first, ∑ second, (surface.surfaceChartMetric data center coordinate)⁻¹ first second *
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (surface.surfaceGradient data function ((chartAt SurfacePoint center).symm coordinate))
        (surfaceCoordinateBasis center hcoordinate first) *
      surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
        (field ((chartAt SurfacePoint center).symm coordinate))
        (surfaceCoordinateBasis center hcoordinate second) at hinner
  simpa only [← surfaceCoordinateVector_eq_basis center hcoordinate,
    surface.surfaceGradient_pairing, surfaceCoordinateVector_derivative center _ hcoordinate hfunction,
    surfaceVectorCovector] using hinner

theorem divergence_surfaceVectorFlux (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target) :
    SurfaceCalculus.divergence (SurfaceCalculus.covectorFlux
      (surface.surfaceChartMetric data center) (surface.surfaceVectorCovector data center field)) coordinate =
      surface.chartAreaDensity data center coordinate *
        surface.surfaceDivergence data field ((extChartAt (𝓡 2) center).symm coordinate) := by
  have htarget : coordinate ∈ (chartAt SurfacePoint center).target := by
    rwa [surfaceChart_target_eq center] at hcoordinate
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  rw [SurfaceCalculus.divergence_covectorFlux
    (surface.surfaceChartMetric_contDiffAt data center htarget)
    ((surface.surfaceVectorCovector_contDiffAt data center field hfield htarget).of_le (by simp))
    (surface.surfaceChartMetric_posDef data center htarget).det_pos
    (surface.surfaceChartMetric_symmetric data center),
    surface.surfaceChartMetric_density data center,
    ← surface.surfaceDivergence_eq_covectorDivergence data center field hfield htarget]

end

end JSPPenrose.EmbeddedSurface
