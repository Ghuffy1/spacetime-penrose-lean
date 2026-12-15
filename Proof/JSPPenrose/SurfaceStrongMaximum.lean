import JSPPenrose.SurfaceClassicalDriftCoordinates
import JSPPenrose.SurfaceDriftForm
import Mathlib.Topology.Connected.Clopen

/-!
The strong minimum principle for the actual induced surface Laplacian.
A sufficiently large constant shift gives the nonnegative zeroth coefficient
needed for strict positivity of nonzero classical nonnegative supersolutions.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem eventually_zero_of_nonnegative_surface_supersolution (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (zeroth : S → ℝ) (hzeroth : Continuous zeroth) (hzerothNonnegative : ∀ point, 0 ≤ zeroth point)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (hsupersolution : ∀ point, 0 ≤ -surface.surfaceLaplacian data function point +
      2 * mvfderiv (I := 𝓡 2) function point (field point) + zeroth point * function point)
    (point : S) (hzero : function point = 0) :
    ∀ᶠ other in 𝓝 point, function other = 0 := by
  let chart := chartAt SurfacePoint point
  let coordinate := chart point
  let metric := surface.surfaceChartMetric data point
  let coordinateFunction := function ∘ chart.symm
  let coordinateDrift : SurfacePoint → SurfacePoint :=
    fun other => (2 : ℝ) • surface.surfaceDriftInCoordinates data point field other
  let coordinateZeroth := zeroth ∘ chart.symm
  have hsource : point ∈ chart.source := mem_chart_source SurfacePoint point
  have htarget : coordinate ∈ chart.target := chart.map_source hsource
  obtain ⟨radius, hradius, hball⟩ := Metric.isOpen_iff.mp chart.open_target coordinate htarget
  have hhalf : 0 < radius / 2 := by positivity
  have hclosed : closedBall coordinate (radius / 2) ⊆ chart.target :=
    (closedBall_subset_ball (by linarith : radius / 2 < radius)).trans hball
  have hopen : ball coordinate (radius / 2) ⊆ chart.target := ball_subset_closedBall.trans hclosed
  have hcoordinateFunction {other : SurfacePoint} (hother : other ∈ chart.target) :
      ContDiffAt ℝ ∞ coordinateFunction other := by
    have hinverse := (contMDiffOn_chart_symm (I := 𝓡 2) (x := point) (n := ∞)).contMDiffAt
      (chart.open_target.mem_nhds hother)
    exact (hfunction.contMDiffAt.comp other hinverse).contDiffAt
  have hcoordinateDrift : ContinuousOn coordinateDrift (closedBall coordinate (radius / 2)) := by
    intro other hother
    exact ((contDiffAt_const (c:=(2:ℝ)) (𝕜:=ℝ) (n:=∞) (x:=other)).smul
      (surface.surfaceDriftInCoordinates_contDiffAt data point field hfield
        (hclosed hother))).continuousAt.continuousWithinAt
  have hcoordinateZeroth : ContinuousOn coordinateZeroth (closedBall coordinate (radius / 2)) :=
    (hzeroth.comp_continuousOn chart.continuousOn_symm).mono hclosed
  obtain ⟨ellipticity, hellipticity, traceBound, driftBound, zerothBound,
      helliptic, htrace, hdrift, hcoefficient⟩ :=
    SurfaceCalculus.exists_classical_bounds_on_compact metric (closedBall coordinate (radius / 2))
      (isCompact_closedBall _ _) ⟨coordinate, mem_closedBall_self hhalf.le⟩
      (fun other hother => surface.surfaceChartMetric_contDiffAt data point (hclosed hother))
      (fun other hother => surface.surfaceChartMetric_posDef data point (hclosed hother))
      coordinateDrift coordinateZeroth hcoordinateDrift hcoordinateZeroth
  let operatorDrift : SurfacePoint → SurfacePoint :=
    fun other => SurfaceCalculus.coordinateLaplacianDrift metric other + coordinateDrift other
  have hsupersolutionCoordinate : ∀ other ∈ ball coordinate (radius / 2),
      0 ≤ Elliptic.nondivOperator (SurfaceCalculus.coordinatePrincipal metric)
        operatorDrift coordinateZeroth coordinateFunction other := by
    intro other hother
    change 0 ≤ Elliptic.nondivOperator
      (SurfaceCalculus.coordinatePrincipal (surface.surfaceChartMetric data point))
      (fun candidate => SurfaceCalculus.coordinateLaplacianDrift
        (surface.surfaceChartMetric data point) candidate +
        (2 : ℝ) • surface.surfaceDriftInCoordinates data point field candidate)
      (zeroth ∘ (chartAt SurfacePoint point).symm)
      (function ∘ (chartAt SurfacePoint point).symm) other
    rw [surface.surface_classical_operator_in_coordinates data point field zeroth function hfunction
      (hopen hother)]
    exact hsupersolution (chart.symm other)
  have hnegative : ContDiffOn ℝ 2 (fun other => -coordinateFunction other)
      (ball coordinate (radius / 2)) := by
    intro other hother
    exact ((hcoordinateFunction (hopen hother)).neg.of_le (by simp)).contDiffWithinAt
  have hzeroCoordinate : coordinateFunction coordinate = 0 := by
    change function (chart.symm (chart point)) = 0
    rw [chart.left_inv hsource, hzero]
  have hconstant := Elliptic.nondivOperator.strong_maximum_principle
    isOpen_ball (convex_ball coordinate (radius / 2)).isPreconnected
    (helliptic.mono ball_subset_closedBall)
    (fun other hother => htrace other (ball_subset_closedBall hother))
    (fun other hother => hdrift other (ball_subset_closedBall hother))
    (fun other _ => hzerothNonnegative (chart.symm other))
    (fun other hother => hcoefficient other (ball_subset_closedBall hother))
    hnegative (fun other hother => by
      rw [Elliptic.nondivOperator_neg _ _ _ ((hcoordinateFunction (hopen hother)).of_le (by simp))]
      exact neg_nonpos.mpr (hsupersolutionCoordinate other hother))
    (mem_ball_self hhalf)
    (fun other _ => by
      rw [hzeroCoordinate, neg_zero]
      exact neg_nonpos.mpr (hnonnegative (chart.symm other)))
    (fun other _ => by simp only [hzeroCoordinate, neg_zero, mul_zero, le_refl])
  have hcoordinateNeighborhood := (chart.continuousAt hsource).preimage_mem_nhds
    (ball_mem_nhds coordinate hhalf)
  filter_upwards [chart.open_source.mem_nhds hsource, hcoordinateNeighborhood]
    with other hother hotherCoordinate
  have hequal := hconstant (chart other) hotherCoordinate
  rw [hzeroCoordinate, neg_zero] at hequal
  have hvalue : coordinateFunction (chart other) = 0 := neg_eq_zero.mp hequal
  simpa only [coordinateFunction, Function.comp_apply, chart.left_inv hother] using hvalue

theorem eq_zero_of_nonnegative_surface_supersolution [PreconnectedSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (zeroth : S → ℝ) (hzeroth : Continuous zeroth) (hzerothNonnegative : ∀ point, 0 ≤ zeroth point)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (hsupersolution : ∀ point, 0 ≤ -surface.surfaceLaplacian data function point +
      2 * mvfderiv (I := 𝓡 2) function point (field point) + zeroth point * function point)
    (point : S) (hzero : function point = 0) : ∀ other, function other = 0 := by
  let zeros : Set S := {other | function other = 0}
  have hopen : IsOpen zeros := by
    apply isOpen_iff_mem_nhds.mpr
    intro other hother
    exact surface.eventually_zero_of_nonnegative_surface_supersolution data function hfunction
      field hfield zeroth hzeroth hzerothNonnegative hnonnegative hsupersolution other hother
  have hclosed : IsClosed zeros := isClosed_eq hfunction.continuous continuous_const
  have hall : zeros = univ := (show IsClopen zeros from ⟨hclosed, hopen⟩).eq_univ ⟨point, hzero⟩
  intro other
  have hother : other ∈ zeros := by rw [hall]; trivial
  exact hother

theorem positive_of_nonnegative_surface_supersolution [PreconnectedSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (zeroth : S → ℝ) (hzeroth : Continuous zeroth) (hzerothNonnegative : ∀ point, 0 ≤ zeroth point)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (hsupersolution : ∀ point, 0 ≤ -surface.surfaceLaplacian data function point +
      2 * mvfderiv (I := 𝓡 2) function point (field point) + zeroth point * function point)
    (hnonzero : ∃ point, function point ≠ 0) : ∀ point, 0 < function point := by
  intro point
  by_contra hpositive
  have hzero : function point = 0 := le_antisymm (not_lt.mp hpositive) (hnonnegative point)
  have hall := surface.eq_zero_of_nonnegative_surface_supersolution data function hfunction
    field hfield zeroth hzeroth hzerothNonnegative hnonnegative hsupersolution point hzero
  obtain ⟨other, hother⟩ := hnonzero
  exact hother (hall other)

variable [T2Space M] [T2Space S] [CompactSpace S]

omit [T2Space M] [T2Space S] in
theorem exists_shifted_surface_strong_maximum_threshold [PreconnectedSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ threshold : ℝ, ∀ shift ≥ threshold, ∀ function : S → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function →
      (∀ point, 0 ≤ function point) →
      (∀ point, 0 ≤ surface.surfaceDriftOperator data potential field function point +
        shift * function point) →
      (∃ point, function point ≠ 0) → ∀ point, 0 < function point := by
  let coefficient := SurfaceEnergy.driftZerothCoefficient surface data potential field
  have hcoefficient : Continuous coefficient :=
    SurfaceEnergy.driftZerothCoefficient_continuous surface data potential hpotential field hfield
  obtain ⟨lower, hlower⟩ := (isCompact_univ.image hcoefficient).bddBelow
  refine ⟨-lower, ?_⟩
  intro shift hshift function hfunction hnonnegative hsupersolution hnonzero
  have hzeroth : ∀ point, 0 ≤ coefficient point + shift := by
    intro point
    have hbound : lower ≤ coefficient point := hlower ⟨point, mem_univ point, rfl⟩
    linarith
  apply surface.positive_of_nonnegative_surface_supersolution data function hfunction field hfield
    (fun point => coefficient point + shift) (hcoefficient.add continuous_const) hzeroth
    hnonnegative ?_ hnonzero
  intro point
  have hpoint := hsupersolution point
  unfold surfaceDriftOperator at hpoint
  rw [surface.inducedMetric_symmetric data point, surface.surfaceGradient_pairing data function] at hpoint
  change 0 ≤ -surface.surfaceLaplacian data function point +
    2 * mvfderiv (I := 𝓡 2) function point (field point) +
    (potential point + surface.surfaceDivergence data field point -
      surface.inducedMetric data point (field point) (field point) + shift) * function point
  change 0 ≤ -surface.surfaceLaplacian data function point +
    2 * mvfderiv (I := 𝓡 2) function point (field point) +
    (potential point + surface.surfaceDivergence data field point -
      surface.inducedMetric data point (field point) (field point)) * function point +
      shift * function point at hpoint
  nlinarith only [hpoint]

end

end JSPPenrose.EmbeddedSurface
