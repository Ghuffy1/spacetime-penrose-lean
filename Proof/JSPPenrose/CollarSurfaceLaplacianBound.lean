import JSPPenrose.CollarFiniteAtlas
import JSPPenrose.CollarSurfaceFactorSmooth
import JSPPenrose.CollarCoordinateLaplacianBound

/-!
The actual horizontal collar factor and its intrinsic surface Laplacian
have a uniform linear bound in the scale. Compact chart constants are
chosen before any admissible time cutoffs or scale parameter.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology BigOperators

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_uniform_surfaceCollarFactor_laplacian_bound [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ lapseCutoff coefficientCutoff : ℝ → ℝ,
      ContDiff ℝ ∞ lapseCutoff → ContDiff ℝ ∞ coefficientCutoff →
      (∀ time ∈ Icc (0 : ℝ) 1, lapseCutoff time ∈ Icc (0 : ℝ) 1) →
      (∀ time ∈ Icc (0 : ℝ) 1, coefficientCutoff time ∈ Icc (0 : ℝ) 1) →
      ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
        |surfaceHorizontalCollarFactor first second initial terminal
          lapseCutoff coefficientCutoff scale time point| ≤ scale * constant ∧
        |surface.surfaceLaplacian data (surfaceHorizontalCollarFactor first second initial terminal
          lapseCutoff coefficientCutoff scale time) point| ≤ scale * constant := by
  classical
  obtain ⟨centers, radius, horizontal, hhorizontal, hradius, hcover, hbounds⟩ :=
    exists_finite_uniform_horizontal_collar_bounds first second initial terminal
      hfirst hsecond hinitial hfirstPositive hsecondPositive
  have hmetricBounds (center : S) : ∃ bound : ℝ, 0 < bound ∧
      ∀ function : SurfacePoint → ℝ,
      ∀ coordinate ∈ closedBall ((extChartAt (𝓡 2) center) center) (radius center),
        ContDiffAt ℝ 2 function coordinate → ∀ size : ℝ, 0 ≤ size →
          ‖fderiv ℝ function coordinate‖ ≤ size →
          ‖fderiv ℝ (fderiv ℝ function) coordinate‖ ≤ size →
          |SurfaceCalculus.coordinateLaplacian (surface.surfaceChartMetric data center)
            function coordinate| ≤ bound * size := by
    have hchartTarget (coordinate : SurfacePoint)
        (hcoordinate : coordinate ∈ closedBall ((extChartAt (𝓡 2) center) center) (radius center)) :
        coordinate ∈ (chartAt SurfacePoint center).target := by
      have h := (hradius center).2 hcoordinate
      rwa [surfaceChart_target_eq center] at h
    apply SurfaceCalculus.exists_compact_coordinateLaplacian_bound _ (isCompact_closedBall _ _)
    · intro coordinate hcoordinate
      exact surface.surfaceChartMetric_contDiffAt data center (hchartTarget coordinate hcoordinate)
    · intro coordinate hcoordinate
      exact (surface.surfaceChartMetric_posDef data center (hchartTarget coordinate hcoordinate)).det_pos.ne'
  choose metricBound hmetricPositive hmetricBound using hmetricBounds
  let constant := horizontal * (1 + ∑ center ∈ centers, metricBound center)
  have hmetricSum : 0 ≤ ∑ center ∈ centers, metricBound center :=
    Finset.sum_nonneg (fun center _ => (hmetricPositive center).le)
  have hconstant : 0 < constant := by
    dsimp only [constant]
    exact mul_pos hhorizontal (by linarith only [hmetricSum])
  have hhorizontalConstant : horizontal ≤ constant := by
    dsimp only [constant]
    nlinarith only [hmetricSum, hhorizontal]
  have hmetricConstant (center : S) (hcenter : center ∈ centers) :
      metricBound center * horizontal ≤ constant := by
    have hsingle := Finset.single_le_sum (fun other _ => (hmetricPositive other).le) hcenter
    dsimp only [constant]
    nlinarith only [hsingle, hhorizontal]
  refine ⟨constant, hconstant, ?_⟩
  intro lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff hlapseRange hcoefficientRange
    scale hscale time htime point
  obtain ⟨center, hcenter, hsource, hcoordinateBall⟩ := hcover point
  have hcoordinate := ball_subset_closedBall hcoordinateBall
  have htarget := (hradius center).2 hcoordinate
  have hinverse : (extChartAt (𝓡 2) center).symm ((extChartAt (𝓡 2) center) point) = point :=
    (extChartAt (𝓡 2) center).left_inv hsource
  let factor := surfaceHorizontalCollarFactor first second initial terminal
    lapseCutoff coefficientCutoff scale time
  have hfactorSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ factor :=
    surfaceHorizontalCollarFactor_smooth first second initial terminal
      hfirst hsecond hinitial hfirstPositive hsecondPositive
      lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff scale time
  have hcoordinateSmooth : ContDiffAt ℝ 2
      (factor ∘ (extChartAt (𝓡 2) center).symm) ((extChartAt (𝓡 2) center) point) := by
    have hinverseSmooth := (contMDiffOn_extChartAt_symm (I:=𝓡 2) (n:=∞) center).contMDiffAt
      ((isOpen_extChartAt_target center).mem_nhds htarget)
    exact ((hfactorSmooth.contMDiffAt.comp _ hinverseSmooth).contDiffAt).of_le (by simp)
  have h := hbounds lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff
    hlapseRange hcoefficientRange scale hscale time htime center hcenter
    ((extChartAt (𝓡 2) center) point) hcoordinate
  have hlaplacian := hmetricBound center (factor ∘ (extChartAt (𝓡 2) center).symm)
    ((extChartAt (𝓡 2) center) point) hcoordinate hcoordinateSmooth (scale * horizontal)
    (mul_nonneg hscale hhorizontal.le) h.2.1 h.2.2
  have hlaplacianIdentity := surface.surfaceLaplacian_eq_coordinates data center factor hfactorSmooth htarget
  rw [hinverse] at h hlaplacianIdentity
  refine ⟨?_, ?_⟩
  · exact (show |factor point| ≤ scale * horizontal by simpa only [Real.norm_eq_abs] using h.1).trans
      (mul_le_mul_of_nonneg_left hhorizontalConstant hscale)
  · rw [← hlaplacianIdentity] at hlaplacian
    exact hlaplacian.trans (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hmetricConstant center hcenter) hscale)

end

end JSPPenrose.EmbeddedSurface
