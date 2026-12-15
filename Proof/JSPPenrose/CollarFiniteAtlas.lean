module

public import JSPPenrose.CollarSurfaceProfile

/-!
A compact surface has one finite collection of compact coordinate regions
and one common horizontal C2 bound for every admissible pair of collar time
cutoffs. The bound is chosen before the time cutoffs and their scales.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology BigOperators

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_compact_surface_chart_radius (center : S) :
    ∃ radius : ℝ, 0 < radius ∧
      closedBall ((extChartAt (𝓡 2) center) center) radius ⊆
        (extChartAt (𝓡 2) center).target :=
  Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target center).mem_nhds (mem_extChartAt_target center))

theorem exists_finite_uniform_horizontal_collar_bounds [CompactSpace S]
    (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ (centers : Finset S) (radius : S → ℝ) (constant : ℝ),
      0 < constant ∧
      (∀ center, 0 < radius center ∧
        closedBall ((extChartAt (𝓡 2) center) center) (radius center) ⊆
          (extChartAt (𝓡 2) center).target) ∧
      (∀ point, ∃ center ∈ centers, point ∈ (extChartAt (𝓡 2) center).source ∧
        (extChartAt (𝓡 2) center) point ∈
          ball ((extChartAt (𝓡 2) center) center) (radius center)) ∧
      ∀ lapseCutoff coefficientCutoff : ℝ → ℝ,
        ContDiff ℝ ∞ lapseCutoff → ContDiff ℝ ∞ coefficientCutoff →
        (∀ time ∈ Icc (0 : ℝ) 1, lapseCutoff time ∈ Icc (0 : ℝ) 1) →
        (∀ time ∈ Icc (0 : ℝ) 1, coefficientCutoff time ∈ Icc (0 : ℝ) 1) →
        ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ center ∈ centers,
          ∀ coordinate ∈ closedBall ((extChartAt (𝓡 2) center) center) (radius center),
            ‖surfaceHorizontalCollarFactor first second initial terminal
              lapseCutoff coefficientCutoff scale time ((extChartAt (𝓡 2) center).symm coordinate)‖ ≤
                scale * constant ∧
            ‖fderiv ℝ (surfaceHorizontalCollarFactor first second initial terminal
              lapseCutoff coefficientCutoff scale time ∘ (extChartAt (𝓡 2) center).symm) coordinate‖ ≤
                scale * constant ∧
            ‖fderiv ℝ (fderiv ℝ (surfaceHorizontalCollarFactor first second initial terminal
              lapseCutoff coefficientCutoff scale time ∘ (extChartAt (𝓡 2) center).symm)) coordinate‖ ≤
                scale * constant := by
  classical
  choose radius hradius htarget using (fun center : S => exists_compact_surface_chart_radius center)
  let neighborhood (center : S) : Set S := (extChartAt (𝓡 2) center).source ∩
    (extChartAt (𝓡 2) center) ⁻¹' ball ((extChartAt (𝓡 2) center) center) (radius center)
  have hopen (center : S) : IsOpen (neighborhood center) :=
    (continuousOn_extChartAt center).isOpen_inter_preimage
      (isOpen_extChartAt_source center) isOpen_ball
  have hcover : (univ : Set S) ⊆ ⋃ center : S, neighborhood center := by
    intro point _
    exact mem_iUnion.mpr ⟨point, mem_extChartAt_source point, mem_ball_self (hradius point)⟩
  obtain ⟨centers, hcenters⟩ := isCompact_univ.elim_finite_subcover neighborhood hopen hcover
  have hlocal (center : S) := exists_surface_chart_horizontal_C2_bound first second initial terminal
    hfirst hsecond hinitial hfirstPositive hsecondPositive center
    (isCompact_closedBall _ (radius center)) (htarget center)
  choose bound hboundPositive hbound using hlocal
  let constant := 1 + ∑ center ∈ centers, bound center
  have hsumNonnegative : 0 ≤ ∑ center ∈ centers, bound center :=
    Finset.sum_nonneg (fun center _ => (hboundPositive center).le)
  have hconstant : 0 < constant := by
    dsimp only [constant]
    linarith only [hsumNonnegative]
  have hboundConstant (center : S) (hcenter : center ∈ centers) : bound center ≤ constant := by
    have hsingle := Finset.single_le_sum (fun other _ => (hboundPositive other).le) hcenter
    dsimp only [constant]
    linarith only [hsingle]
  refine ⟨centers, radius, constant, hconstant, fun center => ⟨hradius center, htarget center⟩, ?_, ?_⟩
  · intro point
    obtain ⟨center, hcenter, hpoint⟩ := mem_iUnion₂.mp (hcenters (mem_univ point))
    exact ⟨center, hcenter, hpoint.1, hpoint.2⟩
  · intro lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff hlapseRange hcoefficientRange
      scale hscale time htime center hcenter coordinate hcoordinate
    have h := hbound center lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff
      hlapseRange hcoefficientRange scale hscale time htime coordinate hcoordinate
    have hscaled := mul_le_mul_of_nonneg_left (hboundConstant center hcenter) hscale
    exact ⟨h.1.trans hscaled, h.2.1.trans hscaled, h.2.2.trans hscaled⟩

theorem exists_finite_small_horizontal_collar [CompactSpace S]
    (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (error : ℝ) (herror : 0 < error) :
    ∃ (centers : Finset S) (radius : S → ℝ) (threshold : ℝ),
      0 < threshold ∧
      (∀ center, 0 < radius center ∧
        closedBall ((extChartAt (𝓡 2) center) center) (radius center) ⊆
          (extChartAt (𝓡 2) center).target) ∧
      (∀ point, ∃ center ∈ centers, point ∈ (extChartAt (𝓡 2) center).source ∧
        (extChartAt (𝓡 2) center) point ∈
          ball ((extChartAt (𝓡 2) center) center) (radius center)) ∧
      ∀ lapseCutoff coefficientCutoff : ℝ → ℝ,
        ContDiff ℝ ∞ lapseCutoff → ContDiff ℝ ∞ coefficientCutoff →
        (∀ time ∈ Icc (0 : ℝ) 1, lapseCutoff time ∈ Icc (0 : ℝ) 1) →
        (∀ time ∈ Icc (0 : ℝ) 1, coefficientCutoff time ∈ Icc (0 : ℝ) 1) →
        ∀ scale : ℝ, 0 ≤ scale → scale < threshold → ∀ time ∈ Icc (0 : ℝ) 1,
          ∀ center ∈ centers,
          ∀ coordinate ∈ closedBall ((extChartAt (𝓡 2) center) center) (radius center),
            ‖surfaceHorizontalCollarFactor first second initial terminal
              lapseCutoff coefficientCutoff scale time ((extChartAt (𝓡 2) center).symm coordinate)‖ < error ∧
            ‖fderiv ℝ (surfaceHorizontalCollarFactor first second initial terminal
              lapseCutoff coefficientCutoff scale time ∘ (extChartAt (𝓡 2) center).symm) coordinate‖ < error ∧
            ‖fderiv ℝ (fderiv ℝ (surfaceHorizontalCollarFactor first second initial terminal
              lapseCutoff coefficientCutoff scale time ∘ (extChartAt (𝓡 2) center).symm)) coordinate‖ < error := by
  obtain ⟨centers, radius, constant, hconstant, hradius, hcover, hbound⟩ :=
    exists_finite_uniform_horizontal_collar_bounds first second initial terminal
      hfirst hsecond hinitial hfirstPositive hsecondPositive
  refine ⟨centers, radius, error / constant, div_pos herror hconstant, hradius, hcover, ?_⟩
  intro lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff hlapseRange hcoefficientRange
    scale hscale hscaleSmall time htime center hcenter coordinate hcoordinate
  have hproduct : scale * constant < error := (lt_div_iff₀ hconstant).mp hscaleSmall
  have h := hbound lapseCutoff coefficientCutoff hlapseCutoff hcoefficientCutoff
    hlapseRange hcoefficientRange scale hscale time htime center hcenter coordinate hcoordinate
  exact ⟨h.1.trans_lt hproduct, h.2.1.trans_lt hproduct, h.2.2.trans_lt hproduct⟩

end

end JSPPenrose.EmbeddedSurface
