module

public import JSPPenrose.ChartBoundedLoadRegularity
public import JSPPenrose.IntrinsicProfileTestFlux
public import JSPPenrose.IntrinsicLocalSourceTest
public import JSPPenrose.IntrinsicH1LocalCoordinates
public import JSPPenrose.CoordinateRepresentativeNeighborhood
public import JSPPenrose.InteriorMetricWeakModel
public import JSPPenrose.ContinuousRepresentativeGluing

/-! Transfer bounded-load regularity through the intrinsic weak equation
and identify the regular representative with the same Sobolev class. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding NonlinearEvans CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_local_C1_of_viscous_profile_load
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hc : IsCompact (closure domain)) (center : M) (hcenter : center ∈ domain)
    (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (scale viscosity : ℝ) (hscale : 0 < scale) (hvisc : 0 < viscosity)
    (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z)
    (u : IntrinsicH1 data domain hc) (f : Lp ℝ 2 data.volume)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ᵐ p ∂data.volume, |f p| ≤ B)
    (weak : ∀ v : IntrinsicH1 data domain hc,
      profileFluxFunctional data hc scale hscale Z hZ.continuous u v +
        viscosity * dirichletForm data hc u v = inner ℝ f (valueMap data hc v)) :
    ∃ U : Set M, IsOpen U ∧ center ∈ U ∧ U ⊆ domain ∧
      ∃ F : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F U ∧
        F =ᵐ[data.volume.restrict U] valueMap data hc u := by
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  have hcenterChart : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hchart : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun p hp => interiorEuclideanChart_source_subset_interior center hp
  obtain ⟨outer, houter, outerTarget, inverse, hinv, hsame, weight, hweight,
      hdom, outerGraph, houterGraph, _, houterValue, _, _⟩ :=
    exists_interior_local_coordinate_map data hc center hinterior
  have hnear : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    chart.chart.tendsto_symm hcenterChart (hopen.mem_nhds hcenter)
  obtain ⟨r, hr, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houter) hnear)
  let region := ball base r
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hsub : region ⊆ ball base outer := fun p hp => (hclosed (ball_subset_closedBall hp)).1
  have htarget : closedBall base r ⊆ chart.chart.target :=
    fun p hp => outerTarget (ball_subset_closedBall (hclosed hp).1)
  have hinside : chart.chart.symm '' region ⊆ domain := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hclosed (ball_subset_closedBall hp)).2
  let graph := (localGraphRestriction isOpen_ball.measurableSet region).comp outerGraph
  have hgraph (v) : graph v ∈ W12 region :=
    localGraphRestriction_mem_W12 isOpen_ball.measurableSet hregion hsub _ (houterGraph v)
  have hvalue (v) : (graph v 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (valueMap data hc v : M → ℝ) ∘ chart.chart.symm :=
    (localGraphRestriction_ae isOpen_ball.measurableSet hregion hsub (outerGraph v) 0).trans
      (ae_restrict_of_ae_restrict_of_subset hsub (houterValue v))
  have hsame' : EqOn inverse chart.chart.symm region := fun p hp => hsame p (hsub hp)
  have hdom' : Measure.map inverse (volume.restrict region) ≤ weight • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsub) hinv).trans hdom
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
    ⟨hinv.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdom'⟩
  let dens := chart.volumeDensity data
  have hdens : ContDiffOn ℝ 1 dens (closedBall base r) := fun p hp =>
    ((chart.volumeDensity_contDiffAt data (htarget hp)).of_le (by simp)).contDiffWithinAt
  obtain ⟨d, hd⟩ := (isCompact_closedBall base r).exists_bound_of_continuousOn hdens.continuousOn
  let bound := max d 0 * B
  have hbound : 0 ≤ bound := mul_nonneg (le_max_right _ _) hB
  let rhs := fun x => dens x * f (inverse x)
  have hmeas : AEStronglyMeasurable rhs (volume.restrict region) :=
    ((hdens.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable hregion).mul
      (((Lp.stronglyMeasurable f).measurable.comp hinv).aestronglyMeasurable)
  have hsize : ∀ᵐ x ∂volume.restrict region, ‖rhs x‖ ≤ bound := by
    filter_upwards [hquasi.ae hf, ae_restrict_mem hregion] with x hx hin
    change ‖dens x * f (inverse x)‖ ≤ bound
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hd x (ball_subset_closedBall hin)).trans (le_max_left _ _)) hx
      (abs_nonneg _) (le_max_right _ _)
  letI : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall base r).measure_lt_top⟩
  have hLp : MemLp rhs 2 (volume.restrict region) := MemLp.of_bound hmeas bound hsize
  let load := hLp.toLp rhs
  have hload : load =ᵐ[volume.restrict region] rhs := hLp.coeFn_toLp
  have hloadBound : ∀ᵐ x ∂volume.restrict region, |load x| ≤ bound := by
    filter_upwards [hload, hsize] with x he hx
    simpa only [he, Real.norm_eq_abs] using hx
  have hvec : coordinateGradientMap region (graph u) =ᵐ[volume.restrict region]
      vectorOfClasses (fun i => graph u i.succ) :=
    (coordinateGradientMap_ae _ _).trans (vectorOfClasses_ae _).symm
  have hZcoord : ContDiffOn ℝ 1 (Z ∘ chart.chart.symm) (closedBall base r) :=
    fun p hp => (chart.scalar_contDiffAt_of_contMDiffAt_one Z (htarget hp) (hZ _)).contDiffWithinAt
  obtain ⟨scalar, hs, hsValue, _, _⟩ := coordinate_profile_C1_of_bounded_load base r hr
    (chart.metricInCoordinates data) dens (Z ∘ chart.chart.symm)
    (fun p hp => chart.metricInCoordinates_contDiffAt data (htarget hp))
    (fun p hp => chart.metricInCoordinates_posDef data (htarget hp)) hdens
    (fun p hp => chart.volumeDensity_pos data (htarget hp)) hZcoord scale viscosity hscale hvisc
    (graph u) (hgraph u) load bound hbound hloadBound (by
      intro test ht
      have htestDomain := (image_mono ht.tsupport_subset).trans hinside
      let gen : EnergyGenerator data domain hc := chart.coordinateTestGenerator test ht.contDiff
        ht.hasCompactSupport (ht.tsupport_subset.trans (ball_subset_closedBall.trans htarget)) htestDomain
      have hflux := viscousProfileFlux_coordinateTest data hc chart hchart base r htarget
        inverse hinv hsame' weight hweight hdom' graph hgraph hvalue scale hscale Z hZ.continuous
        viscosity test ht.contDiff ht.hasCompactSupport ht.tsupport_subset htestDomain u
      have hsource := chart.source_inner_coordinateTest data hc hchart base r htarget f test
        ht.contDiff ht.hasCompactSupport ht.tsupport_subset htestDomain
      calc
        _ = _ := (integral_congr_ae (hvec.mono fun x hx => by rw [hx])).symm
        _ = _ := hflux.symm
        _ = _ := weak gen
        _ = _ := hsource
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hload, ae_restrict_mem hregion] with x he hx
          rw [he]
          change dens x * f (chart.chart.symm x) * test x = dens x * f (inverse x) * test x
          rw [hsame' hx])
  have hsmall : ball base (r/8) ⊆ region := ball_subset_ball (by linarith)
  obtain ⟨U,hU,hp,hsubU,hsU,_,heU⟩ := chart.exists_intrinsic_neighborhood_of_coordinate_representative
    data hchart isOpen_ball (fun p hp => hinside (mem_image_of_mem _ (hsmall hp)))
    hcenterChart (mem_ball_self (by linarith : 0 < r/8)) 1 (by norm_num)
    (valueMap data hc u) scalar hs (hsValue.trans (ae_restrict_of_ae_restrict_of_subset hsmall (hvalue u)))
  exact ⟨U, hU, hp, hsubU, scalar ∘ chart.chart, hsU, heU⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
