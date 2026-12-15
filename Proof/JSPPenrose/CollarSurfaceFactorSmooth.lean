module

public import JSPPenrose.CollarSurfaceProfile
public import JSPPenrose.CollarProfileExtension

/-!
The actual surface time primitive is smooth in the surface variable. This
uses a local profile extension and equality of integrals on a neighborhood,
so it requires no global Euclidean chart extension hypothesis.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology Interval

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem surfaceHorizontalCollarFactor_smooth
    (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (lapseCutoff coefficientCutoff : ℝ → ℝ)
    (hlapseCutoff : ContDiff ℝ ∞ lapseCutoff)
    (hcoefficientCutoff : ContDiff ℝ ∞ coefficientCutoff) (scale time : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (surfaceHorizontalCollarFactor first second initial terminal
        lapseCutoff coefficientCutoff scale time) := by
  intro point
  let chart := extChartAt (𝓡 2) point
  let curve : ℝ → ℝ × ℝ := fun parameter => (lapseCutoff parameter, coefficientCutoff parameter)
  let profile : (ℝ × ℝ) → SurfacePoint → ℝ := fun parameter coordinate =>
    surfaceCollarProfile first second initial terminal parameter (chart.symm coordinate)
  have hcurve : ContDiff ℝ ∞ curve := hlapseCutoff.prodMk hcoefficientCutoff
  have hparameters : IsCompact (curve '' uIcc (0 : ℝ) time) :=
    isCompact_uIcc.image hcurve.continuous
  have hbase : chart point ∈ chart.target := mem_extChartAt_target point
  have hsubset : (curve '' uIcc (0 : ℝ) time) ×ˢ {chart point} ⊆
      (univ : Set (ℝ × ℝ)) ×ˢ chart.target := by
    intro pair hpair
    refine ⟨mem_univ _, ?_⟩
    have hsame : pair.2 = chart point := mem_singleton_iff.mp hpair.2
    simpa only [hsame] using hbase
  have hprofile (pair : (ℝ × ℝ) × SurfacePoint)
      (hpair : pair ∈ (univ : Set (ℝ × ℝ)) ×ˢ chart.target) :
      ContDiffAt ℝ ∞ (Function.uncurry profile) pair :=
    surfaceCollarProfile_chart_smooth first second initial terminal hfirst hsecond hinitial
      hfirstPositive hsecondPositive point pair.1 pair.2 hpair.2
  obtain ⟨extension, neighborhood, hextension, hopen, hcontains, _hinside, hequal⟩ :=
    CollarConstraint.exists_profile_extension_near_compact profile hparameters isCompact_singleton
      (isOpen_univ.prod (isOpen_extChartAt_target point)) hsubset hprofile
  obtain ⟨parameterOpen, spatialOpen, _hparameterOpen, hspatialOpen,
      hparameterContains, hspatialContains, htube⟩ :=
    generalized_tube_lemma hparameters (show IsCompact ({chart point} : Set SurfacePoint) from
      isCompact_singleton) hopen hcontains
  have hextendedIntegrand : ContDiff ℝ ∞ (fun pair : ℝ × SurfacePoint =>
      extension (curve pair.1) pair.2) :=
    hextension.comp ((hcurve.comp contDiff_fst).prodMk contDiff_snd)
  have hextendedFactor : ContDiff ℝ ∞ (fun coordinate : SurfacePoint =>
      CollarConstraint.scaledTimePrimitive extension curve scale time coordinate) := by
    have hprimitive : ContDiff ℝ ∞ (fun coordinate : SurfacePoint =>
        CollarConstraint.timePrimitive (fun parameter => extension (curve parameter)) time coordinate) := by
      simpa only [Function.comp_def, Prod.fst, Prod.snd] using
        (CollarConstraint.timePrimitive_smooth
          (fun parameter => extension (curve parameter)) hextendedIntegrand).comp
            (contDiff_prodMk_right time)
    exact hprimitive.const_smul (-scale)
  have hnear : surfaceHorizontalCollarFactor first second initial terminal
      lapseCutoff coefficientCutoff scale time =ᶠ[𝓝 point]
        (fun other => CollarConstraint.scaledTimePrimitive extension curve scale time (chart other)) := by
    have hchart : ContinuousAt chart point := continuousAt_extChartAt point
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) point,
      hchart.preimage_mem_nhds (hspatialOpen.mem_nhds
        (hspatialContains (mem_singleton (chart point))))] with other hsource hspatial
    change (-scale) * (∫ parameter in (0 : ℝ)..time,
      surfaceCollarProfile first second initial terminal (curve parameter) other) =
      (-scale) * (∫ parameter in (0 : ℝ)..time, extension (curve parameter) (chart other))
    apply congrArg (fun value : ℝ => (-scale) * value)
    apply intervalIntegral.integral_congr
    intro parameter hparameter
    have hparameterAt : curve parameter ∈ parameterOpen :=
      hparameterContains (mem_image_of_mem curve hparameter)
    have hspatialAt : chart other ∈ spatialOpen := hspatial
    have h := hequal (show (curve parameter, chart other) ∈ neighborhood from
      htube ⟨hparameterAt, hspatialAt⟩)
    change extension (curve parameter) (chart other) =
      surfaceCollarProfile first second initial terminal (curve parameter) (chart.symm (chart other)) at h
    rw [chart.left_inv hsource] at h
    exact h.symm
  have hsmooth : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => CollarConstraint.scaledTimePrimitive extension curve scale time (chart other)) point :=
    hextendedFactor.comp_contMDiffAt (contMDiffAt_extChartAt (I := 𝓡 2) (x := point))
  exact hsmooth.congr_of_eventuallyEq hnear

end

end JSPPenrose.EmbeddedSurface
