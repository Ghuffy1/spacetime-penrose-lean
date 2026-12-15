module

public import JSPPenrose.LocalChartMeasureDomination
public import JSPPenrose.InteriorConnectivity
public import JSPPenrose.InteriorEllipticChart
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.LocallyConstant.Basic

/-!
Actual intrinsic volume is positive on every nonempty open set. This is
proved from interior density and the existing chart-volume comparison.
Local almost everywhere constants therefore agree on nonempty open
overlaps. On a second-countable connected open domain they glue to a
single almost everywhere constant without a continuous scalar premise.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal

namespace JSPPenrose

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance manifoldAEConstancyMeasurableSpace : MeasurableSpace M := borel M
local instance manifoldAEConstancyBorelSpace : BorelSpace M := ⟨rfl⟩

namespace SmoothInitialData

theorem volume_isOpenPosMeasure (data : SmoothInitialData M) :
    Measure.IsOpenPosMeasure data.volume := by
  constructor
  intro neighborhood hopen hnonempty
  obtain ⟨point, hpoint, hinterior⟩ :=
    manifoldInterior_dense.inter_open_nonempty neighborhood hopen hnonempty
  obtain ⟨comparison, _hcomparison, inverse, _hinverse, localRegion, hlocal,
    hlocalSource, hvolume⟩ := data.local_volume_comparison point
  let chart := interiorSmoothCoordinateChart point
  let patch := neighborhood ∩ interior localRegion ∩ chart.chart.source
  have hpatchOpen : IsOpen patch := (hopen.inter isOpen_interior).inter chart.chart.open_source
  have hpointPatch : point ∈ patch :=
    ⟨⟨hpoint, mem_interior_iff_mem_nhds.mpr hlocal⟩,
      mem_interiorSmoothCoordinateChart_source hinterior⟩
  have hpatchSource : patch ⊆ chart.chart.source := inter_subset_right
  have hpositive : 0 < (MeasureTheory.volume : Measure SpatialPoint) (chart.chart '' patch) :=
    (chart.chart.isOpen_image_of_subset_source hpatchOpen hpatchSource).measure_pos
      MeasureTheory.volume
      ⟨chart.chart point, point, hpointPatch, rfl⟩
  intro hzero
  have hpatchZero : data.volume patch = 0 :=
    measure_mono_null (fun _ hp => hp.1.1) hzero
  have hcomparisonImage := (hvolume patch (fun _ hp => interior_subset hp.1.2)).1
  have hcoordinateZero : (MeasureTheory.volume : Measure SpatialPoint) (chart.chart '' patch) = 0 := by
    apply le_antisymm _ zero_le
    simpa only [hpatchZero, mul_zero, chart, interiorSmoothCoordinateChart,
      interiorEuclideanChart_coe] using hcomparisonImage
  exact hpositive.ne' hcoordinateZero

end SmoothInitialData

namespace ManifoldAEConstancy

section LocalGluing

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  {measure : Measure X} [Measure.IsOpenPosMeasure measure]

theorem constants_eq_on_overlap
    (function : X → ℝ) {first second : Set X}
    (hfirst : IsOpen first) (hsecond : IsOpen second)
    (hoverlap : (first ∩ second).Nonempty) (firstConstant secondConstant : ℝ)
    (hfirstEqual : function =ᵐ[measure.restrict first] (fun _ => firstConstant))
    (hsecondEqual : function =ᵐ[measure.restrict second] (fun _ => secondConstant)) :
    firstConstant = secondConstant := by
  have hfirstRestricted : function =ᵐ[measure.restrict (first ∩ second)]
      (fun _ => firstConstant) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hfirstEqual
  have hsecondRestricted : function =ᵐ[measure.restrict (first ∩ second)]
      (fun _ => secondConstant) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hsecondEqual
  have hequal : (fun _ : X => firstConstant)
      =ᵐ[measure.restrict (first ∩ second)] (fun _ => secondConstant) :=
    hfirstRestricted.symm.trans hsecondRestricted
  obtain ⟨point, hpoint⟩ := hoverlap
  exact Measure.eqOn_open_of_ae_eq hequal (hfirst.inter hsecond)
    continuousOn_const continuousOn_const hpoint

theorem ae_constant_of_local_ae_constants
    (domain : Set X) (hconnected : IsPreconnected domain) (function : X → ℝ)
    (hlocal : ∀ point ∈ domain, ∃ neighborhood : Set X, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ neighborhood ⊆ domain ∧ ∃ constant : ℝ,
        function =ᵐ[measure.restrict neighborhood] (fun _ => constant)) :
    ∃ constant : ℝ, function =ᵐ[measure.restrict domain] (fun _ => constant) := by
  classical
  have hlocalSubtype (point : domain) : ∃ neighborhood : Set X, IsOpen neighborhood ∧
      point.val ∈ neighborhood ∧ neighborhood ⊆ domain ∧ ∃ constant : ℝ,
        function =ᵐ[measure.restrict neighborhood] (fun _ => constant) :=
    hlocal point.val point.property
  choose neighborhood hopen hpoint hsubset localConstant hequal using hlocalSubtype
  have hnear (first second : domain) (hsecond : second.val ∈ neighborhood first) :
      localConstant first = localConstant second :=
    constants_eq_on_overlap function (hopen first) (hopen second)
      ⟨second.val, hsecond, hpoint second⟩
      (localConstant first) (localConstant second) (hequal first) (hequal second)
  have hlocallyConstant : IsLocallyConstant localConstant := by
    apply (IsLocallyConstant.iff_exists_open localConstant).mpr
    intro point
    refine ⟨Subtype.val ⁻¹' neighborhood point, (hopen point).preimage continuous_subtype_val,
      hpoint point, ?_⟩
    intro other hother
    exact (hnear point other hother).symm
  letI : PreconnectedSpace domain := isPreconnected_iff_preconnectedSpace.mp hconnected
  obtain ⟨constant, hconstant⟩ := hlocallyConstant.exists_eq_const
  have hlocalEqual (point : domain) : function =ᵐ[measure.restrict (neighborhood point)]
      (fun _ => constant) := by
    simpa only [show localConstant point = constant from congrFun hconstant point] using hequal point
  obtain ⟨cover, hcountable, hcover⟩ := isOpen_iUnion_countable neighborhood hopen
  have hall : (⋃ point : domain, neighborhood point) = domain := by
    apply Subset.antisymm
    · exact iUnion_subset hsubset
    · intro point hp
      exact mem_iUnion.mpr ⟨⟨point, hp⟩, hpoint ⟨point, hp⟩⟩
  have hcovered : (⋃ point ∈ cover, neighborhood point) = domain := hcover.trans hall
  refine ⟨constant, ?_⟩
  rw [← hcovered]
  exact (ae_eq_restrict_biUnion_iff neighborhood hcountable function (fun _ => constant)).mpr
    (fun point _ => hlocalEqual point)

end LocalGluing

theorem ae_constant_on_intrinsic_open_domain
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (domain : Set M) (hopen : IsOpen domain) (hconnected : IsPreconnected domain)
    (function : M → ℝ)
    (hlocal : ∀ point ∈ domain, ∃ neighborhood : Set M, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ neighborhood ⊆ domain ∧ ∃ constant : ℝ,
        function =ᵐ[data.volume.restrict neighborhood] (fun _ => constant)) :
    ∃ constant : ℝ, function =ᵐ[data.volume.restrict domain] (fun _ => constant) := by
  letI : SecondCountableTopology M := endChart.secondCountableTopology
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  exact ae_constant_of_local_ae_constants domain hconnected function hlocal

theorem ae_constant_on_intrinsic_domain_from_interior
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (domain : Set M) (hopen : IsOpen domain)
    (hconnected : IsPreconnected (domain ∩ (𝓡∂ 3).interior M)) (function : M → ℝ)
    (hlocal : ∀ point ∈ domain ∩ (𝓡∂ 3).interior M,
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        neighborhood ⊆ domain ∩ (𝓡∂ 3).interior M ∧ ∃ constant : ℝ,
          function =ᵐ[data.volume.restrict neighborhood] (fun _ => constant)) :
    ∃ constant : ℝ, function =ᵐ[data.volume.restrict domain] (fun _ => constant) := by
  obtain ⟨constant, hequal⟩ := ae_constant_on_intrinsic_open_domain data endChart
    (domain ∩ (𝓡∂ 3).interior M)
    (hopen.inter ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp))) hconnected function hlocal
  have hmeasure : data.volume.restrict (domain ∩ (𝓡∂ 3).interior M) =
      data.volume.restrict domain := by
    rw [← Measure.restrict_restrict hopen.measurableSet, data.volume_restrict_interior endChart]
  exact ⟨constant, hmeasure ▸ hequal⟩

end ManifoldAEConstancy

end JSPPenrose

end
