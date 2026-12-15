module

public import JSPPenrose.WallExteriorLift
public import JSPPenrose.PullbackCoordinateFields
public import JSPPenrose.TrimmedAsymptoticEnd

/-!
An asymptotic chart whose image has positive defining function lifts to
the actual closed exterior. Pulling back the initial data preserves its
coordinate metric and tensor throughout that chart's Euclidean tail.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Classical ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

def restrictedData (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    SmoothInitialData (Retained function) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  exact data.pullback Subtype.val
    (inclusion_smooth function hsmooth hinterior hregular)
    (inclusion_differential_injective function hsmooth hinterior hregular)
    (boundary_compact function hsmooth hinterior hregular hcompact)

def liftedEndInverse (base : Retained function) (endChart : AsymptoticEnd M)
    (coordinate : SpatialPoint) : Retained function :=
  if hnonnegative : 0 ≤ function (endChart.chart.symm coordinate) then
    ⟨endChart.chart.symm coordinate, hnonnegative⟩
  else base

theorem liftedEndInverse_val (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ endChart.chart.target) :
    (liftedEndInverse function base endChart coordinate).val = endChart.chart.symm coordinate := by
  have hnonnegative := (hpositive _ (endChart.chart.map_target hcoordinate)).le
  simp only [liftedEndInverse, dif_pos hnonnegative]

def liftedEndChart (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point) :
    OpenPartialHomeomorph (Retained function) SpatialPoint where
  toFun point := endChart.chart point.val
  invFun := liftedEndInverse function base endChart
  source := Subtype.val ⁻¹' endChart.chart.source
  target := endChart.chart.target
  map_source' point hpoint := endChart.chart.map_source hpoint
  map_target' coordinate hcoordinate := by
    change (liftedEndInverse function base endChart coordinate).val ∈ endChart.chart.source
    rw [liftedEndInverse_val function base endChart hpositive hcoordinate]
    exact endChart.chart.map_target hcoordinate
  left_inv' point hpoint := by
    apply Subtype.ext
    rw [liftedEndInverse_val function base endChart hpositive (endChart.chart.map_source hpoint),
      endChart.chart.left_inv hpoint]
  right_inv' coordinate hcoordinate := by
    rw [liftedEndInverse_val function base endChart hpositive hcoordinate,
      endChart.chart.right_inv hcoordinate]
  open_source := endChart.chart.open_source.preimage continuous_subtype_val
  open_target := endChart.chart.open_target
  continuousOn_toFun := endChart.chart.continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ hpoint => hpoint)
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have hcontinuous := continuousOn_iff_continuous_domRestrict.mp endChart.chart.continuousOn_invFun
    convert hcontinuous using 1
    funext point
    exact liftedEndInverse_val function base endChart hpositive point.property

def liftedEnd (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    AsymptoticEnd (Retained function) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  have hretainedClosed : IsClosed {point : M | 0 ≤ function point} :=
    isClosed_le continuous_const hsmooth.continuous
  have hinclusion : Topology.IsClosedEmbedding (Subtype.val : Retained function → M) :=
    hretainedClosed.isClosedEmbedding_subtypeVal
  exact {
    compactSet := Subtype.val ⁻¹' endChart.compactSet
    compactSet_isCompact := hinclusion.isCompact_preimage endChart.compactSet_isCompact
    boundary_subset := by
      intro point hpoint
      have hzero := (isBoundaryPoint_iff function hsmooth hinterior hregular point).mp hpoint
      by_contra houtside
      have hsource : point.val ∈ endChart.chart.source := by
        rw [endChart.chart_source]
        exact houtside
      have := hpositive point.val hsource
      linarith
    radius := endChart.radius
    radius_pos := endChart.radius_pos
    chart := liftedEndChart function base endChart hpositive
    chart_source := by
      change Subtype.val ⁻¹' endChart.chart.source = (Subtype.val ⁻¹' endChart.compactSet)ᶜ
      rw [endChart.chart_source, preimage_compl]
    chart_target := endChart.chart_target
    chart_smooth := endChart.chart_smooth.comp
      (inclusion_smooth function hsmooth hinterior hregular).contMDiffOn
      (fun _ hpoint => hpoint)
    inverse_smooth := by
      have hambient : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
          (fun coordinate => (liftedEndInverse function base endChart coordinate).val)
          endChart.chart.target := by
        apply endChart.inverse_smooth.congr
        intro coordinate hcoordinate
        exact liftedEndInverse_val function base endChart hpositive hcoordinate
      exact lift_smoothOn function hsmooth hinterior hregular 𝓘(ℝ, SpatialPoint)
        (liftedEndInverse function base endChart) endChart.chart.target hambient
        (fun coordinate hcoordinate => by
          rw [liftedEndInverse_val function base endChart hpositive hcoordinate]
          exact hpositive _ (endChart.chart.map_target hcoordinate)) }

theorem liftedEnd_coordinate_fields (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    {coordinate : SpatialPoint} (hcoordinate : endChart.radius < ‖coordinate‖) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    let retainedEnd := liftedEnd function hsmooth hinterior hregular base endChart hpositive
    retainedEnd.metricInCoordinates actual coordinate = endChart.metricInCoordinates data coordinate ∧
      retainedEnd.tensorInCoordinates actual coordinate = endChart.tensorInCoordinates data coordinate := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let retainedEnd := liftedEnd function hsmooth hinterior hregular base endChart hpositive
  have htarget : coordinate ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hcoordinate
  have hsource : coordinate ∈ retainedEnd.chart.target := by
    change coordinate ∈ endChart.chart.target
    exact htarget
  have hagreement : ((Subtype.val : Retained function → M) ∘ retainedEnd.chart.symm) =ᶠ[𝓝 coordinate]
      endChart.chart.symm := by
    filter_upwards [endChart.chart.open_target.mem_nhds htarget] with other hother
    change (liftedEndInverse function base endChart other).val = endChart.chart.symm other
    exact liftedEndInverse_val function base endChart hpositive hother
  exact retainedEnd.toSmoothCoordinateChart.pullback_coordinate_fields endChart.toSmoothCoordinateChart
    data Subtype.val (inclusion_smooth function hsmooth hinterior hregular)
    (inclusion_differential_injective function hsmooth hinterior hregular)
    (boundary_compact function hsmooth hinterior hregular hcompact) coordinate hsource hagreement

theorem liftedEnd_hasRequiredDecay (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    (hdecay : endChart.HasRequiredDecay data) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    (liftedEnd function hsmooth hinterior hregular base endChart hpositive).HasRequiredDecay
      (restrictedData function hsmooth hinterior hregular data hcompact) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  obtain ⟨rate, hrate, hmetric, htensor⟩ := hdecay
  refine ⟨rate, hrate, ?_, ?_⟩
  · apply tensorDecay_of_coordinate_tail_eq (radius := endChart.radius) _ hmetric
    intro coordinate hcoordinate
    rw [(liftedEnd_coordinate_fields function hsmooth hinterior hregular
      base endChart hpositive data hcompact hcoordinate).1]
  · apply tensorDecay_of_coordinate_tail_eq (radius := endChart.radius) _ htensor
    intro coordinate hcoordinate
    exact (liftedEnd_coordinate_fields function hsmooth hinterior hregular
      base endChart hpositive data hcompact hcoordinate).2

def liftedEndCharges (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    (charges : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    let retainedEnd := liftedEnd function hsmooth hinterior hregular base endChart hpositive
    ADMCharges (retainedEnd.metricInCoordinates actual) (retainedEnd.tensorInCoordinates actual) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  exact charges.ofCoordinateTailEq endChart.radius
    (fun coordinate hcoordinate => (liftedEnd_coordinate_fields function hsmooth hinterior hregular
      base endChart hpositive data hcompact hcoordinate).1)
    (fun coordinate hcoordinate => (liftedEnd_coordinate_fields function hsmooth hinterior hregular
      base endChart hpositive data hcompact hcoordinate).2)

theorem liftedEndCharges_values (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    (charges : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    let retainedCharges := liftedEndCharges function hsmooth hinterior hregular base endChart
      hpositive data hcompact charges
    retainedCharges.energy = charges.energy ∧ retainedCharges.momentum = charges.momentum ∧
      retainedCharges.mass = charges.mass := ⟨rfl, rfl, rfl⟩

theorem exists_liftedEnd_avoiding_compact [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (compact : Set M) (hcompact : IsCompact compact)
    (hpositive : ∀ point ∉ compact, 0 < function point)
    (hzeroCompact : IsCompact {point : M | function point = 0})
    (charges : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∃ retainedEnd : AsymptoticEnd (Retained function),
      let actual := restrictedData function hsmooth hinterior hregular data hzeroCompact
      retainedEnd.HasRequiredDecay actual ∧
        (∀ point, point.val ∈ compact → point ∈ retainedEnd.compactSet) ∧
        ∃ retainedCharges : ADMCharges (retainedEnd.metricInCoordinates actual)
            (retainedEnd.tensorInCoordinates actual),
          retainedCharges.energy = charges.energy ∧ retainedCharges.momentum = charges.momentum ∧
            retainedCharges.mass = charges.mass := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  obtain ⟨radius, hradius, htailCompact, hcontainment⟩ :=
    endChart.exists_trim_avoiding_compact data hdecay hcore hcompact
  let trimmed := endChart.trim radius hradius htailCompact
  have htailPositive : ∀ point ∈ trimmed.chart.source, 0 < function point := by
    intro point hpoint
    apply hpositive point
    intro hin
    have hinside := hcontainment hin
    rw [trimmed.chart_source] at hpoint
    exact hpoint hinside
  let coordinate := (radius + 1) • spatialDirection 0
  have hcoordinate : coordinate ∈ trimmed.chart.target := by
    rw [trimmed.chart_target]
    have hradiusPositive : 0 < radius := lt_of_lt_of_le endChart.radius_pos hradius
    have hnorm : ‖coordinate‖ = radius + 1 := by
      simp only [coordinate, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < radius + 1)]
      simp [spatialDirection]
    change radius < ‖coordinate‖
    rw [hnorm]
    linarith
  let base : Retained function :=
    ⟨trimmed.chart.symm coordinate, (htailPositive _ (trimmed.chart.map_target hcoordinate)).le⟩
  let actual := restrictedData function hsmooth hinterior hregular data hzeroCompact
  let retainedEnd := liftedEnd function hsmooth hinterior hregular base trimmed htailPositive
  have htrimDecay : trimmed.HasRequiredDecay data :=
    (endChart.trim_hasRequiredDecay radius hradius htailCompact data).mpr hdecay
  have hretainedDecay : retainedEnd.HasRequiredDecay actual :=
    liftedEnd_hasRequiredDecay function hsmooth hinterior hregular base trimmed htailPositive
      data hzeroCompact htrimDecay
  let trimmedCharges : ADMCharges (trimmed.metricInCoordinates data) (trimmed.tensorInCoordinates data) :=
    charges
  let retainedCharges := liftedEndCharges function hsmooth hinterior hregular base trimmed
    htailPositive data hzeroCompact trimmedCharges
  refine ⟨retainedEnd, hretainedDecay, ?_, retainedCharges, ?_⟩
  · intro point hpoint
    change point.val ∈ trimmed.compactSet
    exact hcontainment hpoint
  · exact ⟨rfl, rfl, rfl⟩

include hsmooth in
theorem zeroLevel_compact_of_positive_outside (compact : Set M) (hcompact : IsCompact compact)
    (hpositive : ∀ point ∉ compact, 0 < function point) :
    IsCompact {point : M | function point = 0} := by
  apply hcompact.of_isClosed_subset (isClosed_eq hsmooth.continuous continuous_const)
  intro point hpoint
  by_contra houtside
  have := hpositive point houtside
  change function point = 0 at hpoint
  linarith

end

end JSPPenrose.WallExterior
