module

public import JSPPenrose.WallExteriorCoordinates
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Algebra.Group.Basic
@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Classical ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

structure AdaptedChart (function : M → ℝ) (center : Retained function) where
  coordinates : Coordinates M
  mem_source : center.val ∈ coordinates.chart.source
  nonnegative_iff : ∀ point ∈ coordinates.chart.source,
    0 ≤ coordinates.chart point 0 ↔ 0 ≤ function point
  positive_iff : ∀ point ∈ coordinates.chart.source,
    0 < coordinates.chart point 0 ↔ 0 < function point

def translatedCoordinates (original : SmoothCoordinateChart M) (offset : SpatialPoint) :
    SmoothCoordinateChart M where
  chart := original.chart.trans (Homeomorph.addRight offset).toOpenPartialHomeomorph
  chart_smooth := by
    change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
      (fun point => original.chart point + offset)
      (original.chart.source ∩ original.chart ⁻¹' (Set.univ : Set SpatialPoint))
    exact (original.chart_smooth.add contMDiffOn_const).mono inter_subset_left
  inverse_smooth := by
    change ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
      (fun point => original.chart.symm (point + -offset))
      (Set.univ ∩ (fun point : SpatialPoint => point + -offset) ⁻¹' original.chart.target)
    apply original.inverse_smooth.comp
      (contMDiff_id.add contMDiff_const).contMDiffOn
    intro point hpoint
    exact hpoint.2

def restrictCoordinates (original : SmoothCoordinateChart M) (region : Set M)
    (hregion : IsOpen region) : SmoothCoordinateChart M where
  chart := original.chart.restrOpen region hregion
  chart_smooth := original.chart_smooth.mono inter_subset_left
  inverse_smooth := original.inverse_smooth.mono inter_subset_left

theorem interior_adaptedChart (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (center : Retained function) (hi : (𝓡∂ 3).IsInteriorPoint center.val) : Nonempty (AdaptedChart function center) := by
  by_cases hzero : function center.val = 0
  · obtain ⟨level⟩ := RegularLevelSurface.exists_level_chart function hsmooth
      hi (hregular center.val hzero)
    let original : SmoothCoordinateChart M := {
      chart := level.chart.trans BoundaryModel.split.toHomeomorph.toOpenPartialHomeomorph
      chart_smooth := (BoundaryModel.split.contDiff.contMDiff.comp_contMDiffOn level.chart_smooth).mono
        inter_subset_left
      inverse_smooth := by
        change ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
          (level.chart.symm ∘ BoundaryModel.split.symm)
          (Set.univ ∩ BoundaryModel.split.symm ⁻¹' level.chart.target)
        exact level.inverse_smooth.comp BoundaryModel.split.symm.contDiff.contMDiff.contMDiffOn
          (fun _ hpoint => hpoint.2) }
    have hsource : original.chart.source = level.chart.source := by
      ext point
      simp [original]
    refine ⟨{ coordinates := .full original
              mem_source := hsource.symm ▸ level.mem_source
              nonnegative_iff := ?_
              positive_iff := ?_ }⟩
    · intro point hpoint
      have hheight := level.height_eq point (hsource ▸ hpoint)
      change 0 ≤ (level.chart point).2 ↔ 0 ≤ function point
      rw [hheight]
    · intro point hpoint
      have hheight := level.height_eq point (hsource ▸ hpoint)
      change 0 < (level.chart point).2 ↔ 0 < function point
      rw [hheight]
  · have hpositive : 0 < function center.val := lt_of_le_of_ne center.property (Ne.symm hzero)
    let original := interiorSmoothCoordinateChart center.val
    let offset := (1 - original.chart center.val 0) • spatialDirection 0
    let shifted := translatedCoordinates original offset
    let region := {point : M | 0 < function point} ∩
      (shifted.chart.source ∩ shifted.chart ⁻¹' {point : SpatialPoint | 0 < point 0})
    have hregion : IsOpen region :=
      (isOpen_lt continuous_const hsmooth.continuous).inter
        (shifted.chart.isOpen_inter_preimage
          (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous))
    let restricted := restrictCoordinates shifted region hregion
    have hshifted : center.val ∈ shifted.chart.source := by
      change center.val ∈ original.chart.source ∩ original.chart ⁻¹' (Set.univ : Set SpatialPoint)
      exact ⟨mem_interiorSmoothCoordinateChart_source hi, mem_univ _⟩
    have hheight : shifted.chart center.val 0 = 1 := by
      change (original.chart center.val + offset) 0 = 1
      simp only [offset, PiLp.add_apply, PiLp.smul_apply, spatialDirection,
        PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
      ring
    have hcenterRegion : center.val ∈ region := ⟨hpositive, hshifted, by
      change 0 < shifted.chart center.val 0
      rw [hheight]
      norm_num⟩
    refine ⟨{ coordinates := .full restricted
              mem_source := ⟨hshifted, hcenterRegion⟩
              nonnegative_iff := ?_
              positive_iff := ?_ }⟩
    · intro point hpoint
      change point ∈ shifted.chart.source ∩ region at hpoint
      exact iff_of_true hpoint.2.2.2.le hpoint.2.1.le
    · intro point hpoint
      change point ∈ shifted.chart.source ∩ region at hpoint
      exact iff_of_true hpoint.2.2.2 hpoint.2.1

theorem exists_adaptedChart (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hinterior : Side function)
    (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (center : Retained function) : Nonempty (AdaptedChart function center) := by
  by_cases hi : (𝓡∂ 3).IsInteriorPoint center.val
  · exact interior_adaptedChart function hsmooth hregular center hi
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp (hinterior.side center hi)
  let c := chartAt (EuclideanHalfSpace 3) center.val
  have hs : (Coordinates.wall center.val U hu).chart.source = c.source ∩ U :=
    OpenPartialHomeomorph.extend_source (c.restrOpen U hu) (I := 𝓡∂ 3)
  refine ⟨⟨.wall center.val U hu,hs.symm ▸ ⟨mem_chart_source _ _,hx⟩,?_,?_⟩⟩
  · intro y hy
    rw [hs] at hy
    exact iff_of_true (c y).property (hU hy.2).1
  · intro y hy
    rw [hs] at hy
    exact (wall_pos center.val y hy.1).trans (hU hy.2).2.symm

variable (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

def adaptedChart (center : Retained function) : AdaptedChart function center :=
  Classical.choice (exists_adaptedChart function hsmooth hinterior hregular center)

def exteriorChartInverse (center : Retained function) (coordinate : EuclideanHalfSpace 3) :
    Retained function :=
  if hnonnegative : 0 ≤ function
      ((adaptedChart function hsmooth hinterior hregular center).coordinates.chart.symm coordinate.val) then
    ⟨(adaptedChart function hsmooth hinterior hregular center).coordinates.chart.symm coordinate.val,
      hnonnegative⟩
  else center

theorem exteriorChartInverse_val (center : Retained function)
    {coordinate : EuclideanHalfSpace 3}
    (hcoordinate : coordinate.val ∈
      (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.target) :
    (exteriorChartInverse function hsmooth hinterior hregular center coordinate).val =
      (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.symm coordinate.val := by
  let localChart := adaptedChart function hsmooth hinterior hregular center
  have hnonnegative : 0 ≤ function (localChart.coordinates.chart.symm coordinate.val) := by
    apply (localChart.nonnegative_iff _ (localChart.coordinates.chart.map_target hcoordinate)).mp
    rw [localChart.coordinates.chart.right_inv hcoordinate]
    exact coordinate.property
  unfold exteriorChartInverse
  split
  · rfl
  · rename_i hnot
    exact (hnot hnonnegative).elim

def exteriorChart (center : Retained function) :
    OpenPartialHomeomorph (Retained function) (EuclideanHalfSpace 3) where
  toFun point := (𝓡∂ 3).symm
    ((adaptedChart function hsmooth hinterior hregular center).coordinates.chart point.val)
  invFun := exteriorChartInverse function hsmooth hinterior hregular center
  source := {point | point.val ∈
    (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.source}
  target := {coordinate | coordinate.val ∈
    (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.target}
  map_source' point hpoint := by
    let localChart := adaptedChart function hsmooth hinterior hregular center
    have hnonnegative := (localChart.nonnegative_iff point.val hpoint).mpr point.property
    change ((𝓡∂ 3).symm (localChart.coordinates.chart point.val)).val ∈ localChart.coordinates.chart.target
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hnonnegative]
    exact localChart.coordinates.chart.map_source hpoint
  map_target' coordinate hcoordinate := by
    change (exteriorChartInverse function hsmooth hinterior hregular center coordinate).val ∈
      (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.source
    rw [exteriorChartInverse_val function hsmooth hinterior hregular center hcoordinate]
    exact (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.map_target hcoordinate
  left_inv' point hpoint := by
    let localChart := adaptedChart function hsmooth hinterior hregular center
    have hnonnegative := (localChart.nonnegative_iff point.val hpoint).mpr point.property
    have htarget : ((𝓡∂ 3).symm (localChart.coordinates.chart point.val)).val ∈
        localChart.coordinates.chart.target := by
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hnonnegative]
      exact localChart.coordinates.chart.map_source hpoint
    apply Subtype.ext
    rw [exteriorChartInverse_val function hsmooth hinterior hregular center htarget,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hnonnegative,
      localChart.coordinates.chart.left_inv hpoint]
  right_inv' coordinate hcoordinate := by
    rw [exteriorChartInverse_val function hsmooth hinterior hregular center hcoordinate,
      (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.right_inv hcoordinate]
    exact (𝓡∂ 3).left_inv coordinate
  open_source := (adaptedChart function hsmooth hinterior hregular center).coordinates.open_source.preimage
    continuous_subtype_val
  open_target := (adaptedChart function hsmooth hinterior hregular center).coordinates.open_target
  continuousOn_toFun := (𝓡∂ 3).continuous_symm.comp_continuousOn
    ((adaptedChart function hsmooth hinterior hregular center).coordinates.chart_smooth.continuousOn.comp
      continuous_subtype_val.continuousOn (fun _ hpoint => hpoint))
  continuousOn_invFun := by
    let localChart := adaptedChart function hsmooth hinterior hregular center
    let region : Set (EuclideanHalfSpace 3) := {coordinate | coordinate.val ∈ localChart.coordinates.chart.target}
    have hcontinuous : ContinuousOn
        (fun coordinate : EuclideanHalfSpace 3 => localChart.coordinates.chart.symm coordinate.val) region :=
      localChart.coordinates.inverse_smooth.continuousOn.comp
        continuous_subtype_val.continuousOn (fun _ hpoint => hpoint)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have hrestricted := continuousOn_iff_continuous_domRestrict.mp hcontinuous
    convert hrestricted using 1
    funext point
    exact exteriorChartInverse_val function hsmooth hinterior hregular center point.property

theorem exteriorChart_val (center point : Retained function)
    (hpoint : point.val ∈
      (adaptedChart function hsmooth hinterior hregular center).coordinates.chart.source) :
    (exteriorChart function hsmooth hinterior hregular center point).val =
      (adaptedChart function hsmooth hinterior hregular center).coordinates.chart point.val := by
  change ((𝓡∂ 3).symm
    ((adaptedChart function hsmooth hinterior hregular center).coordinates.chart point.val)).val = _
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le
    (((adaptedChart function hsmooth hinterior hregular center).nonnegative_iff point.val hpoint).mpr
      point.property)]

end

end JSPPenrose.WallExterior
