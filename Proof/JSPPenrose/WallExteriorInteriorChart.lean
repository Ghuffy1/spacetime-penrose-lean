module

public import JSPPenrose.WallExteriorEnd
public import JSPPenrose.PullbackCoordinateFields

/-!
Positive-side ambient charts lift to genuine open Euclidean charts
of the retained manifold. Their inverse maps commute with inclusion,
so the actual metric and tensor coordinate fields agree as germs.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Classical ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

def positiveCoordinates (center : Retained function) : SmoothCoordinateChart M :=
  restrictCoordinates (interiorSmoothCoordinateChart center.val)
    {point : M | 0 < function point} (isOpen_lt continuous_const hsmooth.continuous)

include hinterior in
theorem positiveCoordinates_mem_source (center : Retained function)
    (hpositive : 0 < function center.val) :
    center.val ∈ (positiveCoordinates function hsmooth center).chart.source :=
  ⟨mem_interiorSmoothCoordinateChart_source (hinterior.pos center hpositive), hpositive⟩

def positiveChartInverse (center : Retained function) (coordinate : SpatialPoint) : Retained function :=
  if hnonnegative : 0 ≤ function ((positiveCoordinates function hsmooth center).chart.symm coordinate) then
    ⟨(positiveCoordinates function hsmooth center).chart.symm coordinate, hnonnegative⟩
  else center

theorem positiveChartInverse_val (center : Retained function) {coordinate : SpatialPoint}
    (hcoordinate : coordinate ∈ (positiveCoordinates function hsmooth center).chart.target) :
    (positiveChartInverse function hsmooth center coordinate).val =
      (positiveCoordinates function hsmooth center).chart.symm coordinate := by
  have hsource := (positiveCoordinates function hsmooth center).chart.map_target hcoordinate
  have hpositive : 0 < function ((positiveCoordinates function hsmooth center).chart.symm coordinate) :=
    hsource.2
  simp only [positiveChartInverse, dif_pos hpositive.le]

def positiveChart (center : Retained function) : OpenPartialHomeomorph (Retained function) SpatialPoint where
  toFun point := (positiveCoordinates function hsmooth center).chart point.val
  invFun := positiveChartInverse function hsmooth center
  source := Subtype.val ⁻¹' (positiveCoordinates function hsmooth center).chart.source
  target := (positiveCoordinates function hsmooth center).chart.target
  map_source' point hpoint := (positiveCoordinates function hsmooth center).chart.map_source hpoint
  map_target' coordinate hcoordinate := by
    change (positiveChartInverse function hsmooth center coordinate).val ∈
      (positiveCoordinates function hsmooth center).chart.source
    rw [positiveChartInverse_val function hsmooth center hcoordinate]
    exact (positiveCoordinates function hsmooth center).chart.map_target hcoordinate
  left_inv' point hpoint := by
    apply Subtype.ext
    rw [positiveChartInverse_val function hsmooth center
      ((positiveCoordinates function hsmooth center).chart.map_source hpoint),
      (positiveCoordinates function hsmooth center).chart.left_inv hpoint]
  right_inv' coordinate hcoordinate := by
    rw [positiveChartInverse_val function hsmooth center hcoordinate,
      (positiveCoordinates function hsmooth center).chart.right_inv hcoordinate]
  open_source := (positiveCoordinates function hsmooth center).chart.open_source.preimage continuous_subtype_val
  open_target := (positiveCoordinates function hsmooth center).chart.open_target
  continuousOn_toFun := (positiveCoordinates function hsmooth center).chart.continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ hpoint => hpoint)
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have hcontinuous := continuousOn_iff_continuous_domRestrict.mp
      (positiveCoordinates function hsmooth center).chart.continuousOn_invFun
    convert hcontinuous using 1
    funext point
    exact positiveChartInverse_val function hsmooth center point.property

def positiveSmoothChart (center : Retained function) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    SmoothCoordinateChart (Retained function) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  exact {
    chart := positiveChart function hsmooth center
    chart_smooth := (positiveCoordinates function hsmooth center).chart_smooth.comp
      (inclusion_smooth function hsmooth hinterior hregular).contMDiffOn
      (fun _ hpoint => hpoint)
    inverse_smooth := by
      have hambient : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
          (fun coordinate => (positiveChartInverse function hsmooth center coordinate).val)
          (positiveCoordinates function hsmooth center).chart.target := by
        apply (positiveCoordinates function hsmooth center).inverse_smooth.congr
        intro coordinate hcoordinate
        exact positiveChartInverse_val function hsmooth center hcoordinate
      exact lift_smoothOn function hsmooth hinterior hregular 𝓘(ℝ, SpatialPoint)
        (positiveChartInverse function hsmooth center) (positiveCoordinates function hsmooth center).chart.target
        hambient (fun coordinate hcoordinate => by
          rw [positiveChartInverse_val function hsmooth center hcoordinate]
          exact ((positiveCoordinates function hsmooth center).chart.map_target hcoordinate).2) }

theorem positiveSmoothChart_coordinate_germs (center : Retained function)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    {coordinate : SpatialPoint}
    (hcoordinate : coordinate ∈ (positiveCoordinates function hsmooth center).chart.target) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    (positiveSmoothChart function hsmooth hinterior hregular center).metricInCoordinates actual =ᶠ[𝓝 coordinate]
        (positiveCoordinates function hsmooth center).metricInCoordinates data ∧
      (positiveSmoothChart function hsmooth hinterior hregular center).tensorInCoordinates actual =ᶠ[𝓝 coordinate]
        (positiveCoordinates function hsmooth center).tensorInCoordinates data := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let source := positiveSmoothChart function hsmooth hinterior hregular center
  let target := positiveCoordinates function hsmooth center
  have hpointwise : ∀ᶠ other in 𝓝 coordinate,
      source.metricInCoordinates (restrictedData function hsmooth hinterior hregular data hcompact) other =
          target.metricInCoordinates data other ∧
        source.tensorInCoordinates (restrictedData function hsmooth hinterior hregular data hcompact) other =
          target.tensorInCoordinates data other := by
    filter_upwards [target.chart.open_target.mem_nhds hcoordinate] with other hother
    have hagreement : ((Subtype.val : Retained function → M) ∘ source.chart.symm) =ᶠ[𝓝 other]
        target.chart.symm := by
      filter_upwards [target.chart.open_target.mem_nhds hother] with point hpoint
      exact positiveChartInverse_val function hsmooth center hpoint
    exact source.pullback_coordinate_fields target data Subtype.val
      (inclusion_smooth function hsmooth hinterior hregular)
      (inclusion_differential_injective function hsmooth hinterior hregular)
      (boundary_compact function hsmooth hinterior hregular hcompact) other hother hagreement
  exact ⟨hpointwise.mono (fun _ h => h.1), hpointwise.mono (fun _ h => h.2)⟩

end

end JSPPenrose.WallExterior
