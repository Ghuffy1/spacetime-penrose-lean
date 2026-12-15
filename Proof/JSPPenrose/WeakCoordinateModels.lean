module

public import JSPPenrose.GlobalWeakMaximumC1
public import JSPPenrose.ReflectedWeakMaximumC1

/-!
Local coordinate models for the global weak maximum principle. Interior
coordinates use the inverse chart. Boundary coordinates use the inverse
half-space chart after the explicit normal fold.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {X : Type*} [TopologicalSpace X]

def localWeakCoordinateModel_of_chart
    (function : X → ℝ) (center : X)
    (chart : OpenPartialHomeomorph X SpatialPoint) (hcenter : center ∈ chart.source)
    (region : Set SpatialPoint) (hregion : IsOpen region) (hconnected : IsPreconnected region)
    (hbase : chart center ∈ region) (htarget : region ⊆ chart.target)
    (hregular : ContDiffOn ℝ 1 (function ∘ chart.symm) region)
    (operator : FullEllipticOp 3) (hlip : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    (value : H1amb region) (source : L2D region)
    (hsolution : IsLocalWeakSolution operator region value source)
    (hsource : ∀ᵐ point ∂volume.restrict region, (source point : ℝ) ≤ 0)
    (hvalue : (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] function ∘ chart.symm) :
    LocalWeakCoordinateModel function center where
  region := region
  isOpen_region := hregion
  isPreconnected_region := hconnected
  base := chart center
  base_mem := hbase
  coordinate := chart
  continuousAt_coordinate := chart.continuousAt hcenter
  coordinate_center := rfl
  parametrization := chart.symm
  representative := function ∘ chart.symm
  contDiff_representative := hregular
  representative_parametrization := fun _ _ => rfl
  representative_base := by simp only [Function.comp_apply, chart.left_inv hcenter]
  represents_near_center := by
    filter_upwards [chart.open_source.mem_nhds hcenter] with point hpoint
    simp only [Function.comp_apply, chart.left_inv hpoint]
  operator := operator
  lip := hlip
  zero_potential := hpotential
  value := value
  source := source
  solution := hsolution
  source_nonpos := hsource
  value_representative := hvalue

/-- The reflected representative is the original function composed with
the inverse half-space coordinates after folding into the upper side. -/
def localWeakCoordinateModel_of_boundary_chart
    (function : X → ℝ) (center : X) (normal : SpatialIndex)
    (coordinate : X → SpatialPoint) (hcontinuous : ContinuousAt coordinate center)
    (parametrization : SpatialPoint → X)
    (hcoordinate : coordinate center normal = 0)
    (hleftInverse : ∀ᶠ point in 𝓝 center,
      0 ≤ coordinate point normal ∧ parametrization (coordinate point) = point)
    {radius : ℝ} (hradius : 0 < radius)
    (hregular : ContDiffOn ℝ 1 (function ∘ parametrization)
      (Metric.closedBall (coordinate center) radius ∩ {point | 0 ≤ point normal}))
    (hneumann : ∀ point ∈ Metric.closedBall (coordinate center) radius, point normal = 0 →
      fderivWithin ℝ (function ∘ parametrization)
        (Metric.closedBall (coordinate center) radius ∩ {other | 0 ≤ other normal}) point
          (EuclideanSpace.single normal 1) = 0)
    (operator : FullEllipticOp 3) (hlip : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    (value : H1amb (Metric.ball (coordinate center) radius))
    (source : L2D (Metric.ball (coordinate center) radius))
    (hsolution : IsLocalWeakSolution operator (Metric.ball (coordinate center) radius) value source)
    (hsource : ∀ᵐ point ∂volume.restrict (Metric.ball (coordinate center) radius), (source point : ℝ) ≤ 0)
    (hvalue : (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (Metric.ball (coordinate center) radius)]
      evenExtension normal (function ∘ parametrization)) :
    LocalWeakCoordinateModel function center where
  region := Metric.ball (coordinate center) radius
  isOpen_region := Metric.isOpen_ball
  isPreconnected_region := (convex_ball (coordinate center) radius).isPreconnected
  base := coordinate center
  base_mem := Metric.mem_ball_self hradius
  coordinate := coordinate
  continuousAt_coordinate := hcontinuous
  coordinate_center := rfl
  parametrization := parametrization ∘ foldUpper normal
  representative := evenExtension normal (function ∘ parametrization)
  contDiff_representative :=
    (contDiffOn_evenExtension_of_neumann normal (coordinate center) hcoordinate hradius
      (function ∘ parametrization) hregular hneumann).1
  representative_parametrization := by
    intro point _
    rw [evenExtension_eq_comp_fold]
    rfl
  representative_base := by
    have hleft : parametrization (coordinate center) = center := hleftInverse.self_of_nhds.2
    rw [show evenExtension normal (function ∘ parametrization) (coordinate center) =
      (function ∘ parametrization) (coordinate center) from
        signedExtension_of_nonneg normal 1 _ (by simp [hcoordinate])]
    simp only [Function.comp_apply, hleft]
  represents_near_center := by
    filter_upwards [hleftInverse] with point hpoint
    rw [show evenExtension normal (function ∘ parametrization) (coordinate point) =
      (function ∘ parametrization) (coordinate point) from
        signedExtension_of_nonneg normal 1 _ hpoint.1]
    simp only [Function.comp_apply, hpoint.2]
  operator := operator
  lip := hlip
  zero_potential := hpotential
  value := value
  source := source
  solution := hsolution
  source_nonpos := hsource
  value_representative := hvalue

end JSPPenrose.WeakComparison
