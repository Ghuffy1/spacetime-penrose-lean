module

public import JSPPenrose.WallExteriorInteriorChart
public import JSPPenrose.WallExteriorDensity
public import JSPPenrose.LocalConstraintDensities
public import JSPPenrose.ContractionRegularity

/-!
The actual retained metric and tensor have the same constraint densities
as their ambient data. Interior coordinate identities extend to the new
boundary by continuity, so ambient dominant energy transfers pointwise.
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

theorem constraint_densities_pullback_of_positive (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function) (hpositive : 0 < function point.val),
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    actual.intrinsicEnergyDensity point = data.intrinsicEnergyDensity point.val ∧
      actual.intrinsicMomentumNormSq point = data.intrinsicMomentumNormSq point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point hpositive
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let source := positiveSmoothChart function hsmooth hinterior hregular point
  let target := positiveCoordinates function hsmooth point
  let coordinate := source.chart point
  have hsource : point ∈ source.chart.source :=
    positiveCoordinates_mem_source function hsmooth hinterior point hpositive
  have hcoordinate : coordinate ∈ source.chart.target := source.chart.map_source hsource
  have htarget : coordinate ∈ target.chart.target := hcoordinate
  have hround : source.chart.symm coordinate = point := source.chart.left_inv hsource
  have hvalue : target.chart.symm coordinate = point.val := by
    change target.chart.symm (target.chart point.val) = point.val
    exact target.chart.left_inv hsource
  have hfields := positiveSmoothChart_coordinate_germs function hsmooth hinterior hregular
    point data hcompact htarget
  have hfirst := source.constraint_densities_of_germs actual hcoordinate hfields.1 hfields.2
  have hsecond := target.constraint_densities_of_germs data htarget
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  rw [hround] at hfirst
  rw [hvalue] at hsecond
  exact ⟨hfirst.2.1.trans hsecond.2.1.symm,
    hfirst.2.2.2.1.trans hsecond.2.2.2.1.symm⟩

theorem constraint_densities_pullback (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function),
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    actual.intrinsicEnergyDensity point = data.intrinsicEnergyDensity point.val ∧
      actual.intrinsicMomentumNormSq point = data.intrinsicMomentumNormSq point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  have hfirst : Continuous (fun point : Retained function =>
      (actual.intrinsicEnergyDensity point, actual.intrinsicMomentumNormSq point)) :=
    actual.intrinsicEnergyDensity_smooth.continuous.prodMk
      actual.intrinsicMomentumNormSq_smooth.continuous
  have hsecond : Continuous (fun point : Retained function =>
      (data.intrinsicEnergyDensity point.val, data.intrinsicMomentumNormSq point.val)) :=
    (data.intrinsicEnergyDensity_smooth.continuous.prodMk
      data.intrinsicMomentumNormSq_smooth.continuous).comp continuous_subtype_val
  have hequality := scalar_eq_of_positivePart function hsmooth hinterior hregular hfirst hsecond
    (fun other hpositive => Prod.ext
      (constraint_densities_pullback_of_positive function hsmooth hinterior hregular
        data hcompact other hpositive).1
      (constraint_densities_pullback_of_positive function hsmooth hinterior hregular
        data hcompact other hpositive).2)
  exact ⟨congrArg Prod.fst (congrFun hequality point),
    congrArg Prod.snd (congrFun hequality point)⟩

theorem dominantEnergyAt_pullback_iff (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    ∀ (point : Retained function),
    (restrictedData function hsmooth hinterior hregular data hcompact).intrinsicDominantEnergyAt point ↔
      data.intrinsicDominantEnergyAt point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  obtain ⟨henergy, hmomentum⟩ :=
    constraint_densities_pullback function hsmooth hinterior hregular data hcompact point
  change Real.sqrt _ ≤ _ ↔ Real.sqrt _ ≤ _
  rw [henergy, hmomentum]

theorem satisfiesDominantEnergyCondition_of_on_retained (data : SmoothInitialData M)
    (hcompact : IsCompact {point : M | function point = 0})
    (hcondition : ∀ point : M, 0 ≤ function point → data.intrinsicDominantEnergyAt point) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    (restrictedData function hsmooth hinterior hregular data hcompact).SatisfiesDominantEnergyCondition := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  exact (dominantEnergyAt_pullback_iff function hsmooth hinterior hregular data hcompact point).mpr
    (hcondition point.val point.property)

end

end JSPPenrose.WallExterior
