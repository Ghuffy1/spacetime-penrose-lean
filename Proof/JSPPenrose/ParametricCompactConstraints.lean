import JSPPenrose.ParametricCollarCoordinates
import JSPPenrose.ContractionRegularity
import Mathlib.Topology.Order.DenselyOrdered

/-!
The actual compact collar constraints depend continuously on a jointly
smooth conformal factor, including both endpoint leaves.
-/

set_option maxHeartbeats 425000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance parametricCompactConstraintsInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance parametricCompactConstraintsInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

def compactCoordinates (center : S) (point : S × Set.Icc left right) : SpatialPoint :=
  BoundaryModel.split ((chartAt SurfacePoint center) point.1, point.2.val)

theorem compactCoordinates_eq_interiorChart (center : S) (point : S × Set.Icc left right) :
    compactCoordinates center point = (interiorChart (left := left) (right := right) center).chart point := by
  rw [chart_factors_inclusion]
  rfl

omit [IsManifold (𝓡 2) ∞ S] hinterval in
theorem compactCoordinates_continuousAt (center : S) {point : S × Set.Icc left right}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    ContinuousAt (compactCoordinates (left := left) (right := right) center) point :=
  BoundaryModel.split.continuous.continuousAt.comp
    (((chartAt SurfacePoint center).continuousAt hpoint).comp continuousAt_fst |>.prodMk
      (continuous_subtype_val.continuousAt.comp continuousAt_snd))

variable [CompactSpace S]
  (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse coefficient normalCorrection : S × ℝ → ℝ)
  (factor : ℝ → S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormal : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
  (hfactor : ContMDiff (𝓘(ℝ, ℝ).prod model) 𝓘(ℝ, ℝ) ∞ (Function.uncurry factor))
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0)

def factorFamilyInitialData (parameter : ℝ) : SmoothInitialData (S × Set.Icc left right) :=
  compactInitialData surface data lapse (factor parameter) coefficient normalCorrection field
    hlapse (factorFamilySlice_smooth factor hfactor parameter) hcoefficient hnormal hfield hpositive

theorem factorFamily_constraint_coordinate_identity (center : S)
    (parameter : ℝ) (point : S × Set.Icc left right)
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) :
    let actual := factorFamilyInitialData (left := left) (right := right) surface data lapse coefficient
      normalCorrection factor field hlapse hcoefficient hnormal hfactor hfield hpositive parameter
    actual.intrinsicEnergyDensity point =
        energyDensity (familyMetricCoordinates surface data center lapse factor parameter)
          (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field parameter)
          (compactCoordinates center point) ∧
      actual.intrinsicMomentumNormSq point =
        momentumNormSq (familyMetricCoordinates surface data center lapse factor parameter)
          (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field parameter)
          (compactCoordinates center point) := by
  let actual := factorFamilyInitialData (left := left) (right := right) surface data lapse coefficient
    normalCorrection factor field hlapse hcoefficient hnormal hfactor hfield hpositive parameter
  let first := fun time : Set.Icc left right =>
    (actual.intrinsicEnergyDensity (point.1, time), actual.intrinsicMomentumNormSq (point.1, time))
  let second := fun time : Set.Icc left right =>
    (energyDensity (familyMetricCoordinates surface data center lapse factor parameter)
        (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field parameter)
        (compactCoordinates center (point.1, time)),
      momentumNormSq (familyMetricCoordinates surface data center lapse factor parameter)
        (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field parameter)
        (compactCoordinates center (point.1, time)))
  have hfirst : Continuous first :=
    (actual.intrinsicEnergyDensity_smooth.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      (actual.intrinsicMomentumNormSq_smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hcoordinate (time : Set.Icc left right) :
      BoundaryModel.projection (compactCoordinates center (point.1, time)) ∈
        (chartAt SurfacePoint center).target := by
    change (chartAt SurfacePoint center) point.1 ∈ (chartAt SurfacePoint center).target
    exact (chartAt SurfacePoint center).map_source hpoint
  have hmap : Continuous (fun time : Set.Icc left right =>
      (parameter, compactCoordinates center (point.1, time))) :=
    continuous_const.prodMk (BoundaryModel.split.continuous.comp
      (show Continuous (fun t : Set.Icc left right => ((chartAt SurfacePoint center) point.1,t.val))
        from continuous_const.prodMk continuous_subtype_val))
  have hsecond : Continuous second := by
    apply continuous_iff_continuousAt.mpr
    intro time
    have h := familyCoordinateConstraints_continuousAt surface data center lapse coefficient
      normalCorrection factor field hlapse hcoefficient hnormal hfactor hfield hpositive (point := (parameter,compactCoordinates center (point.1,time))) (hcoordinate time)
    have h₁ := h.1.comp_of_eq (hmap.continuousAt (x := time)) rfl
    have h₂ := h.2.comp_of_eq (hmap.continuousAt (x := time)) rfl
    have h₃ := h₁.prodMk h₂
    dsimp only [Function.comp_def] at h₃
    exact h₃
  let interiorTimes : Set (Set.Icc left right) := {time | left < time.val ∧ time.val < right}
  have hclosure : point.2 ∈ closure interiorTimes := by
    rw [closure_subtype]
    have himage : (Subtype.val : Set.Icc left right → ℝ) '' interiorTimes = Ioo left right := by
      ext time
      constructor
      · rintro ⟨value, hvalue, rfl⟩
        exact hvalue
      · intro htime
        exact ⟨⟨time, ⟨htime.1.le, htime.2.le⟩⟩, htime, rfl⟩
    rw [himage, closure_Ioo hinterval.out.ne]
    exact point.2.property
  have hsubset : interiorTimes ⊆ {time | first time = second time} := by
    intro time htime
    let chart := interiorChart (left := left) (right := right) center
    have hsource : (point.1, time) ∈ chart.chart.source := by
      rw [interiorChart_source]
      exact ⟨hpoint, htime.1, htime.2⟩
    have h := compact_constraint_densities surface data lapse (factor parameter) coefficient normalCorrection field
      hlapse (factorFamilySlice_smooth factor hfactor parameter) hcoefficient hnormal hfield hpositive
      center (coordinate := compactCoordinates center (point.1, time))
      (hcoordinate time) htime.1 htime.2
    have hinverse : chart.chart.symm (compactCoordinates center (point.1, time)) = (point.1, time) := by
      rw [compactCoordinates_eq_interiorChart]
      exact chart.chart.left_inv hsource
    have henergy := h.2.1
    have hmomentum := h.2.2.2.1
    change actual.intrinsicEnergyDensity (chart.chart.symm (compactCoordinates center (point.1, time))) =
      energyDensity (familyMetricCoordinates surface data center lapse factor parameter)
        (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field parameter)
        (compactCoordinates center (point.1, time)) at henergy
    change actual.intrinsicMomentumNormSq (chart.chart.symm (compactCoordinates center (point.1, time))) =
      momentumNormSq (familyMetricCoordinates surface data center lapse factor parameter)
        (familyTensorCoordinates surface data center lapse coefficient normalCorrection factor field parameter)
        (compactCoordinates center (point.1, time)) at hmomentum
    rw [hinverse] at henergy hmomentum
    exact Prod.ext henergy hmomentum
  have hfinal := closure_minimal hsubset (isClosed_eq hfirst hsecond) hclosure
  exact ⟨congrArg Prod.fst hfinal, congrArg Prod.snd hfinal⟩

theorem factorFamily_constraints_continuous :
    Continuous (fun pair : ℝ × (S × Set.Icc left right) =>
      (factorFamilyInitialData surface data lapse coefficient normalCorrection factor field hlapse
        hcoefficient hnormal hfactor hfield hpositive pair.1).intrinsicEnergyDensity pair.2) ∧
      Continuous (fun pair : ℝ × (S × Set.Icc left right) =>
        (factorFamilyInitialData surface data lapse coefficient normalCorrection factor field hlapse
          hcoefficient hnormal hfactor hfield hpositive pair.1).intrinsicMomentumNormSq pair.2) := by
  have hpair : ∀ pair : ℝ × (S × Set.Icc left right),
      ContinuousAt (fun other : ℝ × (S × Set.Icc left right) =>
        ((factorFamilyInitialData surface data lapse coefficient normalCorrection factor field hlapse
            hcoefficient hnormal hfactor hfield hpositive other.1).intrinsicEnergyDensity other.2,
          (factorFamilyInitialData surface data lapse coefficient normalCorrection factor field hlapse
            hcoefficient hnormal hfactor hfield hpositive other.1).intrinsicMomentumNormSq other.2)) pair := by
    intro pair
    let center := pair.2.1
    have hpoint : pair.2.1 ∈ (chartAt SurfacePoint center).source := mem_chart_source SurfacePoint center
    have hcoordinate : BoundaryModel.projection (compactCoordinates center pair.2) ∈
        (chartAt SurfacePoint center).target := by
      change (chartAt SurfacePoint center) pair.2.1 ∈ (chartAt SurfacePoint center).target
      exact (chartAt SurfacePoint center).map_source hpoint
    have h := familyCoordinateConstraints_continuousAt surface data center lapse coefficient normalCorrection
      factor field hlapse hcoefficient hnormal hfactor hfield hpositive (point := (pair.1,compactCoordinates center pair.2)) hcoordinate
    have hmap : ContinuousAt (fun other : ℝ × (S × Set.Icc left right) =>
        (other.1, compactCoordinates center other.2)) pair :=
      continuousAt_fst.prodMk ((compactCoordinates_continuousAt center hpoint).comp continuousAt_snd)
    apply ((h.1.prodMk h.2).comp_of_eq hmap rfl).congr_of_eventuallyEq
    have hneighborhood : ∀ᶠ other : ℝ × (S × Set.Icc left right) in 𝓝 pair,
        other.2.1 ∈ (chartAt SurfacePoint center).source :=
      ((chartAt SurfacePoint center).open_source.preimage (continuous_fst.comp continuous_snd)).mem_nhds hpoint
    filter_upwards [hneighborhood] with other hother
    have hequality := factorFamily_constraint_coordinate_identity surface data lapse coefficient
      normalCorrection factor field hlapse hcoefficient hnormal hfactor hfield hpositive
      center other.1 other.2 hother
    exact Prod.ext hequality.1 hequality.2
  exact ⟨continuous_iff_continuousAt.mpr (fun pair => (hpair pair).fst),
    continuous_iff_continuousAt.mpr (fun pair => (hpair pair).snd)⟩

end

end JSPPenrose.ProductCollar
