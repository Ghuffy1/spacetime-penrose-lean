module

public import JSPPenrose.LocalSmoothInverse
public import JSPPenrose.InteriorEllipticChart
public import JSPPenrose.InteriorSurfaceCorrespondence
public import JSPPenrose.BoundaryModel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A compact regular zero level lying in the manifold interior is an actual
closed smooth surface. The atlas is constructed from local inverse
function charts, and its inclusion has an injective tangent differential.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.RegularLevelSurface

noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped BigOperators Classical ContDiff Manifold Topology

private theorem exists_basis_value_ne_zero (linear : SpatialPoint →L[ℝ] ℝ)
    (hlinear : linear ≠ 0) : ∃ index : SpatialIndex, linear (spatialDirection index) ≠ 0 := by
  by_contra hnone
  have hvalues : ∀ index : SpatialIndex, linear (spatialDirection index) = 0 := by
    simpa only [not_exists, not_not] using hnone
  apply hlinear
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis.ext
  intro index
  change linear ((EuclideanSpace.basisFun SpatialIndex ℝ).toBasis index) = 0
  simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    spatialDirection] using hvalues index

private theorem exists_transverse_projection (linear : SpatialPoint →L[ℝ] ℝ)
    (hlinear : linear ≠ 0) :
    ∃ projection : SpatialPoint →L[ℝ] SurfacePoint,
      (projection.prod linear).IsInvertible := by
  obtain ⟨index, hindex⟩ := exists_basis_value_ne_zero linear hlinear
  let permutation : SpatialPoint ≃L[ℝ] SpatialPoint :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : SpatialIndex) index)).toContinuousLinearEquiv
  have hbasis : permutation (spatialDirection 0) = spatialDirection index := by
    simpa only [permutation, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      spatialDirection, Equiv.swap_apply_left] using
      EuclideanSpace.piLpCongrLeft_single (𝕜 := ℝ)
        (Equiv.swap (0 : SpatialIndex) index) 0 1
  let projection := BoundaryModel.projection.comp permutation.symm.toContinuousLinearMap
  let derivative := projection.prod linear
  have hinjective : Function.Injective derivative := by
    apply (injective_iff_map_eq_zero derivative).mpr
    intro vector hzero
    have hprojection : projection vector = 0 := congrArg Prod.fst hzero
    have hvalue : linear vector = 0 := congrArg Prod.snd hzero
    have hdecomposition : permutation.symm vector =
        (permutation.symm vector 0) • spatialDirection 0 := by
      ext coordinate
      refine Fin.cases ?_ (fun j => ?_) coordinate
      · simp [spatialDirection, PiLp.single_apply]
      · have hcomponent := congrArg (fun point : SurfacePoint => point j) hprojection
        change permutation.symm vector j.succ = 0 at hcomponent
        simpa only [spatialDirection, PiLp.smul_apply, PiLp.single_apply, Fin.succ_ne_zero,
          if_false, smul_zero] using hcomponent
    have hvector : vector = (permutation.symm vector 0) • spatialDirection index := by
      calc
        vector = permutation (permutation.symm vector) := (permutation.apply_symm_apply vector).symm
        _ = permutation ((permutation.symm vector 0) • spatialDirection 0) :=
          congrArg permutation hdecomposition
        _ = (permutation.symm vector 0) • spatialDirection index := by
          rw [map_smul, hbasis]
    have hscalar : permutation.symm vector 0 = 0 := by
      rw [hvector, map_smul, smul_eq_mul] at hvalue
      exact (mul_eq_zero.mp hvalue).resolve_right hindex
    rw [hvector, hscalar, zero_smul]
  have hdimension : Module.finrank ℝ SpatialPoint = Module.finrank ℝ (SurfacePoint × ℝ) := by
    simp [SpatialPoint, SurfacePoint]
  let equivalence := derivative.toLinearMap.linearEquivOfInjective hinjective hdimension
  refine ⟨projection, equivalence.toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro vector
  change derivative.toLinearMap.linearEquivOfInjective hinjective hdimension vector =
    derivative.toLinearMap vector
  exact LinearMap.linearEquivOfInjective_apply hinjective hdimension vector

theorem exists_euclidean_level_chart (function : SpatialPoint → ℝ)
    {domain : Set SpatialPoint} (hdomain : IsOpen domain)
    (hsmooth : ContDiffOn ℝ ∞ function domain)
    {point : SpatialPoint} (hpoint : point ∈ domain)
    (hregular : fderiv ℝ function point ≠ 0) :
    ∃ chart : OpenPartialHomeomorph SpatialPoint (SurfacePoint × ℝ),
      point ∈ chart.source ∧ chart.source ⊆ domain ∧
      (∀ other, (chart other).2 = function other) ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target := by
  obtain ⟨projection, equivalence, hequivalence⟩ :=
    exists_transverse_projection (fderiv ℝ function point) hregular
  let map := fun other => (projection other, function other)
  have hmap : ContDiffOn ℝ ∞ map domain := projection.contDiff.contDiffOn.prodMk hsmooth
  have hderivative : HasFDerivAt map (equivalence : SpatialPoint →L[ℝ] SurfacePoint × ℝ) point := by
    rw [hequivalence]
    exact projection.hasFDerivAt.prodMk
      (((hsmooth point hpoint).contDiffAt (hdomain.mem_nhds hpoint)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨chart, hbase, hsubset, hformula, hforward, hbackward⟩ :=
    exists_smooth_local_inverse hdomain hmap hpoint equivalence hderivative
  refine ⟨chart, hbase, hsubset, ?_, hforward, hbackward⟩
  intro other
  exact congrArg Prod.snd (congrFun hformula other)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure LevelChart (function : M → ℝ) (point : M) where
  chart : OpenPartialHomeomorph M (SurfacePoint × ℝ)
  mem_source : point ∈ chart.source
  chart_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞ chart.symm chart.target
  height_eq : ∀ other ∈ chart.source, (chart other).2 = function other

theorem exists_level_chart (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) {point : M}
    (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    Nonempty (LevelChart function point) := by
  let original := interiorSmoothCoordinateChart point
  have hbase : point ∈ original.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  let coordinate := original.chart point
  have hcoordinate : coordinate ∈ original.chart.target := original.chart.map_source hbase
  let coordinateFunction := function ∘ original.chart.symm
  have hcoordinateSmooth : ContDiffOn ℝ ∞ coordinateFunction original.chart.target :=
    fun other hother => (original.scalar_contDiffAt function hsmooth hother).contDiffWithinAt
  have hcoordinateRegular : fderiv ℝ coordinateFunction coordinate ≠ 0 := by
    intro hzero
    have hcomposition := mvfderiv_comp coordinate
      (hsmooth.mdifferentiable (by simp) (original.chart.symm coordinate))
      (original.chart_differentiable.mdifferentiableAt_symm hcoordinate)
    rw [mvfderiv_eq_fderiv] at hcomposition
    have hequality : fderiv ℝ coordinateFunction coordinate =
        (mvfderiv (I := 𝓡∂ 3) function point).comp (original.inverseDifferential coordinate) := by
      change fderiv ℝ coordinateFunction coordinate =
        (mvfderiv (I := 𝓡∂ 3) function point).comp
          (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) original.chart.symm coordinate)
      apply ContinuousLinearMap.ext
      intro vector
      have hvalue := congrArg (fun derivative => derivative vector) hcomposition
      change fderiv ℝ coordinateFunction coordinate vector =
        (mvfderiv (I := 𝓡∂ 3) function (original.chart.symm coordinate))
          (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) original.chart.symm coordinate vector) at hvalue
      have hbaseInverse : original.chart.symm coordinate = point := original.chart.left_inv hbase
      rw [hbaseInverse] at hvalue
      exact hvalue
    apply hregular
    ext vector
    have hvanish := congrArg (fun derivative =>
      derivative (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) original.chart point vector))
      (hequality.symm.trans hzero)
    have hinverse := congrArg (fun derivative => derivative vector)
      (original.chart_differentiable.symm_comp_deriv hbase)
    change original.inverseDifferential coordinate
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) original.chart point vector) = vector at hinverse
    change mvfderiv (I := 𝓡∂ 3) function point
      (original.inverseDifferential coordinate
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) original.chart point vector)) = 0 at hvanish
    rwa [hinverse] at hvanish
  obtain ⟨localChart, hlocalBase, hlocalSubset, hheight, hforward, hbackward⟩ :=
    exists_euclidean_level_chart coordinateFunction original.chart.open_target
      hcoordinateSmooth hcoordinate hcoordinateRegular
  let combined := original.chart.trans localChart
  refine ⟨{
    chart := combined
    mem_source := ⟨hbase, hlocalBase⟩
    chart_smooth := hforward.contMDiffOn.comp
      (original.chart_smooth.mono inter_subset_left) inter_subset_right
    inverse_smooth := original.inverse_smooth.comp
      (hbackward.contMDiffOn.mono inter_subset_left) inter_subset_right
    height_eq := ?_
  }⟩
  intro other hother
  change (localChart (original.chart other)).2 = function other
  rw [hheight]
  exact congrArg function (original.chart.left_inv hother.1)

abbrev ZeroLevel (function : M → ℝ) := {point : M // function point = 0}

variable (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : ∀ point, function point = 0 → (𝓡∂ 3).IsInteriorPoint point)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

def levelChart (point : ZeroLevel function) : LevelChart function point.val :=
  Classical.choice (exists_level_chart function hsmooth (hinterior point.val point.property)
    (hregular point.val point.property))

def surfaceChartInverse (center : ZeroLevel function) (coordinate : SurfacePoint) : ZeroLevel function :=
  if hzero : function ((levelChart function hsmooth hinterior hregular center).chart.symm (coordinate, 0)) = 0 then
    ⟨(levelChart function hsmooth hinterior hregular center).chart.symm (coordinate, 0), hzero⟩
  else center

theorem surfaceChartInverse_val (center : ZeroLevel function) {coordinate : SurfacePoint}
    (hcoordinate : (coordinate, (0 : ℝ)) ∈
      (levelChart function hsmooth hinterior hregular center).chart.target) :
    (surfaceChartInverse function hsmooth hinterior hregular center coordinate).val =
      (levelChart function hsmooth hinterior hregular center).chart.symm (coordinate, 0) := by
  let localChart := levelChart function hsmooth hinterior hregular center
  have hzero : function (localChart.chart.symm (coordinate, 0)) = 0 := by
    rw [← localChart.height_eq _ (localChart.chart.map_target hcoordinate), localChart.chart.right_inv hcoordinate]
  unfold surfaceChartInverse
  split
  · rfl
  · rename_i hnot
    exact (hnot hzero).elim

def surfaceChart (center : ZeroLevel function) : OpenPartialHomeomorph (ZeroLevel function) SurfacePoint where
  toFun point := ((levelChart function hsmooth hinterior hregular center).chart point.val).1
  invFun := surfaceChartInverse function hsmooth hinterior hregular center
  source := {point | point.val ∈ (levelChart function hsmooth hinterior hregular center).chart.source}
  target := {coordinate | (coordinate, (0 : ℝ)) ∈
    (levelChart function hsmooth hinterior hregular center).chart.target}
  map_source' point hpoint := by
    let localChart := levelChart function hsmooth hinterior hregular center
    have hheight : (localChart.chart point.val).2 = 0 :=
      (localChart.height_eq point.val hpoint).trans point.property
    have hequality : ((localChart.chart point.val).1, (0 : ℝ)) = localChart.chart point.val := by
      exact Prod.ext rfl hheight.symm
    change ((localChart.chart point.val).1, (0 : ℝ)) ∈ localChart.chart.target
    rw [hequality]
    exact localChart.chart.map_source hpoint
  map_target' coordinate hcoordinate := by
    change (surfaceChartInverse function hsmooth hinterior hregular center coordinate).val ∈
      (levelChart function hsmooth hinterior hregular center).chart.source
    rw [surfaceChartInverse_val function hsmooth hinterior hregular center hcoordinate]
    exact (levelChart function hsmooth hinterior hregular center).chart.map_target hcoordinate
  left_inv' point hpoint := by
    let localChart := levelChart function hsmooth hinterior hregular center
    have hheight : (localChart.chart point.val).2 = 0 :=
      (localChart.height_eq point.val hpoint).trans point.property
    have hequality : ((localChart.chart point.val).1, (0 : ℝ)) = localChart.chart point.val :=
      Prod.ext rfl hheight.symm
    apply Subtype.ext
    rw [surfaceChartInverse_val function hsmooth hinterior hregular center
      (hequality.symm ▸ localChart.chart.map_source hpoint), hequality, localChart.chart.left_inv hpoint]
  right_inv' coordinate hcoordinate := by
    change ((levelChart function hsmooth hinterior hregular center).chart
      (surfaceChartInverse function hsmooth hinterior hregular center coordinate).val).1 = coordinate
    rw [surfaceChartInverse_val function hsmooth hinterior hregular center hcoordinate,
      (levelChart function hsmooth hinterior hregular center).chart.right_inv hcoordinate]
  open_source := (levelChart function hsmooth hinterior hregular center).chart.open_source.preimage
    continuous_subtype_val
  open_target := (levelChart function hsmooth hinterior hregular center).chart.open_target.preimage
    (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    (((levelChart function hsmooth hinterior hregular center).chart.continuousOn.comp
      continuous_subtype_val.continuousOn (fun _ hpoint => hpoint)).fst)
  continuousOn_invFun := by
    let domain : Set SurfacePoint := {coordinate | (coordinate, (0 : ℝ)) ∈
      (levelChart function hsmooth hinterior hregular center).chart.target}
    have hcontinuous : ContinuousOn
        (fun coordinate : SurfacePoint =>
          (levelChart function hsmooth hinterior hregular center).chart.symm (coordinate, 0)) domain :=
      (levelChart function hsmooth hinterior hregular center).chart.continuousOn_invFun.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hpoint => hpoint)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_induced_rng.mpr
    have hrestricted := continuousOn_iff_continuous_domRestrict.mp hcontinuous
    convert hrestricted using 1
    funext point
    exact surfaceChartInverse_val function hsmooth hinterior hregular center point.property

@[instance_reducible]
def chartedSpace : ChartedSpace SurfacePoint (ZeroLevel function) where
  atlas := Set.range (surfaceChart function hsmooth hinterior hregular)
  chartAt := surfaceChart function hsmooth hinterior hregular
  mem_chart_source point := by
    change point.val ∈ (levelChart function hsmooth hinterior hregular point).chart.source
    exact (levelChart function hsmooth hinterior hregular point).mem_source
  chart_mem_atlas point := ⟨point, rfl⟩

theorem transition_smooth (first second : ZeroLevel function) :
    ContDiffOn ℝ ∞ (surfaceChart function hsmooth hinterior hregular second ∘
      (surfaceChart function hsmooth hinterior hregular first).symm)
      ((surfaceChart function hsmooth hinterior hregular first).target ∩
        (surfaceChart function hsmooth hinterior hregular first).symm ⁻¹'
          (surfaceChart function hsmooth hinterior hregular second).source) := by
  let firstChart := levelChart function hsmooth hinterior hregular first
  let secondChart := levelChart function hsmooth hinterior hregular second
  let domain := (surfaceChart function hsmooth hinterior hregular first).target ∩
    (surfaceChart function hsmooth hinterior hregular first).symm ⁻¹'
      (surfaceChart function hsmooth hinterior hregular second).source
  have hinput : ContMDiffOn (𝓡 2) (𝓡∂ 3) ∞
      (fun coordinate : SurfacePoint => firstChart.chart.symm (coordinate, 0)) domain := by
    apply firstChart.inverse_smooth.comp
      (contMDiff_id.prodMk_space contMDiff_const).contMDiffOn
    intro coordinate hcoordinate
    change (coordinate, (0 : ℝ)) ∈ firstChart.chart.target
    exact hcoordinate.1
  have houtput : ContMDiffOn (𝓡 2) 𝓘(ℝ, SurfacePoint × ℝ) ∞
      (fun coordinate : SurfacePoint => secondChart.chart (firstChart.chart.symm (coordinate, 0))) domain := by
    apply secondChart.chart_smooth.comp hinput
    intro coordinate hcoordinate
    have h := hcoordinate.2
    change (surfaceChartInverse function hsmooth hinterior hregular first coordinate).val ∈
      secondChart.chart.source at h
    rwa [surfaceChartInverse_val function hsmooth hinterior hregular first hcoordinate.1] at h
  have hfirst := (ContinuousLinearMap.fst ℝ SurfacePoint ℝ).contMDiff.comp_contMDiffOn houtput
  apply hfirst.contDiffOn.congr
  intro coordinate hcoordinate
  change (secondChart.chart
    (surfaceChartInverse function hsmooth hinterior hregular first coordinate).val).1 =
      (secondChart.chart (firstChart.chart.symm (coordinate, 0))).1
  rw [surfaceChartInverse_val function hsmooth hinterior hregular first hcoordinate.1]

theorem isManifold :
    letI := chartedSpace function hsmooth hinterior hregular
    IsManifold (𝓡 2) ∞ (ZeroLevel function) := by
  letI := chartedSpace function hsmooth hinterior hregular
  apply isManifold_of_contDiffOn (𝓡 2) ∞ (ZeroLevel function)
  intro first second hfirst hsecond
  change first ∈ Set.range (surfaceChart function hsmooth hinterior hregular) at hfirst
  change second ∈ Set.range (surfaceChart function hsmooth hinterior hregular) at hsecond
  obtain ⟨firstPoint, rfl⟩ := hfirst
  obtain ⟨secondPoint, rfl⟩ := hsecond
  simpa only [mfld_simps] using transition_smooth function hsmooth hinterior hregular firstPoint secondPoint

theorem inclusion_smooth :
    letI := chartedSpace function hsmooth hinterior hregular
    ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : ZeroLevel function → M) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro center
  let localChart := levelChart function hsmooth hinterior hregular center
  have hbase : center ∈ (surfaceChart function hsmooth hinterior hregular center).source := by
    change center.val ∈ localChart.chart.source
    exact localChart.mem_source
  have htarget : (((surfaceChart function hsmooth hinterior hregular center) center), (0 : ℝ)) ∈
      localChart.chart.target :=
    (surfaceChart function hsmooth hinterior hregular center).map_source hbase
  have hsource : ContMDiffAt (𝓡 2) (𝓡 2) ∞
      (surfaceChart function hsmooth hinterior hregular center) center :=
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := center)).contMDiffAt
      ((surfaceChart function hsmooth hinterior hregular center).open_source.mem_nhds hbase)
  have hinverse := (localChart.inverse_smooth _ htarget).contMDiffAt
    (localChart.chart.open_target.mem_nhds htarget)
  have hcomposition := hinverse.comp center (hsource.prodMk_space contMDiffAt_const)
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [(surfaceChart function hsmooth hinterior hregular center).open_source.mem_nhds hbase]
    with point hpoint
  have hheight : (localChart.chart point.val).2 = 0 :=
    (localChart.height_eq point.val hpoint).trans point.property
  change point.val = localChart.chart.symm ((localChart.chart point.val).1, 0)
  rw [show ((localChart.chart point.val).1, (0 : ℝ)) = localChart.chart point.val from
    Prod.ext rfl hheight.symm, localChart.chart.left_inv hpoint]

theorem inclusion_differential_injective :
    letI := chartedSpace function hsmooth hinterior hregular
    ∀ point : ZeroLevel function,
      Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ZeroLevel function → M) point) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let localChart := levelChart function hsmooth hinterior hregular point
  have hpoint : point ∈ (surfaceChart function hsmooth hinterior hregular point).source := by
    change point.val ∈ localChart.chart.source
    exact localChart.mem_source
  have hleft : MDifferentiableAt (𝓡∂ 3) (𝓡 2)
      (fun other => (localChart.chart other).1) point.val :=
    ((ContinuousLinearMap.fst ℝ SurfacePoint ℝ).contMDiffAt.comp point.val
      ((localChart.chart_smooth point.val localChart.mem_source).contMDiffAt
        (localChart.chart.open_source.mem_nhds localChart.mem_source))).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp point hleft
    ((inclusion_smooth function hsmooth hinterior hregular).mdifferentiable (by simp) point)
  have hchartInjective := (mdifferentiable_chart (I := 𝓡 2) point).mfderiv_injective hpoint
  intro first second hequal
  apply hchartInjective
  change mfderiv (𝓡 2) (𝓡 2) (surfaceChart function hsmooth hinterior hregular point) point first =
    mfderiv (𝓡 2) (𝓡 2) (surfaceChart function hsmooth hinterior hregular point) point second
  change mfderiv (𝓡 2) (𝓡 2) (surfaceChart function hsmooth hinterior hregular point) point = _ at hchain
  rw [hchain]
  exact congrArg (mfderiv (𝓡∂ 3) (𝓡 2) (fun other => (localChart.chart other).1) point.val) hequal

def smoothSurface (hcompact : IsCompact {point : M | function point = 0}) : SmoothClosedSurface M := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  exact {
    carrier := {point | function point = 0}
    inclusion_smooth := inclusion_smooth function hsmooth hinterior hregular
    differential_injective := inclusion_differential_injective function hsmooth hinterior hregular
    isCompact := hcompact
  }

def closedSurface (hcompact : IsCompact {point : M | function point = 0}) : ClosedSurface M :=
  (smoothSurface function hsmooth hinterior hregular hcompact).toClosedSurface
    (Set.disjoint_left.mpr (fun point hboundary hzero =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mp (hinterior point hzero) hboundary))

theorem closedSurface_carrier (hcompact : IsCompact {point : M | function point = 0}) :
    (closedSurface function hsmooth hinterior hregular hcompact).carrier =
      {point | function point = 0} := rfl

end

end JSPPenrose.RegularLevelSurface
