module

public import JSPPenrose.ManifoldMixedGenerators
public import JSPPenrose.ScalarInteriorH2
public import EllipticPdes.Regularity.Local.WeakSolution

/-!
An actual smooth generator localized in an interior chart defines a
compactly supported Euclidean Sobolev graph. The function is extended by
zero outside the chart target. Compact containment of the cutoff support
proves smoothness across the edge of that target and gives a support set
independent of the generator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def zeroExtendedScalar (chart : SmoothCoordinateChart M) (function : M → ℝ) :
    SpatialPoint → ℝ :=
  chart.chart.target.indicator (function ∘ chart.chart.symm)

theorem zeroExtendedScalar_eq_on_target
    (chart : SmoothCoordinateChart M) (function : M → ℝ) :
    EqOn (zeroExtendedScalar chart function) (function ∘ chart.chart.symm)
      chart.chart.target := by
  intro point hpoint
  exact indicator_of_mem hpoint _

theorem zeroExtendedScalar_eventuallyEq
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    zeroExtendedScalar chart function =ᶠ[𝓝 point] function ∘ chart.chart.symm := by
  filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
  exact zeroExtendedScalar_eq_on_target chart function hother

theorem zeroExtendedScalar_chart_apply
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    {point : M} (hpoint : point ∈ chart.chart.source) :
    zeroExtendedScalar chart function (chart.chart point) = function point := by
  rw [zeroExtendedScalar_eq_on_target chart function (chart.chart.map_source hpoint)]
  simp only [Function.comp_apply, chart.chart.left_inv hpoint]

theorem zeroExtendedScalar_support_subset
    (chart : SmoothCoordinateChart M) (function : M → ℝ) :
    Function.support (zeroExtendedScalar chart function) ⊆
      chart.chart '' tsupport function := by
  intro point hpoint
  by_cases htarget : point ∈ chart.chart.target
  · refine ⟨chart.chart.symm point, ?_, chart.chart.right_inv htarget⟩
    apply subset_tsupport function
    intro hzero
    apply hpoint
    rw [zeroExtendedScalar_eq_on_target chart function htarget]
    exact hzero
  · exact False.elim (hpoint (indicator_of_notMem htarget _))

theorem zeroExtendedScalar_tsupport_subset
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ chart.chart.source) :
    tsupport (zeroExtendedScalar chart function) ⊆ chart.chart '' tsupport function := by
  apply closure_minimal (zeroExtendedScalar_support_subset chart function)
  exact (hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hsource)).isClosed

theorem zeroExtendedScalar_hasCompactSupport
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ chart.chart.source) :
    HasCompactSupport (zeroExtendedScalar chart function) := by
  exact HasCompactSupport.of_support_subset_isCompact
    (hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hsource))
    (zeroExtendedScalar_support_subset chart function)

theorem zeroExtendedScalar_contDiff
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ chart.chart.source) :
    ContDiff ℝ ∞ (zeroExtendedScalar chart function) := by
  have hcoordinate : ContDiffOn ℝ ∞ (function ∘ chart.chart.symm) chart.chart.target :=
    (hsmooth.comp_contMDiffOn chart.inverse_smooth).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro point
  by_cases htarget : point ∈ chart.chart.target
  · exact (hcoordinate.contDiffAt (chart.chart.open_target.mem_nhds htarget)).congr_of_eventuallyEq
      (zeroExtendedScalar_eventuallyEq chart function htarget)
  · have houtside : point ∉ tsupport (zeroExtendedScalar chart function) := by
      intro hsupport
      obtain ⟨preimage, hpreimage, rfl⟩ :=
        zeroExtendedScalar_tsupport_subset chart function hcompact hsource hsupport
      exact htarget (chart.chart.map_source (hsource hpreimage))
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (0 : SpatialPoint → ℝ) point).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp houtside)

theorem zeroExtendedScalar_isTestFn
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hcompact : HasCompactSupport function)
    (hsource : tsupport function ⊆ chart.chart.source) :
    IsTestFn (univ : Set SpatialPoint) (zeroExtendedScalar chart function) :=
  ⟨zeroExtendedScalar_contDiff chart function hsmooth hcompact hsource,
    zeroExtendedScalar_hasCompactSupport chart function hcompact hsource, subset_univ _⟩

theorem zeroExtendedScalar_partialD_on_target
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    (direction : SpatialIndex) {point : SpatialPoint}
    (hpoint : point ∈ chart.chart.target) :
    partialD direction (zeroExtendedScalar chart function) point =
      partialD direction (function ∘ chart.chart.symm) point := by
  unfold partialD
  rw [(zeroExtendedScalar_eventuallyEq chart function hpoint).fderiv_eq]

theorem zeroExtendedScalar_fderiv_on_target
    (chart : SmoothCoordinateChart M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    fderiv ℝ (zeroExtendedScalar chart function) point =
      fderiv ℝ (function ∘ chart.chart.symm) point :=
  (zeroExtendedScalar_eventuallyEq chart function hpoint).fderiv_eq

theorem zeroExtendedScalar_add
    (chart : SmoothCoordinateChart M) (first second : M → ℝ) :
    zeroExtendedScalar chart (first + second) =
      zeroExtendedScalar chart first + zeroExtendedScalar chart second := by
  funext point
  by_cases hpoint : point ∈ chart.chart.target
  · simp only [zeroExtendedScalar, indicator_of_mem hpoint, Function.comp_apply,
      Pi.add_apply]
  · simp only [zeroExtendedScalar, indicator_of_notMem hpoint, Pi.add_apply, zero_add]

theorem zeroExtendedScalar_smul
    (chart : SmoothCoordinateChart M) (scalar : ℝ) (function : M → ℝ) :
    zeroExtendedScalar chart (scalar • function) =
      scalar • zeroExtendedScalar chart function := by
  funext point
  by_cases hpoint : point ∈ chart.chart.target
  · simp only [zeroExtendedScalar, indicator_of_mem hpoint, Function.comp_apply,
      Pi.smul_apply]
  · simp only [zeroExtendedScalar, indicator_of_notMem hpoint, Pi.smul_apply, smul_zero]

private theorem testGraph_congr_function
    {first second : SpatialPoint → ℝ}
    (hfirst : IsTestFn (univ : Set SpatialPoint) first)
    (hsecond : IsTestFn (univ : Set SpatialPoint) second)
    (hequal : first = second) : hfirst.testGraph = hsecond.testGraph := by
  cases hequal
  rfl

variable {domain : Set M}

def localizedScalar (cutoff : M → ℝ) (function : smoothGenerators domain) : M → ℝ :=
  fun point => cutoff point * (function : M → ℝ) point

theorem localizedScalar_contMDiff (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (localizedScalar cutoff function) :=
  hcutoff.mul function.property.1

theorem localizedScalar_tsupport (cutoff : M → ℝ)
    (function : smoothGenerators domain) :
    tsupport (localizedScalar cutoff function) ⊆ tsupport cutoff :=
  tsupport_mul_subset_left

theorem localizedScalar_hasCompactSupport (cutoff : M → ℝ)
    (hcompact : HasCompactSupport cutoff) (function : smoothGenerators domain) :
    HasCompactSupport (localizedScalar cutoff function) :=
  hcompact.of_isClosed_subset (isClosed_tsupport _) (localizedScalar_tsupport cutoff function)

theorem localizedScalar_add (cutoff : M → ℝ) (first second : smoothGenerators domain) :
    localizedScalar cutoff (first + second) =
      localizedScalar cutoff first + localizedScalar cutoff second := by
  funext point
  change cutoff point * ((first : M → ℝ) point + (second : M → ℝ) point) = _
  exact mul_add _ _ _

theorem localizedScalar_smul (cutoff : M → ℝ) (scalar : ℝ)
    (function : smoothGenerators domain) :
    localizedScalar cutoff (scalar • function) = scalar • localizedScalar cutoff function := by
  funext point
  change cutoff point * (scalar * (function : M → ℝ) point) =
    scalar * (cutoff point * (function : M → ℝ) point)
  ring

theorem localizedCoordinate_isTestFn
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (function : smoothGenerators domain) :
    IsTestFn (univ : Set SpatialPoint)
      (zeroExtendedScalar chart (localizedScalar cutoff function)) :=
  zeroExtendedScalar_isTestFn chart (localizedScalar cutoff function)
    (localizedScalar_contMDiff cutoff hcutoff function)
    (localizedScalar_hasCompactSupport cutoff hcompact function)
    ((localizedScalar_tsupport cutoff function).trans hsource)

def interiorGeneratorGraph
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source) :
    smoothGenerators domain →ₗ[ℝ] H1amb (univ : Set SpatialPoint) where
  toFun function :=
    (localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function).testGraph
  map_add' first second := by
    let hfirst := localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource first
    let hsecond := localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource second
    apply (testGraph_congr_function
      (localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource (first + second))
      (hfirst.add hsecond) ?_).trans (hfirst.testGraph_add hsecond).symm
    rw [localizedScalar_add, zeroExtendedScalar_add]
  map_smul' scalar function := by
    let hfunction := localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function
    apply (testGraph_congr_function
      (localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource (scalar • function))
      (hfunction.const_smul scalar) ?_).trans (hfunction.testGraph_const_smul scalar).symm
    rw [localizedScalar_smul, zeroExtendedScalar_smul]

theorem interiorGeneratorGraph_mem_W12
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (function : smoothGenerators domain) :
    interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function ∈
      W12 (univ : Set SpatialPoint) :=
  testGraph_mem_W12 (localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function)

theorem interiorGeneratorGraph_value_ae
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (function : smoothGenerators domain) :
    (interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SpatialPoint)]
        zeroExtendedScalar chart (localizedScalar cutoff function) := by
  change ((localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function).testGraph 0 :
    SpatialPoint → ℝ) =ᵐ[volume.restrict (univ : Set SpatialPoint)] _
  simpa only [IsTestFn.testGraph_zero] using
    (localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function).coeFn_testCls

theorem interiorGeneratorGraph_partial_ae
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (function : smoothGenerators domain) (direction : SpatialIndex) :
    (interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function direction.succ :
      SpatialPoint → ℝ) =ᵐ[volume.restrict (univ : Set SpatialPoint)]
        partialD direction (zeroExtendedScalar chart (localizedScalar cutoff function)) := by
  change ((localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function).testGraph
    direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (univ : Set SpatialPoint)] _
  simpa only [IsTestFn.testGraph_succ] using
    (localizedCoordinate_isTestFn chart cutoff hcutoff hcompact hsource function).coeFn_partialCls direction

theorem interiorGeneratorGraph_hasWeakGradOn
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (function : smoothGenerators domain) :
    HasWeakGradOn (univ : Set SpatialPoint)
      (interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function 0)
      (fun direction => interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function
        direction.succ) :=
  EllipticPdes.Extension.hasWeakGradOn_of_mem_W12
    (interiorGeneratorGraph_mem_W12 chart cutoff hcutoff hcompact hsource function)

theorem interiorGeneratorGraph_fixed_support
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ function : smoothGenerators domain,
      ∀ᵐ point ∂volume, point ∉ closedBall (0 : SpatialPoint) radius →
        (interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function 0 :
          SpatialPoint → ℝ) point = 0 := by
  have hbounded :=
    (hcompact.image_of_continuousOn (chart.chart.continuousOn.mono hsource)).isBounded
  obtain ⟨radius, hradius, hsubset⟩ :=
    hbounded.subset_closedBall_lt 0 (0 : SpatialPoint)
  refine ⟨radius, hradius, ?_⟩
  intro function
  have hae := interiorGeneratorGraph_value_ae chart cutoff hcutoff hcompact hsource function
  have haeVolume :
      (interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function 0 :
        SpatialPoint → ℝ) =ᵐ[volume] zeroExtendedScalar chart (localizedScalar cutoff function) := by
    simpa only [Measure.restrict_univ] using hae
  filter_upwards [haeVolume] with point hpoint houtside
  rw [hpoint]
  apply image_eq_zero_of_notMem_tsupport
  intro hsupport
  apply houtside
  apply hsubset
  obtain ⟨preimage, hpreimage, rfl⟩ := zeroExtendedScalar_tsupport_subset chart
    (localizedScalar cutoff function) (localizedScalar_hasCompactSupport cutoff hcompact function)
    ((localizedScalar_tsupport cutoff function).trans hsource) hsupport
  exact mem_image_of_mem _ (localizedScalar_tsupport cutoff function hpreimage)

theorem interiorGeneratorGraph_norm_sq
    (chart : SmoothCoordinateChart M) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcompact : HasCompactSupport cutoff)
    (hsource : tsupport cutoff ⊆ chart.chart.source)
    (function : smoothGenerators domain) :
    ‖interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function‖ ^ 2 =
      (∫ point, zeroExtendedScalar chart (localizedScalar cutoff function) point ^ 2) +
        ∑ direction : SpatialIndex,
          ∫ point, partialD direction
            (zeroExtendedScalar chart (localizedScalar cutoff function)) point ^ 2 := by
  let graph := interiorGeneratorGraph chart cutoff hcutoff hcompact hsource function
  let coordinate := zeroExtendedScalar chart (localizedScalar cutoff function)
  have hvalue : ‖graph 0‖ ^ 2 = ∫ point, coordinate point ^ 2 := by
    rw [MeasureTheory.L2.norm_sq_eq_integral_sq]
    have hequal : (∫ point, (graph 0 : SpatialPoint → ℝ) point ^ 2
        ∂volume.restrict (univ : Set SpatialPoint)) =
        ∫ point, coordinate point ^ 2 ∂volume.restrict (univ : Set SpatialPoint) := by
      apply integral_congr_ae
      filter_upwards [interiorGeneratorGraph_value_ae chart cutoff hcutoff hcompact hsource function]
        with point hpoint
      exact congrArg (fun value : ℝ => value ^ 2) hpoint
    simpa only [Measure.restrict_univ] using hequal
  have hpartial (direction : SpatialIndex) :
      ‖graph direction.succ‖ ^ 2 = ∫ point, partialD direction coordinate point ^ 2 := by
    rw [MeasureTheory.L2.norm_sq_eq_integral_sq]
    have hequal : (∫ point, (graph direction.succ : SpatialPoint → ℝ) point ^ 2
        ∂volume.restrict (univ : Set SpatialPoint)) =
        ∫ point, partialD direction coordinate point ^ 2
          ∂volume.restrict (univ : Set SpatialPoint) := by
      apply integral_congr_ae
      filter_upwards [interiorGeneratorGraph_partial_ae chart cutoff hcutoff hcompact hsource
        function direction] with point hpoint
      exact congrArg (fun value : ℝ => value ^ 2) hpoint
    simpa only [Measure.restrict_univ] using hequal
  change ‖graph‖ ^ 2 = _
  rw [H1amb.norm_sq_eq]
  change ‖graph 0‖ ^ 2 + ∑ direction : SpatialIndex, ‖graph direction.succ‖ ^ 2 = _
  rw [hvalue]
  congr 1
  exact Finset.sum_congr rfl (fun direction _ => hpartial direction)

def interiorPartitionComponent
    {compact : Set M} {index : Type*}
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (i : index) (patch : InteriorScalarPatch M)
    (hsubordinate : tsupport (partition i) ⊆ patch.coordinates.domain)
    (hcompact : HasCompactSupport (partition i)) :
    smoothGenerators domain →ₗ[ℝ] H1amb (univ : Set SpatialPoint) :=
  interiorGeneratorGraph (interiorSmoothCoordinateChart patch.center) (partition i)
    (partition i).contMDiff hcompact (hsubordinate.trans inter_subset_left)

theorem interiorPartitionComponent_mem_W12
    {compact : Set M} {index : Type*}
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (i : index) (patch : InteriorScalarPatch M)
    (hsubordinate : tsupport (partition i) ⊆ patch.coordinates.domain)
    (hcompact : HasCompactSupport (partition i)) (function : smoothGenerators domain) :
    interiorPartitionComponent partition i patch hsubordinate hcompact function ∈
      W12 (univ : Set SpatialPoint) :=
  interiorGeneratorGraph_mem_W12 (interiorSmoothCoordinateChart patch.center) (partition i)
    (partition i).contMDiff hcompact (hsubordinate.trans inter_subset_left) function

end

end JSPPenrose.ManifoldMixedGraph
