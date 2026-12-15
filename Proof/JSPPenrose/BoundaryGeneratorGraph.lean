module

public import JSPPenrose.InteriorGeneratorGraph
public import JSPPenrose.BoundaryScalarH2
public import JSPPenrose.WeakH1EvenExtension

/-!
An actual smooth manifold generator in a sheared boundary chart gives a
full-space weak H1 graph by even reflection and a fixed radial cutoff.
The physical boundary values are allowed to be nonzero. The weak
derivative is the reflected gradient with the cutoff product rule.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {domain : Set M} {data : SmoothInitialData M}

private theorem memLp_mul_cutoff_global
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    {cutoff function : SpatialPoint → ℝ}
    (hcutoff : Continuous cutoff) (hcompact : HasCompactSupport cutoff)
    (hsupport : tsupport cutoff ⊆ region)
    (hfunction : MemLp function 2 (volume.restrict region)) :
    MemLp (fun point => cutoff point * function point) 2 volume := by
  have hindicator : MemLp (region.indicator function) 2 volume :=
    (memLp_indicator_iff_restrict hregion.nullMeasurableSet).mpr hfunction
  have hproduct : MemLp (fun point => cutoff point * region.indicator function point) 2 volume :=
    (hcutoff.memLp_top_of_hasCompactSupport hcompact volume).mul hindicator
  apply hproduct.ae_eq
  exact Eventually.of_forall fun point => by
    change cutoff point * region.indicator function point = cutoff point * function point
    by_cases hpoint : point ∈ region
    · rw [indicator_of_mem hpoint]
    · have hzero : cutoff point = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h))
      rw [hzero, zero_mul, zero_mul]

private theorem W12_ext_value
    {first second : H1amb (univ : Set SpatialPoint)}
    (hfirst : first ∈ W12 (univ : Set SpatialPoint))
    (hsecond : second ∈ W12 (univ : Set SpatialPoint))
    (hvalue : first 0 = second 0) : first = second := by
  have hfirstWeak := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hfirst
  have hsecondWeak := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hsecond
  apply PiLp.ext
  intro index
  refine Fin.cases hvalue (fun direction => ?_) index
  have hfirstDerivative := (hasWeakGradOn_iff.mp hfirstWeak) direction
  have hsecondDerivative : HasWeakDerivAlong volume (EuclideanSpace.single direction 1)
      (univ : Set SpatialPoint) (first 0) (second direction.succ) := by
    rw [hvalue]
    exact (hasWeakGradOn_iff.mp hsecondWeak) direction
  have hfirstMem : MemLp (first direction.succ : SpatialPoint → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp (first direction.succ)
  have hsecondMem : MemLp (second direction.succ : SpatialPoint → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp (second direction.succ)
  exact Lp.ext (hfirstDerivative.ae_eq isOpen_univ
    ((hfirstMem.locallyIntegrable (by norm_num)).locallyIntegrableOn univ)
    ((hsecondMem.locallyIntegrable (by norm_num)).locallyIntegrableOn univ)
    hsecondDerivative)

def boundaryGraphCutoff (patch : BoundaryScalarPatch data) : ContDiffBump patch.base where
  rIn := patch.radius
  rOut := 2 * patch.radius
  rIn_pos := patch.radius_pos
  rIn_lt_rOut := by nlinarith [patch.radius_pos]

theorem boundaryGraphCutoff_support (patch : BoundaryScalarPatch data) :
    tsupport (boundaryGraphCutoff patch) ⊆ ball patch.base (3 * patch.radius) := by
  rw [(boundaryGraphCutoff patch).tsupport_eq]
  change closedBall patch.base (2 * patch.radius) ⊆ ball patch.base (3 * patch.radius)
  exact closedBall_subset_ball (by nlinarith [patch.radius_pos])

theorem boundaryGraph_parametrization_smooth (patch : BoundaryScalarPatch data) :
    ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ patch.coordinates.parametrization
      (closedBall patch.base (3 * patch.radius) ∩ range (𝓡∂ 3)) := by
  have hsource : closedBall patch.base (3 * patch.radius) ∩ range (𝓡∂ 3) ⊆
      patch.change.source := by
    intro point hpoint
    apply patch.closedBall_subset_source
    apply closedBall_subset_closedBall (show 3 * patch.radius ≤ patch.outerRadius from by
      dsimp only [BoundaryScalarPatch.radius]
      nlinarith [patch.outerRadius_pos]) hpoint.1
  have hforward := patch.forward_smooth.contMDiffOn.mono hsource
  have hcomposition := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞)
    patch.center.val).comp hforward (fun point hpoint =>
      patch.maps_halfSpace ⟨hsource hpoint, hpoint.2⟩)
  simpa only [BoundaryScalarPatch.coordinates, BoundaryPoint.shearParametrization,
    BoundaryScalarPatch.coefficient, patch.formula] using hcomposition

def boundaryCoordinateScalar (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) : SpatialPoint → ℝ :=
  localizedScalar cutoff function ∘ patch.coordinates.parametrization

theorem boundaryCoordinateScalar_contDiff
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    ContDiffOn ℝ 1 (boundaryCoordinateScalar patch cutoff function)
      (closedBall patch.base (3 * patch.radius) ∩ {point | 0 ≤ point (0 : SpatialIndex)}) := by
  have hcomposition := ((localizedScalar_contMDiff cutoff hcutoff function).comp_contMDiffOn
    (boundaryGraph_parametrization_smooth patch)).contDiffOn
  simpa only [boundaryCoordinateScalar, range_modelWithCornersEuclideanHalfSpace] using
    (hcomposition.of_le (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)))

def boundaryGeneratorValue (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) : SpatialPoint → ℝ :=
  fun point => boundaryGraphCutoff patch point *
    evenExtension 0 (boundaryCoordinateScalar patch cutoff function) point

def boundaryGeneratorGradient (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) (direction : SpatialIndex) : SpatialPoint → ℝ :=
  fun point => boundaryGraphCutoff patch point *
      gradientExtension 0 (fun index => partialD index
        (boundaryCoordinateScalar patch cutoff function)) direction point +
    partialD direction (boundaryGraphCutoff patch) point *
      evenExtension 0 (boundaryCoordinateScalar patch cutoff function) point

theorem boundaryGenerator_L2_and_weak
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    MemLp (boundaryGeneratorValue patch cutoff function) 2
        (volume.restrict (univ : Set SpatialPoint)) ∧
      (∀ direction, MemLp (boundaryGeneratorGradient patch cutoff function direction) 2
        (volume.restrict (univ : Set SpatialPoint))) ∧
      HasWeakGradOn (univ : Set SpatialPoint) (boundaryGeneratorValue patch cutoff function)
        (boundaryGeneratorGradient patch cutoff function) := by
  let region := ball patch.base (3 * patch.radius)
  let scalar := boundaryCoordinateScalar patch cutoff function
  let reflected := evenExtension (0 : SpatialIndex) scalar
  let reflectedGradient := gradientExtension 0 (fun index => partialD index scalar)
  let radial := boundaryGraphCutoff patch
  have hradialSmooth : ContDiff ℝ (⊤ : ℕ∞) (radial : SpatialPoint → ℝ) :=
    radial.contDiff
  have hregularity := boundaryCoordinateScalar_contDiff patch cutoff hcutoff function
  obtain ⟨hvalue, hgradient⟩ := reflected_value_gradient_memLp_of_contDiffOn_closedHalfBall
    patch.base patch.base_normal (3 * patch.radius) (by nlinarith [patch.radius_pos])
    scalar hregularity
  have hweak := hasWeakGradOn_evenExtension_halfBall 0 (3 * patch.radius)
    patch.base patch.base_normal hregularity
  have hvalueGlobal : MemLp (boundaryGeneratorValue patch cutoff function) 2 volume :=
    memLp_mul_cutoff_global isOpen_ball.measurableSet hradialSmooth.continuous
      radial.hasCompactSupport (boundaryGraphCutoff_support patch) hvalue
  have hgradientGlobal (direction : SpatialIndex) :
      MemLp (boundaryGeneratorGradient patch cutoff function direction) 2 volume := by
    have hfirst := memLp_mul_cutoff_global isOpen_ball.measurableSet hradialSmooth.continuous
      radial.hasCompactSupport (boundaryGraphCutoff_support patch) (hgradient direction)
    have hsecond := memLp_mul_cutoff_global isOpen_ball.measurableSet
      (hradialSmooth.continuous_partialD (by simp) direction)
      (radial.hasCompactSupport.partialD direction)
      ((tsupport_partialD_subset direction radial).trans (boundaryGraphCutoff_support patch)) hvalue
    exact hfirst.add hsecond
  refine ⟨hvalueGlobal.mono_measure Measure.restrict_le_self,
    fun direction => (hgradientGlobal direction).mono_measure Measure.restrict_le_self, ?_⟩
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall patch.base (3 * patch.radius)).measure_lt_top⟩
  have hvalueIntegrable : IntegrableOn reflected (univ ∩ region) volume := by
    simpa only [univ_inter, IntegrableOn, reflected, region] using hvalue.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgradientIntegrable (direction : SpatialIndex) :
      IntegrableOn (reflectedGradient direction) (univ ∩ region) volume := by
    simpa only [univ_inter, IntegrableOn, reflectedGradient, region] using
      (hgradient direction).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hweakIntersection : HasWeakGradOn (univ ∩ region) reflected reflectedGradient := by
    simpa only [univ_inter] using hweak
  exact (EllipticPdes.Extension.cutOp_spec MeasurableSet.univ isOpen_ball.measurableSet
    hradialSmooth radial.hasCompactSupport (boundaryGraphCutoff_support patch)
    hvalueIntegrable hgradientIntegrable hweakIntersection).1

private def boundaryGeneratorGraphValue
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) : H1amb (univ : Set SpatialPoint) :=
  WithLp.toLp 2 (Fin.cons
    ((boundaryGenerator_L2_and_weak patch cutoff hcutoff function).1.toLp
      (boundaryGeneratorValue patch cutoff function))
    (fun direction => ((boundaryGenerator_L2_and_weak patch cutoff hcutoff function).2.1 direction).toLp
      (boundaryGeneratorGradient patch cutoff function direction)))

private theorem boundaryGeneratorGraphValue_mem
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    boundaryGeneratorGraphValue patch cutoff hcutoff function ∈ W12 (univ : Set SpatialPoint) :=
  EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (boundaryGenerator_L2_and_weak patch cutoff hcutoff function).1
    (boundaryGenerator_L2_and_weak patch cutoff hcutoff function).2.1
    (boundaryGenerator_L2_and_weak patch cutoff hcutoff function).2.2

private theorem boundaryGeneratorGraphValue_value_ae
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    (boundaryGeneratorGraphValue patch cutoff hcutoff function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SpatialPoint)] boundaryGeneratorValue patch cutoff function := by
  change (((boundaryGenerator_L2_and_weak patch cutoff hcutoff function).1.toLp
    (boundaryGeneratorValue patch cutoff function)) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SpatialPoint)] _
  exact (boundaryGenerator_L2_and_weak patch cutoff hcutoff function).1.coeFn_toLp

theorem boundaryGeneratorValue_add
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (first second : smoothGenerators domain) :
    boundaryGeneratorValue patch cutoff (first + second) =
      boundaryGeneratorValue patch cutoff first + boundaryGeneratorValue patch cutoff second := by
  have hscalar : boundaryCoordinateScalar patch cutoff (first + second) =
      boundaryCoordinateScalar patch cutoff first + boundaryCoordinateScalar patch cutoff second := by
    funext point
    exact congrFun (localizedScalar_add cutoff first second) (patch.coordinates.parametrization point)
  funext point
  unfold boundaryGeneratorValue
  rw [hscalar]
  by_cases hpoint : 0 ≤ point (0 : SpatialIndex)
  · simp only [evenExtension, signedExtension_of_nonneg 0 _ _ hpoint, Pi.add_apply]
    exact mul_add _ _ _
  · simp only [evenExtension, signedExtension_of_neg 0 _ _ (lt_of_not_ge hpoint),
      Pi.add_apply, one_mul]
    exact mul_add _ _ _

theorem boundaryGeneratorValue_smul
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ) (scalar : ℝ)
    (function : smoothGenerators domain) :
    boundaryGeneratorValue patch cutoff (scalar • function) =
      scalar • boundaryGeneratorValue patch cutoff function := by
  have hfunction : boundaryCoordinateScalar patch cutoff (scalar • function) =
      scalar • boundaryCoordinateScalar patch cutoff function := by
    funext point
    exact congrFun (localizedScalar_smul cutoff scalar function) (patch.coordinates.parametrization point)
  funext point
  unfold boundaryGeneratorValue
  rw [hfunction]
  by_cases hpoint : 0 ≤ point (0 : SpatialIndex)
  · simp only [evenExtension, signedExtension_of_nonneg 0 _ _ hpoint, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [evenExtension, signedExtension_of_neg 0 _ _ (lt_of_not_ge hpoint),
      Pi.smul_apply, smul_eq_mul, one_mul]
    ring

def boundaryGeneratorGraph
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff) :
    smoothGenerators domain →ₗ[ℝ] H1amb (univ : Set SpatialPoint) where
  toFun function :=
    WithLp.toLp 2 (Fin.cons
      ((boundaryGenerator_L2_and_weak patch cutoff hcutoff function).1.toLp
        (boundaryGeneratorValue patch cutoff function))
      (fun direction => ((boundaryGenerator_L2_and_weak patch cutoff hcutoff function).2.1 direction).toLp
        (boundaryGeneratorGradient patch cutoff function direction)))
  map_add' first second := by
    apply W12_ext_value (boundaryGeneratorGraphValue_mem patch cutoff hcutoff (first + second))
      ((W12 (univ : Set SpatialPoint)).add_mem
        (boundaryGeneratorGraphValue_mem patch cutoff hcutoff first)
        (boundaryGeneratorGraphValue_mem patch cutoff hcutoff second))
    rw [PiLp.add_apply]
    apply Lp.ext
    filter_upwards [boundaryGeneratorGraphValue_value_ae patch cutoff hcutoff (first + second),
      boundaryGeneratorGraphValue_value_ae patch cutoff hcutoff first,
      boundaryGeneratorGraphValue_value_ae patch cutoff hcutoff second,
      Lp.coeFn_add (boundaryGeneratorGraphValue patch cutoff hcutoff first 0)
        (boundaryGeneratorGraphValue patch cutoff hcutoff second 0)] with point hsum hfirst hsecond hadd
    rw [hsum, hadd, Pi.add_apply, hfirst, hsecond]
    exact congrFun (boundaryGeneratorValue_add patch cutoff first second) point
  map_smul' scalar function := by
    apply W12_ext_value (boundaryGeneratorGraphValue_mem patch cutoff hcutoff (scalar • function))
      ((W12 (univ : Set SpatialPoint)).smul_mem scalar
        (boundaryGeneratorGraphValue_mem patch cutoff hcutoff function))
    rw [PiLp.smul_apply]
    apply Lp.ext
    filter_upwards [boundaryGeneratorGraphValue_value_ae patch cutoff hcutoff (scalar • function),
      boundaryGeneratorGraphValue_value_ae patch cutoff hcutoff function,
      Lp.coeFn_smul scalar (boundaryGeneratorGraphValue patch cutoff hcutoff function 0)]
        with point hscaled hfunction hsmul
    rw [hscaled, hsmul, Pi.smul_apply, hfunction]
    exact congrFun (boundaryGeneratorValue_smul patch cutoff scalar function) point

theorem boundaryGeneratorGraph_mem_W12
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    boundaryGeneratorGraph patch cutoff hcutoff function ∈ W12 (univ : Set SpatialPoint) :=
  boundaryGeneratorGraphValue_mem patch cutoff hcutoff function

theorem boundaryGeneratorGraph_value_ae
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    (boundaryGeneratorGraph patch cutoff hcutoff function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SpatialPoint)] boundaryGeneratorValue patch cutoff function :=
  boundaryGeneratorGraphValue_value_ae patch cutoff hcutoff function

theorem boundaryGeneratorGraph_partial_ae
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) (direction : SpatialIndex) :
    (boundaryGeneratorGraph patch cutoff hcutoff function direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SpatialPoint)]
        boundaryGeneratorGradient patch cutoff function direction := by
  change ((((boundaryGenerator_L2_and_weak patch cutoff hcutoff function).2.1 direction).toLp
    (boundaryGeneratorGradient patch cutoff function direction)) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (univ : Set SpatialPoint)] _
  exact ((boundaryGenerator_L2_and_weak patch cutoff hcutoff function).2.1 direction).coeFn_toLp

theorem boundaryGeneratorGraph_hasWeakGradOn
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    HasWeakGradOn (univ : Set SpatialPoint)
      (boundaryGeneratorGraph patch cutoff hcutoff function 0)
      (fun direction => boundaryGeneratorGraph patch cutoff hcutoff function direction.succ) :=
  EllipticPdes.Extension.hasWeakGradOn_of_mem_W12
    (boundaryGeneratorGraph_mem_W12 patch cutoff hcutoff function)

theorem boundaryGeneratorValue_on_target
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) {point : SpatialPoint}
    (hpoint : point ∈ patch.coordinates.target) :
    boundaryGeneratorValue patch cutoff function point =
      localizedScalar cutoff function (patch.coordinates.parametrization point) := by
  have hball : point ∈ closedBall patch.base (boundaryGraphCutoff patch).rIn := hpoint.1
  have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
    have hrange : point ∈ range (𝓡∂ 3) := hpoint.2
    simpa only [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq] using hrange
  simp only [boundaryGeneratorValue, (boundaryGraphCutoff patch).one_of_mem_closedBall hball,
    one_mul, evenExtension, signedExtension_of_nonneg 0 _ _ hnonnegative]
  rfl

theorem boundaryGeneratorValue_patch_point
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) {point : M}
    (hpoint : point ∈ patch.coordinates.domain) :
    boundaryGeneratorValue patch cutoff function (patch.coordinates.coordinate point) =
      cutoff point * (function : M → ℝ) point := by
  rw [boundaryGeneratorValue_on_target patch cutoff function
    (patch.coordinates.coordinate_mapsTo hpoint),
    patch.coordinates.parametrization_coordinate point hpoint]
  rfl

theorem boundaryGeneratorGraph_fixed_support
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ function : smoothGenerators domain,
      ∀ᵐ point ∂volume, point ∉ closedBall (0 : SpatialPoint) radius →
        (boundaryGeneratorGraph patch cutoff hcutoff function 0 : SpatialPoint → ℝ) point = 0 := by
  obtain ⟨radius, hradius, hsubset⟩ :=
    (boundaryGraphCutoff patch).hasCompactSupport.isBounded.subset_closedBall_lt 0 (0 : SpatialPoint)
  refine ⟨radius, hradius, ?_⟩
  intro function
  have hae := boundaryGeneratorGraph_value_ae patch cutoff hcutoff function
  have haeVolume :
      (boundaryGeneratorGraph patch cutoff hcutoff function 0 : SpatialPoint → ℝ)
        =ᵐ[volume] boundaryGeneratorValue patch cutoff function := by
    simpa only [Measure.restrict_univ] using hae
  filter_upwards [haeVolume] with point hequal houtside
  rw [hequal]
  change boundaryGraphCutoff patch point * _ = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => houtside (hsubset h)), zero_mul]

def boundaryPartitionComponent
    {compact : Set M} {index : Type*}
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (i : index) (patch : BoundaryScalarPatch data) :
    smoothGenerators domain →ₗ[ℝ] H1amb (univ : Set SpatialPoint) :=
  boundaryGeneratorGraph patch (partition i) (partition i).contMDiff

end

end JSPPenrose.ManifoldMixedGraph
