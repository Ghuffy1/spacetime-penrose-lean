module

public import JSPPenrose.ConormalBoundaryEnergy
public import JSPPenrose.IntrinsicH1CoordinatePartials

/-!
Smooth mixed generators pull back to genuine weak H1 graphs on a supplied
conormal half-ball. The graph retains the exact classical partials.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalGeneratorMeasurableSpace : MeasurableSpace M := borel M
local instance conormalGeneratorBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem graph_ext_value {region : Set SpatialPoint} (hregion : IsOpen region)
    {first second : H1amb region} (hfirst : first ∈ W12 region) (hsecond : second ∈ W12 region)
    (hvalue : first 0 = second 0) : first = second := by
  have hfirstWeak := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hfirst
  have hsecondWeak := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hsecond
  apply PiLp.ext
  intro index
  refine Fin.cases hvalue (fun direction => ?_) index
  have hfirstDerivative := (hasWeakGradOn_iff.mp hfirstWeak) direction
  have hsecondDerivative : HasWeakDerivAlong volume (EuclideanSpace.single direction 1)
      region (first 0) (second direction.succ) := by
    rw [hvalue]
    exact (hasWeakGradOn_iff.mp hsecondWeak) direction
  exact Lp.ext (hfirstDerivative.ae_eq hregion
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp (first direction.succ)).locallyIntegrable (by norm_num)))
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp (second direction.succ)).locallyIntegrable (by norm_num)))
    hsecondDerivative)

theorem generator_pullback_data (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) :
    MemLp ((generator : M → ℝ) ∘ patch.coordinates.parametrization) 2
        (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ∧
      (∀ direction : SpatialIndex, MemLp (partialD direction
        ((generator : M → ℝ) ∘ patch.coordinates.parametrization)) 2
          (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius))) ∧
      HasWeakGradOn (openUpperHalfBall (0 : SpatialIndex) patch.base radius)
        ((generator : M → ℝ) ∘ patch.coordinates.parametrization)
        (fun direction => partialD direction ((generator : M → ℝ) ∘ patch.coordinates.parametrization)) := by
  have hbaseRange : patch.base ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact patch.base_normal.ge
  have hunique : UniqueDiffOn ℝ (closedBall patch.base radius ∩ {point : SpatialPoint | 0 ≤ point 0}) := by
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hsmooth := patch.scalar_contDiffOn_closedHalfBall houter generator generator.property.1
  obtain ⟨hvalue, hpartial⟩ := memLp_partialD_on_upperHalfBall_of_contDiffOn
    (0 : SpatialIndex) patch.base radius hunique hsmooth
  refine ⟨hvalue, hpartial, ?_⟩
  apply hasWeakGradOn_of_coordinate_contDiffOn (isOpen_openUpperHalfBall 0 patch.base radius)
  exact hsmooth.mono (fun point hpoint => ⟨ball_subset_closedBall hpoint.1, (show (0:ℝ) < point 0 from hpoint.2).le⟩)

private def generatorGraphValue (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) :
    H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius) :=
  WithLp.toLp 2 (Fin.cons
    ((patch.generator_pullback_data hradius houter generator).1.toLp
      ((generator : M → ℝ) ∘ patch.coordinates.parametrization))
    (fun direction => ((patch.generator_pullback_data hradius houter generator).2.1 direction).toLp
      (partialD direction ((generator : M → ℝ) ∘ patch.coordinates.parametrization))))

private theorem generatorGraphValue_mem (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) :
    generatorGraphValue patch hradius houter generator ∈ W12
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius) :=
  EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (patch.generator_pullback_data hradius houter generator).1
    (patch.generator_pullback_data hradius houter generator).2.1
    (patch.generator_pullback_data hradius houter generator).2.2

private theorem generatorGraphValue_value_ae (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) :
    (generatorGraphValue patch hradius houter generator 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
        ((generator : M → ℝ) ∘ patch.coordinates.parametrization) :=
  (patch.generator_pullback_data hradius houter generator).1.coeFn_toLp

def generatorGraph (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    (domain : Set M) : smoothGenerators domain →ₗ[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius) where
  toFun := fun g => WithLp.toLp 2 (Fin.cons
    ((patch.generator_pullback_data hradius houter g).1.toLp ((g : M → ℝ) ∘ patch.coordinates.parametrization))
    (fun i => ((patch.generator_pullback_data hradius houter g).2.1 i).toLp
      (partialD i ((g : M → ℝ) ∘ patch.coordinates.parametrization))))
  map_add' first second := by
    apply graph_ext_value (isOpen_openUpperHalfBall 0 patch.base radius)
      (generatorGraphValue_mem patch hradius houter (first + second))
      ((W12 _).add_mem (generatorGraphValue_mem patch hradius houter first)
        (generatorGraphValue_mem patch hradius houter second))
    rw [PiLp.add_apply]
    apply Lp.ext
    filter_upwards [generatorGraphValue_value_ae patch hradius houter (first + second),
      generatorGraphValue_value_ae patch hradius houter first,
      generatorGraphValue_value_ae patch hradius houter second,
      Lp.coeFn_add (generatorGraphValue patch hradius houter first 0)
        (generatorGraphValue patch hradius houter second 0)] with point hsum hfirst hsecond hadd
    simp only [hsum, hadd, Pi.add_apply, hfirst, hsecond]
    rfl
  map_smul' scalar generator := by
    apply graph_ext_value (isOpen_openUpperHalfBall 0 patch.base radius)
      (generatorGraphValue_mem patch hradius houter (scalar • generator))
      ((W12 _).smul_mem scalar (generatorGraphValue_mem patch hradius houter generator))
    rw [PiLp.smul_apply]
    apply Lp.ext
    filter_upwards [generatorGraphValue_value_ae patch hradius houter (scalar • generator),
      generatorGraphValue_value_ae patch hradius houter generator,
      Lp.coeFn_smul scalar (generatorGraphValue patch hradius houter generator 0)] with point hscaled hvalue hsmul
    simp only [hscaled, hsmul, Pi.smul_apply, hvalue]
    rfl

theorem generatorGraph_mem_W12 (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) :
    patch.generatorGraph hradius houter domain generator ∈
      W12 (openUpperHalfBall (0 : SpatialIndex) patch.base radius) :=
  generatorGraphValue_mem patch hradius houter generator

theorem generatorGraph_value_ae (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) :
    (patch.generatorGraph hradius houter domain generator 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
        ((generator : M → ℝ) ∘ patch.coordinates.parametrization) :=
  generatorGraphValue_value_ae patch hradius houter generator

theorem generatorGraph_partial_ae (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) (direction : SpatialIndex) :
    (patch.generatorGraph hradius houter domain generator direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
        partialD direction ((generator : M → ℝ) ∘ patch.coordinates.parametrization) :=
  ((patch.generator_pullback_data hradius houter generator).2.1 direction).coeFn_toLp

theorem generatorGraph_norm_sq (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    {domain : Set M} (generator : smoothGenerators domain) :
    ‖patch.generatorGraph hradius houter domain generator‖ ^ 2 =
      (∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
        (generator : M → ℝ) (patch.coordinates.parametrization point) ^ 2) +
      (∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
        ‖gradient ((generator : M → ℝ) ∘ patch.coordinates.parametrization) point‖ ^ 2) := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let graph := patch.generatorGraph hradius houter domain generator
  let scalar := (generator : M → ℝ) ∘ patch.coordinates.parametrization
  have hdata := patch.generator_pullback_data hradius houter generator
  have hvalue : ‖graph 0‖ ^ 2 = ∫ point in region, scalar point ^ 2 := by
    rw [MeasureTheory.L2.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [patch.generatorGraph_value_ae hradius houter generator] with point hpoint
    rw [hpoint]
  have hpartial (direction : SpatialIndex) :
      ‖graph direction.succ‖ ^ 2 = ∫ point in region, partialD direction scalar point ^ 2 := by
    rw [MeasureTheory.L2.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [patch.generatorGraph_partial_ae hradius houter generator direction] with point hpoint
    rw [hpoint]
  rw [H1amb.norm_sq_eq]
  change ‖graph 0‖ ^ 2 + ∑ direction : SpatialIndex, ‖graph direction.succ‖ ^ 2 = _
  rw [hvalue]
  congr 1
  simp_rw [hpartial]
  rw [← integral_finsetSum Finset.univ (fun direction _ => (hdata.2.1 direction).integrable_sq)]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change (∑ i, partialD i scalar point ^ 2) = ‖gradient scalar point‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro direction _
    have h := gradient_coordinate_apply scalar point direction
    change gradient scalar point direction = partialD direction scalar point at h
    rw [h]

end

end JSPPenrose.ConormalBoundaryPatch
