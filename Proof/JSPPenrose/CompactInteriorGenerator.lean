module

public import JSPPenrose.SmoothChartCompactLocalization
public import JSPPenrose.IntrinsicCoordinateEnergy
public import JSPPenrose.ConormalBoundaryEnergy
public import JSPPenrose.IntrinsicH1CoordinatePartials

/-! The graph of a smooth generator on a relatively compact subset of an arbitrary smooth chart. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M]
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

theorem generator_pullback_data (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) :
    MemLp ((generator : M → ℝ) ∘ chart.chart.symm) 2
        (volume.restrict region) ∧
      (∀ direction : SpatialIndex, MemLp (partialD direction
        ((generator : M → ℝ) ∘ chart.chart.symm)) 2
          (volume.restrict region)) ∧
      HasWeakGradOn region
        ((generator : M → ℝ) ∘ chart.chart.symm)
        (fun direction => partialD direction ((generator : M → ℝ) ∘ chart.chart.symm)) := by
  let f := (generator : M → ℝ) ∘ chart.chart.symm
  have hreg (x) (hx : x ∈ chart.chart.target) : ContDiffAt ℝ ∞ f x :=
    chart.scalar_contDiffAt _ generator.property.1 hx
  have hmem : MemLp f 2 (volume.restrict region) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hr.measurableSet hc hsub
      (fun x hx => (hreg x (ht hx)).continuousAt.continuousWithinAt) 2
  have hpartial (i : SpatialIndex) : MemLp (partialD i f) 2 (volume.restrict region) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hr.measurableSet hc hsub
      (fun x hx => ((hreg x (ht hx)).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const |>.continuousWithinAt) 2
  refine ⟨hmem, hpartial, hasWeakGradOn_of_coordinate_contDiffOn hr ?_⟩
  exact fun x hx => ((hreg x (ht (hsub hx))).of_le (by simp)).contDiffWithinAt

private def generatorGraphValue (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) :
    H1amb region :=
  WithLp.toLp 2 (Fin.cons
    ((chart.generator_pullback_data hr hc hsub ht generator).1.toLp
      ((generator : M → ℝ) ∘ chart.chart.symm))
    (fun direction => ((chart.generator_pullback_data hr hc hsub ht generator).2.1 direction).toLp
      (partialD direction ((generator : M → ℝ) ∘ chart.chart.symm))))

private theorem generatorGraphValue_mem (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) :
    generatorGraphValue chart hr hc hsub ht generator ∈ W12
      region :=
  EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (chart.generator_pullback_data hr hc hsub ht generator).1
    (chart.generator_pullback_data hr hc hsub ht generator).2.1
    (chart.generator_pullback_data hr hc hsub ht generator).2.2

private theorem generatorGraphValue_value_ae (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) :
    (generatorGraphValue chart hr hc hsub ht generator 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region]
        ((generator : M → ℝ) ∘ chart.chart.symm) :=
  (chart.generator_pullback_data hr hc hsub ht generator).1.coeFn_toLp

def generatorGraph (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    (domain : Set M) : smoothGenerators domain →ₗ[ℝ]
      H1amb region where
  toFun := fun g => WithLp.toLp 2 (Fin.cons
    ((chart.generator_pullback_data hr hc hsub ht g).1.toLp ((g : M → ℝ) ∘ chart.chart.symm))
    (fun i => ((chart.generator_pullback_data hr hc hsub ht g).2.1 i).toLp
      (partialD i ((g : M → ℝ) ∘ chart.chart.symm))))
  map_add' first second := by
    apply graph_ext_value hr
      (generatorGraphValue_mem chart hr hc hsub ht (first + second))
      ((W12 _).add_mem (generatorGraphValue_mem chart hr hc hsub ht first)
        (generatorGraphValue_mem chart hr hc hsub ht second))
    rw [PiLp.add_apply]
    apply Lp.ext
    filter_upwards [generatorGraphValue_value_ae chart hr hc hsub ht (first + second),
      generatorGraphValue_value_ae chart hr hc hsub ht first,
      generatorGraphValue_value_ae chart hr hc hsub ht second,
      Lp.coeFn_add (generatorGraphValue chart hr hc hsub ht first 0)
        (generatorGraphValue chart hr hc hsub ht second 0)] with point hsum hfirst hsecond hadd
    simp only [hsum, hadd, Pi.add_apply, hfirst, hsecond]
    rfl
  map_smul' scalar generator := by
    apply graph_ext_value hr
      (generatorGraphValue_mem chart hr hc hsub ht (scalar • generator))
      ((W12 _).smul_mem scalar (generatorGraphValue_mem chart hr hc hsub ht generator))
    rw [PiLp.smul_apply]
    apply Lp.ext
    filter_upwards [generatorGraphValue_value_ae chart hr hc hsub ht (scalar • generator),
      generatorGraphValue_value_ae chart hr hc hsub ht generator,
      Lp.coeFn_smul scalar (generatorGraphValue chart hr hc hsub ht generator 0)] with point hscaled hvalue hsmul
    simp only [hscaled, hsmul, Pi.smul_apply, hvalue]
    rfl

theorem generatorGraph_mem_W12 (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) :
    chart.generatorGraph hr hc hsub ht domain generator ∈
      W12 region :=
  generatorGraphValue_mem chart hr hc hsub ht generator

theorem generatorGraph_value_ae (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) :
    (chart.generatorGraph hr hc hsub ht domain generator 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region]
        ((generator : M → ℝ) ∘ chart.chart.symm) :=
  generatorGraphValue_value_ae chart hr hc hsub ht generator

theorem generatorGraph_partial_ae (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) (direction : SpatialIndex) :
    (chart.generatorGraph hr hc hsub ht domain generator direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region]
        partialD direction ((generator : M → ℝ) ∘ chart.chart.symm) :=
  ((chart.generator_pullback_data hr hc hsub ht generator).2.1 direction).coeFn_toLp

theorem generatorGraph_norm_sq (chart : SmoothCoordinateChart M)
    {region compact : Set SpatialPoint} (hr : IsOpen region) (hc : IsCompact compact)
    (hsub : region ⊆ compact) (ht : compact ⊆ chart.chart.target)
    {domain : Set M} (generator : smoothGenerators domain) :
    ‖chart.generatorGraph hr hc hsub ht domain generator‖ ^ 2 =
      (∫ point in region,
        (generator : M → ℝ) (chart.chart.symm point) ^ 2) +
      (∫ point in region,
        ‖gradient ((generator : M → ℝ) ∘ chart.chart.symm) point‖ ^ 2) := by
  let graph := chart.generatorGraph hr hc hsub ht domain generator
  let scalar := (generator : M → ℝ) ∘ chart.chart.symm
  have hdata := chart.generator_pullback_data hr hc hsub ht generator
  have hvalue : ‖graph 0‖ ^ 2 = ∫ point in region, scalar point ^ 2 := by
    rw [MeasureTheory.L2.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [chart.generatorGraph_value_ae hr hc hsub ht generator] with point hpoint
    rw [hpoint]
  have hpartial (direction : SpatialIndex) :
      ‖graph direction.succ‖ ^ 2 = ∫ point in region, partialD direction scalar point ^ 2 := by
    rw [MeasureTheory.L2.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [chart.generatorGraph_partial_ae hr hc hsub ht generator direction] with point hpoint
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

end JSPPenrose.SmoothCoordinateChart
