module

public import JSPPenrose.IntrinsicLocalGradientMagnitude
public import JSPPenrose.WeakMaximumTransportPort
public import EllipticPdes.Sobolev.GraphLattice

/-!
The actual intrinsic gradient magnitude vanishes on each value level in
an interior coordinate ball. The ball may cross the artificial boundary.
The proof uses the weak derivative of the actual local graph and the
proved local magnitude identity. Global null-set transport remains a
separate step.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev

namespace JSPPenrose.ManifoldMixedGraph

theorem coordinateMetricMagnitude_zero_on_level
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (level : ℝ) :
    ∀ᵐ point ∂volume.restrict region, graph 0 point = level →
      RegularizedNorm.metricValue (coefficient point)
        (coordinateGradientMap region graph point) 0 = 0 := by
  let ordinary := (EllipticPdes.H1Graph.h1Equiv region).symm graph
  have hord : ordinary ∈ EllipticPdes.H1Graph.W12 volume region :=
    EllipticPdes.DivForm.h1Equiv_symm_mem_W12 hgraph
  have hlevel := EllipticPdes.H1Graph.ae_gradL_eq_zero_of_fnL_eq hregion hord level
  have hvalue : EllipticPdes.H1Graph.fnL ordinary = graph 0 :=
    EllipticPdes.DivForm.fnL_h1Equiv_symm graph
  filter_upwards [hlevel] with point hpoint hequal
  have hzero : coordinateGradientMap region graph point = 0 :=
    hpoint (by simpa only [hvalue] using hequal)
  simp only [hzero, RegularizedNorm.metricValue, map_zero, inner_zero_left,
    zero_pow two_ne_zero, zero_add, Real.sqrt_zero]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localLevelSetMeasurableSpace : MeasurableSpace M := borel M
local instance localLevelSetBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.gradientMagnitude_zero_on_local_level
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (function : IntrinsicH1 data domain hcompact) (level : ℝ) :
    ∀ᵐ point ∂volume.restrict (ball base radius),
      IntrinsicH1.valueMap data hcompact function (chart.chart.symm point) = level →
        IntrinsicH1.gradientMagnitude data hcompact function (chart.chart.symm point) = 0 := by
  obtain ⟨localMagnitude, _hcontinuous, hequality, hformula⟩ :=
    IntrinsicH1.exists_local_gradientMagnitude_identity data hcompact chart base radius hradius
      htarget inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue
  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound
    hmeasureBound hdomination (IntrinsicH1.gradientMagnitude data hcompact function)
  rw [hequality function] at hpullback
  have hzero := coordinateMetricMagnitude_zero_on_level isOpen_ball (localGraph function)
    (hgraph function) (coordinatePrincipal (chart.metricInCoordinates data)) level
  filter_upwards [hpullback, hformula function, hvalue function, hzero,
    ae_restrict_mem isOpen_ball.measurableSet] with point hpull hformulaAt hvalueAt hzeroAt hpoint hlevel
  rw [hinverseEq hpoint] at hpull
  rw [← hpull, hformulaAt]
  exact hzeroAt (hvalueAt.trans hlevel)

end JSPPenrose.ManifoldMixedGraph
