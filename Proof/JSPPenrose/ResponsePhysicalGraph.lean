import JSPPenrose.ResponseFullMass
import JSPPenrose.UniformMassGraph

/-! A frozen response admits a Sobolev graph on an arbitrary relatively compact interior coordinate domain. The value is the output field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponsePhysicalGraphMeas : MeasurableSpace M := borel M
local instance ResponsePhysicalGraphBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open EllipticPdes.Embedding SmoothCoordinateChart
variable {p : OriginalProfileInput M}
local notation "T" => IntrinsicFixedProfileSecondMap.principalTensor data p.prescribed p.function p.scale p.hscale
local notation "W" => IntrinsicFixedProfileSecondMap.conformalWeight data p.prescribed p.function p.scale p.hscale
local notation "S" => IntrinsicFixedProfileSecondMap.scalarLoad data p.prescribed p.function p.scale p.hscale
  p.homotopy p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
local notation "B" => IntrinsicFixedProfileSecondMap.vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy
local notation "N" => IntrinsicFixedProfileSecondMap.boundaryLoadExtension data p.prescribed p.function p.scale p.hscale
  p.homotopy p.boundaryWeight p.switch

theorem physical_response_graph (Y : M → ℝ) {Ω : Set M} (hc : IsCompact (closure Ω))
    (e : OriginalProfileEstimates data p Ω) (u : IntrinsicH1 data Ω hc)
    (hw : original_variational_balance_on_cut data p Ω hc e u) (ho : IsOpen Ω)
    (hr : (IntrinsicH1.valueMap data hc u : M → ℝ) =ᵐ[data.volume.restrict Ω] Y)
    (c : SmoothCoordinateChart M) (hint : ∀ q ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint q)
    {V K : Set SpatialPoint} (hV : IsOpen V) (hK : IsCompact K) (hne : K.Nonempty)
    (hVK : V ⊆ K) (ht : K ⊆ c.chart.target) (hm : MapsTo c.chart.symm K Ω) :
    ∃ g : H1amb V, g ∈ W12 V ∧ (g 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict V] Y ∘ c.chart.symm ∧
    ∀ ψ : SpatialPoint → ℝ, IsTestFn V ψ →
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∫ y in V,
        c.weightedPrincipal data T W y i j * g i.succ y * partialD j ψ y) +
      (∫ y in V, inner ℝ (c.weightedDrift data B y) (_root_.gradient ψ y)) =
      -(∫ y in V, c.weightedSource data S y * ψ y) := by
  obtain ⟨inv,hmeas,heq,_,_,hdom,graph,hW,_,hvalue,hpartial⟩ :=
    c.exists_compact_interior_graph data hc hint hV hK hne hVK ht
  have hquasi : QuasiMeasurePreserving inv (volume.restrict V) data.volume :=
    ⟨hmeas.aemeasurable,Measure.absolutelyContinuous_of_le_smul hdom⟩
  have hreps := (ae_restrict_iff' ho.measurableSet).mp hr
  refine ⟨graph u,hW u,?_,?_⟩
  · filter_upwards [hvalue u,hquasi.tendsto_ae.eventually hreps,ae_restrict_mem hV.measurableSet]
      with x h₁ h₂ hx
    rw [heq x hx] at h₂
    exact h₁.trans (h₂ (hm (hVK hx)))
  · intro ψ hψ
    have hSm : AEStronglyMeasurable (S ∘ c.chart.symm) (volume.restrict V) := by
      apply ((e.source_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hquasi).neg).congr
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      simp only [Pi.neg_apply,Function.comp_apply,heq x hx,indicator_of_mem (hm (hVK hx)),neg_neg]
    have hcoord := c.measurable_weighted_drift_coordinate_equation data ho hc hint e.coefficient V K
      hV.measurableSet hK hVK ht (c.weightedPrincipal_continuousOn_of_intrinsic data e.coefficient ht hm)
      graph hpartial S hSm B e.drift_regular N u hw ψ hψ (by
        rintro _ ⟨x,hx,rfl⟩
        exact hm (hVK (hψ.2.2 hx)))
    simpa only [e.tensor_eq,e.weight_eq] using hcoord


end JSPPenrose.FixedProfileJet.PreparedHolderProblem
