import TwoEndTerminalFields
import JSPPenrose.SelectedInteriorBalance
import OriginalChartScalarLoad
import JSPPenrose.OriginalABFlux

/-! Localizing the physical energy equation on an arbitrary Dirichlet truncation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet

open Bundle Filter Manifold MeasureTheory Metric Set SmoothCoordinateChart ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance cutMeas : MeasurableSpace M := borel M
local instance cutBorel : BorelSpace M := ⟨rfl⟩
variable {data : SmoothInitialData M} {p : OriginalProfileInput M}
local notation "T" => IntrinsicFixedProfileSecondMap.principalTensor data p.prescribed p.function p.scale p.hscale
local notation "W" => IntrinsicFixedProfileSecondMap.conformalWeight data p.prescribed p.function p.scale p.hscale
local notation "S" => IntrinsicFixedProfileSecondMap.scalarLoad data p.prescribed p.function p.scale p.hscale
  p.homotopy p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne p.penalty
local notation "B" => IntrinsicFixedProfileSecondMap.vectorLoad data p.prescribed p.function p.scale p.hscale p.homotopy
local notation "N" => IntrinsicFixedProfileSecondMap.boundaryLoadExtension data p.prescribed p.function p.scale p.hscale
  p.homotopy p.boundaryWeight p.switch

private theorem physical_graph_on_chart {Ω : Set M} (hc : IsCompact (closure Ω))
    (e : OriginalProfileEstimates data p Ω) (u : IntrinsicH1 data Ω hc)
    (hw : original_variational_balance_on_cut data p Ω hc e u) (ho : IsOpen Ω)
    (hr : (IntrinsicH1.valueMap data hc u : M → ℝ) =ᵐ[data.volume.restrict Ω] p.prescribed)
    (c : SmoothCoordinateChart M) (hint : ∀ q ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint q)
    {V K : Set SpatialPoint} (hV : IsOpen V) (hK : IsCompact K) (hne : K.Nonempty)
    (hVK : V ⊆ K) (ht : K ⊆ c.chart.target) (hm : MapsTo c.chart.symm K Ω) :
    ∃ g : H1amb V, g ∈ W12 V ∧ (g 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict V] p.prescribed ∘ c.chart.symm ∧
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

/-- An energy solution with its actual C¹ value representative satisfies the
physical scalar balance in every interior chart of this domain. Neither
uniqueness of the global solution nor an end covering the whole exterior is needed. -/
theorem interior_balance_of_cut_variational {D : Set M} (hc : IsCompact (closure (interior D)))
    (e : OriginalProfileEstimates data p (interior D)) (u : IntrinsicH1 data (interior D) hc)
    (hw : original_variational_balance_on_cut data p (interior D) hc e u)
    (hr : (IntrinsicH1.valueMap data hc u : M → ℝ) =ᵐ[data.volume.restrict (interior D)] p.prescribed)
    (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 p.function (interior D))
    (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 p.prescribed (interior D)) :
    InteriorScalarBalance D data p.function p.prescribed p.scale p.homotopy p.delta p.capillarity p.epsilon
      p.penaltySize p.hscale p.sourceWeight p.penaltyZero p.penaltyOne p.penalty := by
  intro c hint U hU hut hUm ψ hψ hcompact hsupport
  by_cases hUne : U.Nonempty
  · obtain ⟨x,hx⟩ := hUne
    obtain ⟨K,hK,hsup,hKU⟩ := exists_compact_between (hcompact.insert x) hU (insert_subset hx hsupport)
    let V := interior K
    have hVU : V ⊆ U := interior_subset.trans hKU
    have hsupV : tsupport ψ ⊆ V := (subset_insert _ _).trans hsup
    have hmK : MapsTo c.chart.symm K (interior D) := fun _ hy => (hUm _ (hKU hy)).1
    have hmV := hmK.mono_left (interior_subset (s:=K))
    have htV := hVU.trans hut
    obtain ⟨g,hW,hval,heq⟩ := physical_graph_on_chart hc e u hw isOpen_interior hr c hint
      (V:=V) isOpen_interior hK ⟨x,interior_subset (hsup (mem_insert _ _))⟩ interior_subset (hKU.trans hut) hmK
    have hreg : ContDiffOn ℝ 1 (p.prescribed ∘ c.chart.symm) V := fun y hy =>
      (c.scalar_contDiffAt_of_contMDiffAt_one p.prescribed (htV hy)
        ((hZ _ (hmV hy)).contMDiffAt (isOpen_interior.mem_nhds (hmV hy)))).contDiffWithinAt
    have hmat := c.weightedPrincipal_continuousOn_of_intrinsic data e.coefficient htV hmV
    rw [e.tensor_eq,e.weight_eq] at hmat
    have hbalance := canonical_balance_of_local_graph_equation c data p.scale p.homotopy p.delta p.capillarity
      p.epsilon p.penaltySize p.hscale (show IsOpen V from isOpen_interior)
      (p.function ∘ c.chart.symm) (p.prescribed ∘ c.chart.symm) (c.tensorInCoordinates data) (p.sourceWeight ∘ c.chart.symm)
      (p.penaltyZero ∘ c.chart.symm) (p.penaltyOne ∘ c.chart.symm) p.penalty g hW hreg hval (c.weightedPrincipal data T W)
      (c.weightedDrift data B) (c.weightedSource data S)
      (fun i k => (tensorEntryMap i k).continuous.comp_continuousOn hmat)
      (c.weightedDrift_component_continuousOn data B e.drift_regular htV hmV)
      (fun y hy k => c.canonical_flux_eq_original_weighted_fields data p.prescribed p.function p.scale p.homotopy p.hscale
        (htV hy) (((hF _ (hmV hy)).contMDiffAt (isOpen_interior.mem_nhds (hmV hy))).mdifferentiableAt (by norm_num)) k)
      (fun y hy => original_chart_scalar_bulk c data p.function p.prescribed p.scale p.homotopy p.delta p.capillarity
        p.epsilon p.penaltySize p.hscale p.sourceWeight p.penaltyZero p.penaltyOne p.penalty y (htV hy)
        ((hF _ (hmV hy)).contMDiffAt (isOpen_interior.mem_nhds (hmV hy)))
        ((hZ _ (hmV hy)).contMDiffAt (isOpen_interior.mem_nhds (hmV hy)) )) heq
    have hrestrict (a : SpatialPoint → ℝ) (ha : ∀ y, y∉V → a y=0) : (∫ y in U, a y) = ∫ y in V, a y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ha y (fun h => hy (hVU h)))).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero ha).symm
    refine Eq.trans (Finset.sum_congr rfl fun k _ => hrestrict _ ?_) ((hbalance ψ hψ hcompact hsupV).trans
      (hrestrict _ ?_).symm)
    · intro y hy
      simp only [partialDerivative,fderiv_of_notMem_tsupport ℝ (fun h => hy (hsupV h)),_root_.zero_apply,mul_zero]
    · intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsupV h)),mul_zero]
  · simp [Set.not_nonempty_iff_eq_empty.mp hUne]

/-- The two Dirichlet faces exhaust the boundary of a cut of the smooth double.
The scalar equation therefore has only the bulk and drift loads. -/
def reflectedDirichletInput (F Z : M → ℝ) (scale s δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) : OriginalProfileInput M where
  prescribed := Z
  function := F
  scale := scale
  hscale := hs
  homotopy := s
  delta := δ
  capillarity := τ
  epsilon := ε
  penaltySize := size
  sourceWeight := ρ
  penaltyZero := P₀
  penaltyOne := P₁
  boundaryWeight := 0
  penalty := penalty
  switch := 0

/-- Individual regularity, zero Dirichlet traces, the original first equation
and a global energy solution represented by the second field on the actual cut. -/
structure RegularVariationalCut (data : SmoothInitialData M) (p : OriginalProfileInput M) (D : Set M) : Prop where
  first_regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 p.function D
  second_regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 p.prescribed D
  zero : ∀ q∈D \ interior D, p.function q=0 ∧ p.prescribed q=0
  first_equation : EqOn (intrinsicFirstTrace data p.function p.prescribed 1 p.scale p.hscale)
    (fun q => p.capillarity*p.function q) (interior D)
  energy_solution : ∃ (hc : IsCompact (closure (interior D))) (e : OriginalProfileEstimates data p (interior D))
    (u : IntrinsicH1 data (interior D) hc), original_variational_balance_on_cut data p (interior D) hc e u ∧
    (IntrinsicH1.valueMap data hc u : M → ℝ) =ᵐ[data.volume.restrict (interior D)] p.prescribed

theorem RegularVariationalCut.interior_equation {D : Set M} (sol : RegularVariationalCut data p D) :
    InteriorScalarBalance D data p.function p.prescribed p.scale p.homotopy p.delta p.capillarity p.epsilon
      p.penaltySize p.hscale p.sourceWeight p.penaltyZero p.penaltyOne p.penalty := by
  obtain ⟨hc,e,u,hw,hr⟩ := sol.energy_solution
  exact interior_balance_of_cut_variational hc e u hw hr (sol.first_regular.mono interior_subset)
    (sol.second_regular.mono interior_subset)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.interior_balance_of_cut_variational
