import JSPPenrose.CutHolderGermTransfer
import JSPPenrose.FrozenTwoEndBoundary

/-! The weak second field has one continuous, zero-extended representative
whose restriction to the closed cut is C¹ with locally Hölder derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open IntrinsicFixedProfileSecondMap ChartComparison IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance holderRealizationMeas : MeasurableSpace M := borel M
local instance holderRealizationBorel : BorelSpace M := ⟨rfl⟩

structure HolderDirichletOn (D : Set M) (Z : M → ℝ) : Prop where
  regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D
  off : ∀ p ∉ interior D, Z p = 0
  holder : CutChartGradientHolder D Z

abbrev HolderPrescription (D : Set M) := {Z : M → ℝ // HolderDirichletOn D Z}

omit [T2Space M] in
theorem HolderDirichletOn.continuous {D : Set M} {Z : M → ℝ} (h : HolderDirichletOn D Z)
    (closed : IsClosed D) : Continuous Z := by
  have zero : ContinuousOn Z (interior D)ᶜ :=
    (continuousOn_const (c := (0:ℝ))).congr fun p hp => h.off p hp
  apply continuousOn_univ.mp
  apply (h.regular.continuousOn.union_of_isClosed zero closed isOpen_interior.isClosed_compl).mono
  intro p _
  exact or_iff_not_imp_right.mpr fun hp => interior_subset (not_not.mp hp)

theorem HolderDirichletOn.ext_ae [SecondCountableTopology M]
    (data : SmoothInitialData M) {D : Set M} {Z Y : M → ℝ}
    (hZ : HolderDirichletOn D Z) (hY : HolderDirichletOn D Y)
    (agree : Z =ᵐ[data.volume.restrict (interior D)] Y) : Z = Y := by
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have eq := Measure.eqOn_open_of_ae_eq agree isOpen_interior
    (hZ.regular.continuousOn.mono interior_subset) (hY.regular.continuousOn.mono interior_subset)
  funext p
  by_cases inner : p ∈ interior D
  · exact eq inner
  · rw [hZ.off p inner,hY.off p inner]

theorem frozen_holder_realization (seed d : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0<R) (hT : 0<T) (largeR : r₁≤R) (largeT : r₂≤T) :
    let D := twoEndTruncation c b R T
    ∀ (p : OriginalProfileInput M), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 p.prescribed D →
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 p.function D →
      (∀ q ∉ interior D, p.function q = 0) → ContinuousOn p.sourceWeight D →
      ContinuousOn p.penaltyZero D → ContinuousOn p.penaltyOne D → Continuous p.penalty →
      ∀ (hc : IsCompact (closure (interior D))) (e : OriginalProfileEstimates d p (interior D))
        (u : IntrinsicH1 d (interior D) hc), original_variational_balance_on_cut d p (interior D) hc e u →
        ∃! Z : HolderPrescription D, (valueMap d hc u : M → ℝ) =ᵐ[d.volume.restrict (interior D)] Z.val := by
  intro D p regZ regF off src pen₀ pen₁ pen hc e u huv
  have core := geom.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense : closure (interior D) = D := two_end_closure_interior c b geom.disjoint R T hR hT core
  have compact : IsCompact D := dense ▸ hc
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  have trace : ∀ q ∈ frontier (interior D), p.function q = 0 := by
    rw [isOpen_interior.frontier_eq]
    exact fun q hq => off q hq.2
  have localRep : ∀ q ∈ D, FrozenChartRepresentative d D (valueMap d hc u) q := by
    intro q hq
    exact ArtificialDirichlet.frozen_chart_on_prepared_cut seed d c b r₁ r₂ rate geom
      R T hR hT largeR largeT q hc p.prescribed p.function p.scale p.hscale p.homotopy
      p.delta p.capillarity p.epsilon p.penaltySize p.sourceWeight p.penaltyZero p.penaltyOne
      p.penalty regZ regF trace src pen₀ pen₁ pen e.coefficient e.tensor_eq e.weight_eq
      (boundaryLoadExtension d p.prescribed p.function p.scale p.hscale p.homotopy
        p.boundaryWeight p.switch) u huv hq
  obtain ⟨Y,reg,ae,zero,germs⟩ := glue_frozen_representatives d D dense _ localRep
  have hY : HolderDirichletOn D Y :=
    ⟨reg,zero,cutChartGradientHolder_of_germs D compact.isClosed Y germs⟩
  refine ⟨⟨Y,hY⟩,Filter.EventuallyEq.symm ae,?_⟩
  intro Z hZ
  exact Subtype.ext (HolderDirichletOn.ext_ae d Z.property hY
    (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hZ) (Filter.EventuallyEq.symm ae)))

end JSPPenrose.FixedProfileJet
