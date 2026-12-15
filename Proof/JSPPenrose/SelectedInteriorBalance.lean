module

public import JSPPenrose.SelectedInteriorLocalEquation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
noncomputable section
open Bundle Filter Manifold MeasureTheory Metric Set ManifoldMixedGraph SmoothCoordinateChart
open EllipticPdes.Sobolev EllipticPdes.Embedding
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance balanceInteriorMeasurableSpace : MeasurableSpace M := borel M
local instance balanceInteriorBorelSpace : BorelSpace M := ⟨rfl⟩

/-- For the selected global solution, algebraic identification of the original
tensor, drift, and source suffices to recover the exact all-chart scalar balance.
The signed weak equation and compact chart-energy bounds follow from the choice. -/
theorem interiorScalarBalance_of_selected_field_identifications
    {data : SmoothInitialData M} {endChart : AsymptoticEnd M} {D : Set M}
    {hc : IsCompact (closure (interior D))}
    {T : IntrinsicTensorField M} {W S : M → ℝ} {B : SpatialVectorField M} {N : M → ℝ}
    (choice : ProfileSecondChoice data endChart (interior D) hc T W S B N)
    (F Z : M → ℝ) (hZreg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z (interior D))
    (hZ : (IntrinsicH1.valueMap data hc choice.solution : M → ℝ) =ᵐ[data.volume.restrict (interior D)] Z)
    (scale s δ τ ε size : ℝ) (hs : 0 < scale) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hflux : ∀ (c : SmoothCoordinateChart M), c.chart.source ⊆ (𝓡∂ 3).interior M →
      ∀ x ∈ c.chart.target, c.chart.symm x ∈ interior D → ∀ k : SpatialIndex,
        canonicalCoordinateFlux c data scale s hs (F ∘ c.chart.symm) (Z ∘ c.chart.symm)
          (c.tensorInCoordinates data) k x =
        (∑ i : SpatialIndex, c.weightedPrincipal data T W x i k * partialD i (Z ∘ c.chart.symm) x) +
          c.weightedDrift data B x k)
    (hbulk : ∀ (c : SmoothCoordinateChart M), c.chart.source ⊆ (𝓡∂ 3).interior M →
      ∀ x ∈ c.chart.target, c.chart.symm x ∈ interior D →
        canonicalCoordinateBulk c data scale s δ τ ε size hs (F ∘ c.chart.symm) (Z ∘ c.chart.symm)
          (c.tensorInCoordinates data) (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty x =
          c.weightedSource data S x) :
    InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty := by
  intro c hint U hU hut hUm ψ hψ hcompact hsupport
  by_cases hUne : U.Nonempty
  · obtain ⟨x, hx⟩ := hUne
    let support := insert x (tsupport ψ)
    obtain ⟨K, hK, hsup, hKU⟩ := exists_compact_between (hcompact.insert x) hU
      (show support ⊆ U from insert_subset hx hsupport)
    let V := interior K
    have hV : IsOpen V := isOpen_interior
    have hVU : V ⊆ U := interior_subset.trans hKU
    have hsupV : tsupport ψ ⊆ V := (subset_insert _ _).trans hsup
    have hKne : K.Nonempty := ⟨x, interior_subset (hsup (mem_insert _ _))⟩
    have hmK : MapsTo c.chart.symm K (interior D) := fun _ hy => (hUm _ (hKU hy)).1
    have hmV := hmK.mono_left (interior_subset (s := K))
    have htV := hVU.trans hut
    obtain ⟨g, hW, hv, hequation⟩ :=
      c.selected_graph_and_interior_equation choice isOpen_interior hint Z hZ hV hK hKne
        interior_subset (hKU.trans hut) hmK
    have hreg : ContDiffOn ℝ 1 (Z ∘ c.chart.symm) V := by
      intro y hy
      have hz := (hZreg _ (hmV hy)).contMDiffAt (isOpen_interior.mem_nhds (hmV hy))
      have hi := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds (htV hy))
      exact ((hz.comp y (hi.of_le (by simp))).contDiffAt).contDiffWithinAt
    have hmatrix := c.weightedPrincipal_continuousOn_of_intrinsic data choice.coefficient htV hmV
    rw [choice.coefficient_tensor, choice.coefficient_weight] at hmatrix
    have hB (p : M) (hp : p ∈ interior D) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
        (fun q => TotalSpace.mk' SpatialPoint q (B q)) p := by
      simpa only [choice.load_drift, Pi.neg_apply, neg_neg] using (choice.load.drift_continuous p hp).neg_section
    have hbalance := canonical_balance_of_local_graph_equation c data scale s δ τ ε size hs hV
      (F ∘ c.chart.symm) (Z ∘ c.chart.symm) (c.tensorInCoordinates data) (ρ ∘ c.chart.symm)
      (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty g hW hreg hv (c.weightedPrincipal data T W)
      (c.weightedDrift data B) (c.weightedSource data S)
      (fun i k => (tensorEntryMap i k).continuous.comp_continuousOn hmatrix)
      (c.weightedDrift_component_continuousOn data B hB htV hmV)
      (fun y hy => hflux c hint y (htV hy) (hmV hy))
      (fun y hy => hbulk c hint y (htV hy) (hmV hy)) hequation
    have hrestrict (a : SpatialPoint → ℝ) (ha : ∀ y, y ∉ V → a y = 0) :
        (∫ y in U, a y) = ∫ y in V, a y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ha y (fun h => hy (hVU h)))).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero ha).symm
    refine Eq.trans (Finset.sum_congr rfl fun k _ => hrestrict _ ?_) ((hbalance ψ hψ hcompact hsupV).trans
      (hrestrict _ ?_).symm)
    · intro y hy
      simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ (fun h => hy (hsupV h)), _root_.zero_apply, mul_zero]
    · intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsupV h)), mul_zero]
  · have hempty := Set.not_nonempty_iff_eq_empty.mp hUne
    simp [hempty]

end
end JSPPenrose.FixedProfileJet
