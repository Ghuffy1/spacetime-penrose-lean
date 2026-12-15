import JSPPenrose.SupportPointwise
import JSPPenrose.LocalEnclosureExpansion

/-! Equivalence between support inequalities and classical outward null expansion on a smooth regular enclosure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable [T2Space M] {S : ClosedSurface M} {I : Set M}

omit [T2Space M] in
theorem support_enclosure_local (C : CompactEnclosure S I)
    (hr : closure (interior C.region) = C.region) (hb : frontier C.region = S.carrier)
    (hi : ∀ q : S.carrier, (𝓡∂ 3).IsInteriorPoint (q:M)) (q : S.carrier) :
    ∃ f : M → ℝ, ∀ᶠ z in 𝓝 q.val,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f z ∧ mvfderiv (I:=𝓡∂ 3) f z ≠ 0 ∧
        (z ∈ C.region ↔ f z ≤ 0) ∧ (z ∈ S.carrier ↔ f z = 0) := by
  have he : frontier C.region = Set.range S.embedded.map := hb.trans S.range_embedded.symm
  refine ⟨S.embedded.outwardDefiningFunction C.region hr he hi q,?_⟩
  apply (S.embedded.outwardDefiningFunction_spec C.region hr he hi q).mono
  intro p h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  exact (show p ∈ S.carrier ↔ p ∈ Set.range S.embedded.map by rw [S.range_embedded]).trans h.2.2.2

theorem support_iff_nullExpansion (data : SmoothInitialData M) (C : CompactEnclosure S I)
    (hr : closure (interior C.region) = C.region) (hb : frontier C.region = S.carrier)
    (hi : ∀ q : S.carrier, (𝓡∂ 3).IsInteriorPoint (q:M)) (σ : HorizonSign) (k : ℝ) :
    ExpansionBound data σ.factor k C.region ↔
      ∀ q, (C.outwardNormal data hr hb hi).nullExpansion σ q ≤ k := by
  constructor
  · intro h q
    obtain ⟨f,hf⟩ := support_enclosure_local C hr hb hi q
    rw [canonical_enclosure_expansion_at_of_local_defining S data I C hr hb hi f q hf σ]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.self_of_nhds
    have hz := h₄.mp q.property
    refine h.maximum (hi q) (h₃.mpr hz.le) (h₁.of_le (by norm_num)) h₂ ?_
    exact eventually_nhdsWithin_iff.mpr
      (hf.mono fun _ h' hq => (h'.2.2.1.mp hq).trans_eq hz.symm)
  · intro h
    apply expansion_of_frontier
    intro p _ hp
    let q : S.carrier := ⟨p,hb ▸ hp⟩
    obtain ⟨f,hf⟩ := support_enclosure_local C hr hb hi q
    have hv := h q
    rw [canonical_enclosure_expansion_at_of_local_defining S data I C hr hb hi f q hf σ] at hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.self_of_nhds
    have hz := h₄.mp q.property
    exact boundAt_of_sublevel (h₁.of_le (by norm_num)) h₂
      (hf.mono fun _ h' hq => h'.2.2.1.mpr (hq.trans_eq hz)) hv

end JSPPenrose.FixedProfileJet.ExhaustionData
