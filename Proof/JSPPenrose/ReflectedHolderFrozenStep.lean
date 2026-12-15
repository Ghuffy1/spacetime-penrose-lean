import JSPPenrose.PreparedClosedHolderClassical
import JSPPenrose.ClassicalCapillaryIntrinsicEquation
import ClosedFrozenProfile

/-! A single step in the reflected homotopy on a fixed two-ended cut.
The input Z is prescribed on the cut. Both scalar fields are constructed.
Equality between the output and Z is the separate fixed-point problem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open IntrinsicFixedProfileSecondMap ChartComparison IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance holderFrozenMeas : MeasurableSpace M := borel M
local instance holderFrozenBorel : BorelSpace M := ⟨rfl⟩

theorem first_trace_of_classical_capillary (d : SmoothInitialData M)
    {D : Set M} (phys : ∀ p ∈ interior D, (𝓡∂ 3).IsInteriorPoint p)
    (Z F : M → ℝ) (n τ : ℝ) (hn : 0 < n)
    (reg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D)
    (eq : ClassicalCapillaryFirstOn d D Z F n 0 τ) :
    EqOn (intrinsicFirstTrace d F Z 1 n hn) (fun x => τ * F x) (interior D) := by
  intro p hp
  have regular : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p :=
    (reg p (interior_subset hp)).contMDiffAt (mem_of_superset (isOpen_interior.mem_nhds hp) interior_subset)
  have h := classical_capillary_intrinsic_equation d hn eq hp (phys p hp) regular
  rw [zero_mul,add_zero] at h
  simpa only [intrinsicFirstTrace,one_mul,CapillaryTrace.traceValue,CapillaryTrace.correction,
    CapillaryTrace.height,CapillaryTrace.slopeNormSq,CapillaryTrace.fluxWeight] using! h

theorem reflected_holder_first_and_frozen_second [ConnectedSpace M] (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry data c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0<R) (hT : 0<T) (largeR : r₁≤R) (largeT : r₂≤T)
    (s β : ℝ) (hβ : 0<β) :
    let D := twoEndTruncation c b R T
    let d := ProfileHomotopy.dataAt data s
    let base := max 1 (max r₁ r₂)
    let P₀ := twoEndWeight c b base 4
    let P₁ := twoEndWeight c b base (2*β)
    ∃ hc : IsCompact (closure (interior D)), ∃ P>(0:ℝ),
      ∀ (Z : M → ℝ), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D → CutChartGradientHolder D Z →
      ∀ (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
      ∃ (F : M → ℝ), Continuous F ∧ (∀ x ∉ interior D, F x = 0) ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D ∧ ClassicalCapillaryFirstOn d D Z F n 0 τ ∧
        (∀ H : M → ℝ, Continuous H → (∀ x ∉ interior D, H x = 0) →
          ClassicalCapillaryFirstOn d D Z H n 0 τ → H = F) ∧
        EqOn (intrinsicFirstTrace d F Z 1 n (by linarith only [hn])) (fun x => τ * F x) (interior D) ∧
        ∀ (δ ε κ size : ℝ) (penalty : ℝ → ℝ), Continuous penalty →
        let p := reflectedDirichletInput F Z n s δ τ ε size (by linarith only [hn])
          (fun q => κ*P₀ q) P₀ P₁ penalty
        ∃ e : OriginalProfileEstimates d p (interior D),
          (∃! u : IntrinsicH1 d (interior D) hc, original_variational_balance_on_cut d p (interior D) hc e u) ∧
          ∀ u, original_variational_balance_on_cut d p (interior D) hc e u →
            ‖u‖ ≤ (P+1)/e.coefficient.lower *
              (‖(original_cut_load d p e).bulkLp‖ + ‖(original_cut_load d p e).magnitudeLp‖) := by
  intro D d base P₀ P₁
  obtain ⟨hc,P,hP,frozen⟩ := reflected_frozen_solve data c b r₁ r₂ rate geom R T hR hT
    largeR largeT s β hβ
  obtain ⟨_,_,_,solve⟩ := prepared_closed_holder_classical_first data d c b r₁ r₂ rate geom
    R T hR hT largeR largeT
  refine ⟨hc,P,hP,?_⟩
  intro Z hZ holder n τ hn hτ
  have npos : 0 < n := by linarith only [hn]
  obtain ⟨F,cont,off,reg,eq,uniq,_⟩ := solve Z hZ n τ hn hτ holder
  have trace := first_trace_of_classical_capillary d (fun x _ => geom.interior x) Z F n τ npos reg eq
  refine ⟨F,cont,off,reg,eq,uniq,trace,?_⟩
  intro δ ε κ size penalty hp
  exact frozen F Z reg hZ n δ τ ε κ size npos penalty hp

end JSPPenrose.FixedProfileJet
