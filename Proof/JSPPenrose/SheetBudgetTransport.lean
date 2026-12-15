import JSPPenrose.ReflectionMargin

/-! Exact transport of the energy margin and trace on the open sheet extends by continuity to its closure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}

open Exterior RestCorrection
variable {altered aux : SmoothInitialData N}
    {s k b μ w a Δ δ : ℝ} {Ω L : Set M} {K H A F U C E : Set N}
    {π₀ : M → N}

variable {J : SheetReflection data}

variable {V X : Set N}

theorem trace_continuous (data : SmoothInitialData M) : Continuous (traceValue data) :=
  continuous_iff_continuousAt.mpr fun p =>
    (data.intrinsicTrace_smoothAt (data.tensor_smooth p)).continuousAt

theorem SheetMap.densities (Q : SheetMap data altered Ω V X)
    (hi : ∀ z ∈ V, (𝓡∂ 3).IsInteriorPoint z)
    (hp : p ∈ closure Ω) :
    constraintMargin data p = constraintMargin altered (Q.fold p) ∧
    traceValue data p = traceValue altered (Q.fold p) := by
  have hc := (isClosed_eq (constraint_margin_continuous data)
    ((constraint_margin_continuous altered).comp Q.fold.continuous)).inter
    (isClosed_eq (trace_continuous data) ((trace_continuous altered).comp Q.fold.continuous))
  refine closure_minimal ?_ hc hp
  intro z hz
  have hm := Q.patch.map.map_source (Q.source hz)
  have ht := Q.patch.trace hm
  have hg := Q.patch.margin hm (by rw [← Q.agrees z hz]; exact hi _ (Q.image z hz))
  rw [Q.patch.map.left_inv (Q.source hz),← Q.agrees z hz] at ht hg
  exact ⟨hg,ht⟩

theorem SheetMap.closed_margin (Q : SheetMap data altered Ω V X)
    (hi : ∀ z ∈ V, (𝓡∂ 3).IsInteriorPoint z) (hm : ∀ z ∈ closure V, MarginTrace altered a z)
    (hp : p ∈ closure Ω) : MarginTrace data a p := by
  have hv : Q.fold p ∈ closure V := by
    apply closure_minimal _ (isClosed_closure.preimage Q.fold.continuous) hp
    exact fun z hz => subset_closure (Q.image z hz)
  obtain ⟨he,ht⟩ := Q.densities hi hp
  change 0 < constraintMargin data p ∧ a * |traceValue data p| ≤ constraintMargin data p / 4
  rw [he,ht]
  exact hm _ hv

theorem SheetMap.budget (Q : SheetMap data altered Ω V X)
    (hi : ∀ z ∈ V, (𝓡∂ 3).IsInteriorPoint z) (hm : ∀ z ∈ closure V, MarginTrace altered a z)
    (ha : 0 < a) (he : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (h : ∀ p, p ∈ closure Ω ∨ J.map p ∈ closure Ω) :
    (∀ p, 0 < constraintMargin data p) ∧ TraceAllowance data a := by
  have hh (p : M) : MarginTrace data a p := by
    rcases h p with hp|hp
    · exact Q.closed_margin hi hm hp
    exact (reflected_budget J p (he p)).mp (Q.closed_margin hi hm hp)
  exact ⟨fun p => (hh p).1,ha,fun p => (hh p).2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
