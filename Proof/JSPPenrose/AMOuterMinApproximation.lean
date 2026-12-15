import JSPPenrose.AMOuterMinCore

/-! Approximation of an arbitrary optimal binary cut by steep capillary levels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

variable [SigmaCompactSpace M] {n : ℕ}

theorem Window.inside (hw : Window D S K ψ C) : K ⊆ (𝓡∂ 3).interior M := by
  obtain ⟨_,h,h'⟩ := hw.ambient
  exact hw.core.trans (h.trans h')

theorem exists_window (D : SmoothInitialData M) (hp : (𝓡∂ 3).IsInteriorPoint p) :
    ∃ S K ψ C, Window D S K ψ C ∧ p ∈ interior K := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let c := interiorSmoothCoordinateChart p
  have ht : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hp
  obtain ⟨S,hS,hpS,hSc⟩ := exists_compact_between isCompact_singleton c.chart.open_source
    (singleton_subset_iff.mpr ht)
  obtain ⟨K,hK,hpK,hKS⟩ := exists_compact_between isCompact_singleton isOpen_interior hpS
  obtain ⟨f,hf,hz,hv⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hK.isClosed hKS (n := (⊤ : ℕ∞))
  have hf' : C∞ (f : M → ℝ) := f.property
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (speed_cont D hf').continuousOn
  refine ⟨S,K,f,C,⟨⟨c,hSc,interiorEuclideanChart_source_subset_interior p⟩,
    hS,hKS.trans interior_subset,hK,⟨hf',hv⟩,
    closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hS.isClosed,
    fun x hx => hf.self_of_nhdsSet x hx,?_⟩,singleton_subset_iff.mp hpK⟩
  intro x hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (speed_nonneg _ _ _)] using hC x hx

theorem Window.approximation (hw : Window D S K ψ C) (hE : Optimal D E)
    (hε : 0 < ε) (R : ℝ) (n : ℕ) (ha : SmoothUnit a) (he : errorL1 D E S a < ε/8)
    (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ∃ (u : M → ℝ) (ν m z α : ℝ), Approximation D E K a u δ ν m z α R ε n := by
  obtain ⟨B,hB,htrans⟩ := RestCorrection.transition_bound
  obtain ⟨b,hb,L,hL,β,hβ,t,ht,H⟩ := hw.parameters hE hε hδ hB a he
  have hF := force_smooth D δ L ha hb hw.unit
  obtain ⟨c,hc,hi⟩ := hw.ambient
  obtain ⟨u,ν,m,z,α,h,hα,hm⟩ := select (forced D hF) hw.compact (hc.trans hi) hβ ht hε R n
  have hh (p : M) (hp : p ∈ S) : Equation D (force D δ L a b ψ) u m ν p :=
    (equation_forced_iff D hF).mp (h.eqn p hp)
  have htr : Trial D S ψ a b u δ L α β m ν B :=
    ⟨ha,hb,h.reg,hδ,hL,h.scale,hβ,h.cap,h.visc.le,hm,htrans,h.visc3,hh⟩
  have hforce (p : M) (hp : p ∈ interior K) :
      force D δ L a b ψ p = δ * unitForce a p :=
    force_eq _ _ _ _ _ (by
      filter_upwards [isOpen_interior.mem_nhds hp] with x hx
      exact hw.one x (interior_subset hx))
  refine ⟨u,ν,m,z,α,ha,⟨hδ.le,hδε⟩,h.reg,h.cap,h.visc,h.scale,h.small,h.thin,h.center,h.visc5,
    fun p hp => h.high p (hw.core hp),fun p hp => h.visc3 p (hw.core hp),
    fun p hp => h.strip.steep p (hw.core hp),fun v hv => by simpa using h.strip.close v hv,
    ?_,?_,H u α m ν hα htr⟩
  · intro p hp
    have hx := hh p (hw.core (interior_subset hp))
    rw [Equation,hforce p hp] at hx
    exact hx
  · intro p hp hq
    refine expansion_le hF h (hw.core (interior_subset hp)) hq ?_
    rw [hforce p hp,abs_mul,abs_of_pos hδ]
    exact (mul_le_of_le_one_right hδ.le (unitForce_le ha p)).trans hδε

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
