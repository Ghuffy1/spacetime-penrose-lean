import JSPPenrose.SearchRealizeBand
import JSPPenrose.SearchComponentProfile

/-! A common margin for a possibly disconnected search front. The trace constant may depend on the chosen front. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {R α cap : ℝ} {V : Set M}

open EmbeddedSurface



variable [T2Space M] [SigmaCompactSpace M] [Nonempty S] [T2Space S]

theorem SignedSearch.profile_band (hs : SignedSearch data B σ k μ H)
    (hr : closure (interior (supportRegion data σ.factor k H)) = supportRegion data σ.factor k H)
    (he : frontier (supportRegion data σ.factor k H) = Set.range Y.map)
    [Fact (-R < R)] (hR : 2*D < R) (hD : 0 < D) (hη : 0 < η)
    (ho : IsOpen V) (hv : Set.range Y.map ⊆ V)
    (hm : ∀ p ∈ H, μ ≤ constraintMargin data p) :
    ∃ P : FaceProfile (hs.frontNormal hr he) σ D η, P.gap = μ ∧
      ∃ C > (0:ℝ), ∃ T : FaceTube (hs.frontNormal hr he), ∃ hw : R < T.width,
        closedStrip T.chart R ⊆ V ∩ H ∧
        ∀ Δ α ε cap : ℝ, 0 < Δ → 0 < α → 0 < ε → 0 < cap → α*C ≤ (μ/4)/32 →
          Nonempty (BandedInsertion T P hw k Δ α (μ/4) C ε cap H) := by
  obtain ⟨P,hgap⟩ := (hs.face hr he).profile_at_margin hs hD hη
  obtain ⟨T,hw,hsub,hins⟩ := hs.realize_band hr he P hR ho hv
  obtain ⟨B₁,h₁⟩ := hs.compact.exists_bound_of_continuousOn (trace_continuous data).continuousOn
  obtain ⟨B₂,h₂⟩ := isCompact_univ.exists_bound_of_continuousOn (trace_continuous P.actual).continuousOn
  let C := |B₁| + |B₂| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨P,hgap,C,hC,T,hw,hsub,?_⟩
  intro Δ α ε cap hΔ hα hε hcap hc
  have hμ := hs.margin
  refine hins Δ α ε cap (μ/4) C hΔ hα hε hcap (by positivity) (by rw [hgap]) hc
    (fun p hp => (show μ/4 ≤ μ by linarith).trans (hm p hp)) ?_ ?_
  · intro p hp
    have h := h₁ p hp
    rw [Real.norm_eq_abs] at h
    unfold C
    linarith only [h,le_abs_self B₁,abs_nonneg B₂]
  · intro p
    have h := h₂ p (mem_univ p)
    rw [Real.norm_eq_abs] at h
    unfold C
    linarith only [h,le_abs_self B₂,abs_nonneg B₁]

end JSPPenrose.FixedProfileJet.ExhaustionData
