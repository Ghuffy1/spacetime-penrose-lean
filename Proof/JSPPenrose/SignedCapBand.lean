import JSPPenrose.ProfileSignedInsertion

/-! Preserve a separate upper bound on the signed trace across the full band. -/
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



attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable [T2Space M] [SigmaCompactSpace M] [Nonempty S]

theorem SearchFace.one_sided_band (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (P : FaceProfile (unshift N) σ D η)
    [Fact (-R < R)] (hR : R < T.width) (hD : 2*D < R)
    (ht : T.Represents (supportRegion data σ.factor k H)) (hh : closedStrip T.chart R ⊆ H)
    (hΔ : 0 < Δ) (hα : 0 < α) (hε : 0 < ε) (hcap : 0 < cap)
    (hm : 0 < m) (hgap : m ≤ P.gap/4) (hc : α*C ≤ m/32)
    (hmarg : ∀ p ∈ closedStrip T.chart R, m ≤ constraintMargin data p)
    (htr : ∀ p ∈ closedStrip T.chart R, |traceValue data p| < C)
    (hpr : ∀ z, |traceValue P.actual z| < C) :
    ∀ L₀ : ℝ, (∀ z ∈ closedStrip T.chart R, |traceValue data z| < L₀) →
      (∀ p, σ.factor * traceValue P.actual p ≤ L₀) →
      (∀ p : S × Icc (0:ℝ) 1, p.2.val = 0 → |traceValue P.actual p| < L₀) →
      ∃ I : BandedInsertion T P hR k Δ α m C ε cap H,
        ∀ p ∈ T.band P I.W, σ.factor * traceValue I.result p ≤ L₀ := by
  intro L₀ hF hG hG₀
  obtain ⟨W,hw,hW,_,hstep⟩ := h.protected_insertion hs T P hR hD hΔ
  obtain ⟨δ,hδ,hneg,hshield⟩ := hs.fixed_shield ht hw
  have hD₀ := P.scale_pos.trans P.scale_lt
  obtain ⟨r,d,l,u,L,hd,_,hins⟩ := hstep δ hδ cap hcap ε hε m C hm hgap hmarg htr
    (fun p hl hu => P.trace_closed p (by linarith) (by linarith) hl hu hpr)
  have hF' (p : S × Icc (-R) R) (_ : 0 ≤ compactTime p) :
      |traceValue data (compactMap T.chart p)| < L₀ :=
    hF _ ⟨(p.2.val,p.1),⟨p.2.property,mem_univ _⟩,rfl⟩
  obtain ⟨A,_,hA⟩ := T.signed_cap P (neg_lt_neg hR) hR (by linarith) (by linarith)
    (h.trapped hs) hF' hG hG₀
  obtain ⟨result,hi⟩ := hins (max L A) (le_max_left _ _)
  refine ⟨⟨result,W,δ,r,d,l,u,max L A,⟨hw,hW⟩,hd,ht,hi,
    hi.search_band hs ht hw hW hδ hneg hh (hshield _ le_rfl),
    hi.band_control ht hW hm hα hc⟩,?_⟩
  intro p hp
  obtain ⟨hDr,hrR⟩ := hi.size
  have hsub : T.band P W ⊆ openStrip T.chart r :=
    fun _ h' => FaceTube.band_open (hrR.trans hR) (by linarith) (by linarith) h'
  obtain ⟨hl,ho,hu,_⟩ := hi.interpolation
  exact hi.insertion.signed_cap (neg_lt_neg hrR) hrR
    (hA d l u (max L A) hi.narrow.1 hl ho hu (le_max_right _ _)) (hsub hp) hp.2.1

end JSPPenrose.FixedProfileJet.ExhaustionData
