import JSPPenrose.InsertedTaperLeaves

/-! Simultaneous choice of the smoothing parameter for the signed tests on the outer leaves and the one-sided trace estimate. -/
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
set_option maxHeartbeats 550000
variable {R α cap : ℝ}
open EmbeddedSurface



attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable [T2Space M] [SigmaCompactSpace M] [Nonempty S]

theorem SearchFace.ordered_band (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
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
        I.signed.OuterLevels ∧ ∀ p ∈ T.band P I.W, σ.factor * traceValue I.result p ≤ L₀ := by
  intro L₀ hF hG hG₀

  have hD₀ := P.scale_pos.trans P.scale_lt
  have hR₀ : 0 < R := by linarith
  obtain ⟨w,hw,_,_,hF₁⟩ := h.signed_interval hs T P (neg_lt_neg hR) hR (neg_lt_zero.mpr hR₀) hR₀ hΔ
  obtain ⟨W,hW,hW'⟩ := exists_between (lt_min hD₀ hw)
  obtain ⟨hWD,hWw⟩ := lt_min_iff.mp hW'
  obtain ⟨δ,hδ,hneg,hshield⟩ := hs.fixed_shield ht hW
  obtain ⟨v,hv,_,hrim⟩ :=
    h.rim_control hs T (neg_lt_neg hR) hR (neg_lt_zero.mpr hR₀) hR₀ hδ
  have hcut : 0 < min cap (min (W/2) (v/2)) := lt_min hcap (lt_min (by positivity) (by positivity))
  obtain ⟨r,d,l,u,L,hd,_,hd',hDr,hrR,hl,ho,hu,hL,hex⟩ :=
    h.controlled_insert hs T P hR hD hm hgap hcut hmarg hε htr
      (fun p h₁ h₂ => P.trace_closed p (by linarith) (by linarith) h₁ h₂ hpr)
  obtain ⟨hdc,hdv⟩ := lt_min_iff.mp hd'
  obtain ⟨hdW,hdv'⟩ := lt_min_iff.mp hdv
  obtain ⟨B₁,_,hB₁⟩ := hF₁ d hd
  have hF' (p : S × Icc (-R) R) (_ : 0 ≤ compactTime p) :
      |traceValue data (compactMap T.chart p)| < L₀ :=
    hF _ ⟨(p.2.val,p.1),⟨p.2.property,mem_univ _⟩,rfl⟩
  obtain ⟨A,_,hA⟩ := T.signed_cap P (neg_lt_neg hR) hR (by linarith) (by linarith)
    (h.trapped hs) hF' hG hG₀

  let scale := max L (max A (max B₁ (2/d)))
  have h₁ : L ≤ scale := le_max_left _ _
  have h₂ : A ≤ scale := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : B₁ ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : 2/d ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨result,hi,hb',hall⟩ := hex scale h₁
  have hE (p : S × Icc (-R) R) (hp : compactTime p ∈ Icc (0:ℝ) W) :
      signedLevel (T.blend P (neg_lt_neg hR) hR d l u scale) σ.factor compactTime p ∈
        Ioo (k-Δ/4) (Δ/4) :=
    hB₁ l u scale ho hu h₃ p ⟨hp.1,hp.2.trans hWw.le⟩
  have I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result := by
    refine ⟨⟨hDr,hrR⟩,⟨hd,by linarith⟩,⟨hl,ho,hu,h₄⟩,hi,hb',hall,?_,?_,?_⟩
    · intro p hp
      exact hi.unchanged (neg_lt_neg hrR) hrR hd ho hu h₄ (by linarith only [hd,hp])
    · intro p hp ht'
      exact hrim p hp ⟨ht'.1,ht'.2.trans (by linarith only [hdv'])⟩
    intro Ω hΩ
    exact hi.signed_leaves (neg_lt_neg hrR) hrR (by linarith) (by linarith) hW.le
      hs.negative hΔ hd hl ho (hL.trans_le h₁) hE hΩ
  refine ⟨⟨result,W,δ,r,d,l,u,scale,⟨hW,hWD⟩,hdc,ht,I,
    I.search_band hs ht hW hWD hδ hneg hh (hshield _ le_rfl),
    I.band_control ht hWD hm hα hc⟩,hE,?_⟩
  intro p hp
  have hsub : T.band P W ⊆ openStrip T.chart r :=
    fun _ h' => FaceTube.band_open (hrR.trans hR) (by linarith) (by linarith) h'
  exact hi.signed_cap (neg_lt_neg hrR) hrR
    (hA d l u scale hd hl ho hu h₂) (hsub hp) hp.2.1

end JSPPenrose.FixedProfileJet.ExhaustionData
