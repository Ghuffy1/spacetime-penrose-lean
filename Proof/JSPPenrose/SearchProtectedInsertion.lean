import JSPPenrose.SearchTubeRim
import JSPPenrose.FaceOuterIdentity
import JSPPenrose.FaceControlledInsertion

/-! The signed band precedes the right-continuity tolerance and the choice of smoothing scale. -/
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

structure SignedInsertion (T : FaceTube X) (P : FaceProfile X σ D η)
    {R : ℝ} [Fact (-R < R)] (hR : R < T.width)
    (k W Δ δ m C ε r d l u scale : ℝ) (result : SmoothInitialData M) : Prop where
  size : 2*D < r ∧ r < R
  narrow : 0 < d ∧ 2*d < W
  interpolation : 1/2 < l ∧ l < u ∧ u < 1 ∧ 2/d ≤ scale
  insertion : FaceInsertion T P (neg_lt_neg hR) hR r d l u scale m result
  bounds : FaceBounds T P r C ε result
  allowance : ∀ α : ℝ, 0 < α → α*C ≤ m/32 → ∀ p ∈ openStrip T.chart r,
    -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1 →
    α * |traceValue result p| ≤ constraintMargin result p / 4
  unchanged : ∀ p, d ≤ (T.chart.symm p).1 → SameNear result data p
  rim : ∀ p ∈ T.chart.target, (T.chart.symm p).1 ∈ Icc (0:ℝ) (2*d) →
    signedLevel data σ.factor (collarTime T.chart) p < k+δ ∧
    mvfderiv (I:=𝓡∂ 3) (collarTime T.chart) p ≠ 0
  leaves : ∀ Ω : Set M,
    (∀ p ∈ Ω ∩ T.band P W, -P.depth (T.chart.symm p).2 < (T.chart.symm p).1) →
    SignedLeaves result σ.factor k Δ Ω (T.band P W)

variable [T2Space M] [Nonempty S] [SigmaCompactSpace M]

theorem SearchFace.protected_insertion (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (P : FaceProfile (unshift N) σ D η)
    {R : ℝ} [Fact (-R < R)] (hR : R < T.width) (hD : 2 * D < R)
    (hΔ : 0 < Δ) :
    ∃ W > (0:ℝ), W < D ∧ IsCompact (T.band P W) ∧
      ∀ δ > (0:ℝ), ∀ cap > (0:ℝ), ∀ ε > (0:ℝ), ∀ m C : ℝ,
        0 < m → m ≤ P.gap/4 →
        (∀ z ∈ closedStrip T.chart R, m ≤ constraintMargin data z) →
        (∀ z ∈ closedStrip T.chart R, |traceValue data z| < C) →
        (∀ p : S × Icc (-R) R, -P.depth p.1 ≤ compactTime p → compactTime p ≤ 0 →
          |traceValue P.outward p| < C) →
        ∃ r d l u L : ℝ, d < cap ∧ 0 < L ∧
          ∀ scale, L ≤ scale → ∃ result : SmoothInitialData M,
            SignedInsertion T P hR k W Δ δ m C ε r d l u scale result := by
  have hD₀ := P.scale_pos.trans P.scale_lt
  have hR₀ : 0 < R := by linarith
  obtain ⟨w,hw,_,_,hF⟩ := h.signed_interval hs T P (neg_lt_neg hR) hR (neg_lt_zero.mpr hR₀) hR₀ hΔ
  obtain ⟨W,hW,hW'⟩ := exists_between (lt_min hD₀ hw)
  obtain ⟨hWD,hWw⟩ := lt_min_iff.mp hW'
  refine ⟨W,hW,hWD,FaceTube.band_compact hR (by linarith) (by linarith),?_⟩
  intro δ hδ cap hcap ε hε m C hm hnative hbase hF' hG
  obtain ⟨v,hv,_,hrim⟩ :=
    h.rim_control hs T (neg_lt_neg hR) hR (neg_lt_zero.mpr hR₀) hR₀ hδ
  have ht : 0 < min cap (min (W/2) (v/2)) := lt_min hcap (lt_min (by positivity) (by positivity))
  obtain ⟨r,d,l,u,L,hd,_,hd',hDr,hrR,hl,ho,hu,hL,hex⟩ :=
    h.controlled_insert hs T P hR hD hm hnative ht hbase hε hF' hG
  obtain ⟨hdc,hdv⟩ := lt_min_iff.mp hd'
  obtain ⟨hdW,hdv'⟩ := lt_min_iff.mp hdv
  obtain ⟨A,_,hA⟩ := hF d hd
  refine ⟨r,d,l,u,max L (max A (2/d)),hdc,hL.trans_le (le_max_left _ _),?_⟩
  intro scale hscale
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hscale
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨result,hi,hb',hall⟩ := hex scale h₁
  refine ⟨result,⟨⟨hDr,hrR⟩,⟨hd,by linarith⟩,⟨hl,ho,hu,h₄⟩,hi,hb',hall,?_,?_,?_⟩⟩
  · intro p hp
    exact hi.unchanged (neg_lt_neg hrR) hrR hd ho hu h₄ (by linarith only [hd,hp])
  · intro p hp ht'
    exact hrim p hp ⟨ht'.1,ht'.2.trans (by linarith only [hdv'])⟩
  intro Ω hΩ
  exact hi.signed_leaves (neg_lt_neg hrR) hrR (by linarith) (by linarith) hW.le
    hs.negative hΔ hd hl ho (hL.trans_le h₁)
    (fun p hp => hA l u scale ho hu h₃ p ⟨hp.1,hp.2.trans hWw.le⟩) hΩ

end JSPPenrose.FixedProfileJet.ExhaustionData
