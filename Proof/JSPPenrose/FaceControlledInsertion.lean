import JSPPenrose.FaceAmbientControl

/-! Controlled insertion with trace allowance on the retained strip and arbitrary exterior metric tolerance. -/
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
variable [T2Space M] [Nonempty S]

variable [SigmaCompactSpace M]

open RestCorrection

theorem SearchFace.controlled_insert (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (P : FaceProfile (unshift N) σ D η)
    {R m : ℝ} [Fact (-R < R)] (hR : R < T.width) (hD : 2 * D < R)
    (hm : 0 < m) (hnative : m ≤ P.gap/4)
    {cap : ℝ} (hcap : 0 < cap)
    (hbase : ∀ z ∈ closedStrip T.chart R, m ≤ constraintMargin data z)
    {C ε : ℝ} (hε : 0 < ε)
    (hF : ∀ z ∈ closedStrip T.chart R, |traceValue data z| < C)
    (hG : ∀ p : S × Icc (-R) R, -P.depth p.1 ≤ compactTime p → compactTime p ≤ 0 →
      |traceValue P.outward p| < C) :
    ∃ r d l u L : ℝ, 0 < d ∧ d < r ∧ d < cap ∧ 2 * D < r ∧ r < R ∧
      1/2 < l ∧ l < u ∧ u < 1 ∧ 0 < L ∧
      ∀ scale, L ≤ scale → ∃ result : SmoothInitialData M,
        FaceInsertion T P (neg_lt_neg hR) hR r d l u scale m result ∧
        FaceBounds T P r C ε result ∧
        ∀ α : ℝ, 0 < α → α*C ≤ m/32 → ∀ p ∈ openStrip T.chart r,
          -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1 →
          α * |traceValue result p| ≤ constraintMargin result p / 4 := by

  obtain ⟨r,d,l,u,L,hd,hdr,hdc,hDr,hrR,hl,ho,hu,hL,hins⟩ :=
    h.insert hs T P hR hD hm hnative hcap hbase
  have hR₀ : 0 < R := hd.trans (hdr.trans hrR)
  have hF' (p : S × Icc (-R) R) (_ : 0 ≤ compactTime p) :
      |traceValue data (compactMap T.chart p)| < C :=
    hF _ ⟨(p.2.val,p.1),⟨p.2.property,mem_univ _⟩,rfl⟩
  obtain ⟨L',_,hc⟩ := T.blend_control P (neg_lt_neg hR) hR
    (neg_lt_zero.mpr hR₀) hR₀ (h.trapped hs) hF' hG hε
  refine ⟨r,d,l,u,max L L',hd,hdr,hdc,hDr,hrR,hl,ho,hu,hL.trans_le (le_max_left _ _),?_⟩
  intro scale hscale
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hscale
  obtain ⟨result,hi⟩ := hins scale hs₁
  have hb := hi.control (neg_lt_neg hrR) hrR (hc d l u scale hd hl ho hu hs₂)
  refine ⟨result,hi,hb,?_⟩
  intro α hα hC p hp hret
  have htr := mul_lt_mul_of_pos_left (hb.trace p hp hret) hα
  linarith only [htr,hC,hi.margin p hp hret]

end JSPPenrose.FixedProfileJet.ExhaustionData
