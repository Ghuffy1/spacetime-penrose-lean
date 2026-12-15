import JSPPenrose.FaceBlendMargin

/-! An ambient modification for a single smooth search face. The extended geometry beyond the retained graph carries no sign condition. -/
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

theorem SearchFace.insert (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (P : FaceProfile (unshift N) σ D η)
    {R m : ℝ} [Fact (-R < R)] (hR : R < T.width) (hD : 2 * D < R)
    (hm : 0 < m) (hnative : m ≤ P.gap/4)
    {cap : ℝ} (hcap : 0 < cap)
    (hbase : ∀ z ∈ closedStrip T.chart R, m ≤ constraintMargin data z) :
    ∃ r d l u L : ℝ, 0 < d ∧ d < r ∧ d < cap ∧ 2 * D < r ∧ r < R ∧
      1/2 < l ∧ l < u ∧ u < 1 ∧ 0 < L ∧
      ∀ scale, L ≤ scale → ∃ result : SmoothInitialData M,
        FaceInsertion T P (neg_lt_neg hR) hR r d l u scale m result := by
  have hR₀ : 0 < R := by linarith only [show -R < R from Fact.out]
  have hface (z : S) : m ≤ constraintMargin data (Y.map z) := by
    apply hbase
    exact ⟨(0,z),⟨⟨(neg_lt_zero.mpr hR₀).le,hR₀.le⟩,mem_univ _⟩,T.zero z⟩
  obtain ⟨d,l,u,L,hd,_,hdR,hdc,hl,ho,hu,hL,hgood⟩ :=
    h.smooth_seam hs T P (neg_lt_neg hR) hR (neg_lt_zero.mpr hR₀) hR₀ hm hface hnative hcap
  obtain ⟨r,hr,hrR⟩ := exists_between (max_lt hdR hD)
  have ⟨hdr,hDr⟩ := max_lt_iff.mp hr
  have hdepth (z : S) : P.depth z ≤ r/2 := by
    have hh : P.depth z < D := P.fits z
    linarith only [hDr,hh]
  refine ⟨r,d,l,u,max L (2/d),hd,hdr,hdc,hDr,hrR,hl,ho,hu,hL.trans_le (le_max_left _ _),?_⟩
  intro scale hscale
  obtain ⟨hsl,hss⟩ := max_le_iff.mp hscale
  have hg := hgood scale hsl
  have horiginal (p : S × Icc (-R) R) :
      m ≤ constraintMargin data (compactMap T.chart p) :=
    hbase _ ⟨(p.2.val,p.1),⟨p.2.property,mem_univ _⟩,rfl⟩
  have hbound := T.blend_margin P (neg_lt_neg hR) hR hd hl ho hu hss hm hnative horiginal hg
  have htrans := exists_variable_retained_transplant data T.chart T.forward T.backward
    T.width T.source (T.contains (neg_lt_neg hR) hR)
    r (hd.trans hdr) (neg_lt_neg hrR) hrR (hrR.trans hR)
    P.depth hdepth ((m/2)/4)
    (T.blend P (neg_lt_neg hR) hR d l u scale)
  have hin (p : S × Icc (-R) R) (hp : -P.depth p.1 ≤ compactTime p)
      (hp' : compactTime p < r) :
      (m/2)/4 ≤ constraintMargin (T.blend P (neg_lt_neg hR) hR d l u scale) p := by
    apply hbound p _ (hp'.trans hrR) hp
    linarith only [hp,hdepth p.1,hrR,hR₀]
  have hout (p : S × Icc (-R) R) (hp : 2*r/3 < compactTime p) :=
    T.outer_germ P (neg_lt_neg hR) hR hd ho hu hss p (by linarith only [hp,hdr])
  obtain ⟨result,hmargin,houtside,hinside⟩ := htrans hin
    (fun p hp => ⟨(hout p hp).metric.self_of_nhds,(hout p hp).tensor.self_of_nhds⟩)
  refine ⟨result,hmargin,?_,hinside⟩
  intro z hz
  have hgerm := houtside z hz
  exact ⟨hgerm.mono fun _ h' => h'.1,hgerm.mono fun _ h' => h'.2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
