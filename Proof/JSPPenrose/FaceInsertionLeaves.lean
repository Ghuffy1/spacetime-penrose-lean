import JSPPenrose.FaceBlendTest
import JSPPenrose.SupportSignedLeaves

/-! Signed leaf barriers in the ambient geometry, up to the outer edge of the protected band. -/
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

theorem FaceInsertion.signed_leaves (h : FaceInsertion T P ha hb r d l u scale m result)
    (ha' : a < -r) (hb' : r < b) (hD : D < r) (hW : W < r) (hW₀ : 0 ≤ W)
    (hk : k < 0) (hΔ : 0 < Δ)
    (hd : 0 < d) (hl : 1/2 < l) (ho : l < u) (hs : 0 < scale)
    (hE : ∀ p : S × Icc a b, compactTime p ∈ Icc (0:ℝ) W →
      signedLevel (T.blend P ha hb d l u scale) σ.factor compactTime p ∈ Ioo (k-Δ/4) (Δ/4))
    (hΩ : ∀ p ∈ Ω ∩ T.band P W, -P.depth (T.chart.symm p).2 < (T.chart.symm p).1) :
    SignedLeaves result σ.factor k Δ Ω (T.band P W) := by
  let A := compactInverse (left:=a) (right:=b) T.chart
  have hband (p : M) (hp : p ∈ T.band P W) :
      p ∈ inverseStrip (left:=a) (right:=b) T.chart ∧ compactTime (A p) = (T.chart.symm p).1 :=
    FaceTube.band_strip ha' hb' (hb'.trans hb) hD hW hp
  have hcont := compactInverse_smoothOn (left:=a) (right:=b) T.chart T.backward
  refine ⟨P.leafOrder ∘ A,P.leafOrder_continuous.comp_continuousOn
    (hcont.continuousOn.mono (fun z hz => (hband z hz).1)),?_⟩
  intro p hp
  have hin := FaceTube.band_open (hb'.trans hb) hD hW hp.2
  obtain ⟨hf,he⟩ := hband p hp.2
  have ht := h.level ha' hb' hin hp.2.2.1 σ.factor (P.leafTest (A p)) (P.leafTest_smooth _)
  have h₁ := hf.2.1.trans_eq he.symm
  have h₂ := he.trans_lt hf.2.2
  obtain ⟨hv,hr⟩ := FaceTube.blend_test hk hΔ hd hl ho hs hE (A p) h₁ h₂
    ((hΩ p hp).trans_eq he.symm) (he.trans_le hp.2.2.2)
  have hc : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ A p :=
    hcont.contMDiffAt ((inverseStrip_isOpen T.chart).mem_nhds hf)
  refine ⟨P.leafTest (A p) ∘ A,((P.leafTest_smooth _).contMDiffAt.comp p hc).of_le (by simp),
    ht.2.mp hr,?_,?_⟩
  · change signedLevel result σ.factor (P.leafTest (A p) ∘ A) p ∈ Icc (k-Δ/4) (Δ/4)
    rw [← ht.1]
    exact Ioo_subset_Icc_self hv
  have hm := hc.continuousAt.eventually (P.leafTest_order (A p))
  have hedge (z : M) (hz : z ∈ inverseStrip (left:=a) (right:=b) T.chart) :
      compactTime (A z) = (T.chart.symm z).1 := by
    change (projIcc a b (Fact.out : a < b).le (T.chart.symm z).1).val = _
    rw [projIcc_of_mem (Fact.out : a < b).le ⟨hz.2.1.le,hz.2.2.le⟩]
  have hnear : ∀ᶠ z in 𝓝 p, -P.depth (A z).1 < compactTime (A z) := by
    have hlower := (P.depth_smooth.continuous.continuousAt.comp
      (continuous_fst.continuousAt.comp hc.continuousAt)).neg
    have hupper := compactTime_smooth.continuous.continuousAt.comp hc.continuousAt
    exact hlower.eventually_lt hupper ((hΩ p hp).trans_eq he.symm)
  filter_upwards [hm,hnear,(inverseStrip_isOpen T.chart).eventually_mem hf] with z hz hg hu _
  refine ⟨fun _ hle => hz.1.mp hle,fun hle => hz.2.mp ?_⟩
  by_cases hq : compactTime (A z) ≤ W
  · rw [hedge z hu] at hq hg
    exact hle ⟨hu.1,hg.le,hq⟩
  have hlt := (he.trans_le hp.2.2.2).trans_lt (lt_of_not_ge hq)
  rw [P.leafOrder_nonneg (hW₀.trans (le_of_not_ge hq))]
  unfold FaceProfile.leafOrder
  exact (add_le_of_nonpos_left (min_le_right _ _)).trans
    (max_le hlt.le (hW₀.trans (le_of_not_ge hq)))

end JSPPenrose.FixedProfileJet.ExhaustionData
