import JSPPenrose.InsertedTaperSlack

/-! An explicit leaf order across the time change, the seam and the outer edge of the band. -/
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

open ProductCollar
variable {R β α : ℝ} {V : Set M}
set_option maxHeartbeats 540000

variable [Fact (-R < R)] {hR : R < T.width} {δ : ℝ}

variable (I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)


variable [T2Space M] {B₀ a₀ : ℝ}

def SignedInsertion.OuterLevels (_I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result) :
    Prop :=
  ∀ p : S × Icc (-R) R, NormalCollarData.compactTime p ∈ Icc (0:ℝ) W →
    signedLevel (T.blend P (neg_lt_neg hR) hR d l u scale) σ.factor NormalCollarData.compactTime p ∈ Ioo (k-Δ/4) (Δ/4)

theorem SignedInsertion.taper_leaves (B₀ : ℝ)
    (hβ : 0 ≤ β) (hW₀ : 0 ≤ W) (hw : W < D)
    (hk : k < 0) (hΔ : 0 < Δ) (hE : I.OuterLevels)
    (hΩ : ∀ p ∈ Ω ∩ T.band P W, -P.depth (T.chart.symm p).2 < (T.chart.symm p).1) :
    SignedLeaves (I.taper β B₀) σ.factor (k-β) Δ Ω (T.band P W) := by
  have ha' := neg_lt_neg I.size.2
  have hb' := I.size.2
  have hb := hR
  have hD : D < r := by linarith only [hw,hW₀,I.size.1]
  have hW := hw.trans hD
  have hd := I.narrow.1
  have hl := I.interpolation.1
  have ho := I.interpolation.2.1
  have hs := I.scale_positive
  unfold SignedInsertion.OuterLevels at hE
  let A := compactInverse (left:= -R) (right:=R) T.chart
  have hband (p : M) (hp : p ∈ T.band P W) :
      p ∈ inverseStrip (left:= -R) (right:=R) T.chart ∧ NormalCollarData.compactTime (A p) = (T.chart.symm p).1 :=
    FaceTube.band_strip ha' hb' (hb'.trans hb) hD hW hp
  have hcont := compactInverse_smoothOn (left:= -R) (right:=R) T.chart T.backward
  refine ⟨P.leafOrder ∘ A,P.leafOrder_continuous.comp_continuousOn
    (hcont.continuousOn.mono (fun z hz => (hband z hz).1)),?_⟩
  intro p hp
  have hin := FaceTube.band_open (hb'.trans hb) hD hW hp.2
  obtain ⟨hf,he⟩ := hband p hp.2
  have ht := I.insertion.level ha' hb' hin hp.2.2.1 σ.factor (P.leafTest (A p)) (P.leafTest_smooth _)
  have h₁ := hf.2.1.trans_eq he.symm
  have h₂ := he.trans_lt hf.2.2
  obtain ⟨hv,hr⟩ := FaceTube.blend_test hk hΔ hd hl ho hs hE (A p) h₁ h₂
    ((hΩ p hp).trans_eq he.symm) (he.trans_le hp.2.2.2)
  have hc : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ A p :=
    hcont.contMDiffAt ((inverseStrip_isOpen T.chart).mem_nhds hf)
  let g := P.leafTest (A p) ∘ A
  have hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 g p :=
    ((P.leafTest_smooth _).contMDiffAt.comp p hc).of_le (by simp)
  have hh : lev result σ g p ∈ Icc (k-Δ/4) (Δ/4) := by
    change signedLevel result σ.factor (P.leafTest (A p) ∘ A) p ∈ _
    rw [← ht.1]
    exact Ioo_subset_Icc_self hv
  have hh' : (T.exitWindow P =ᶠ[𝓝 p] fun _ => 1) ∨
      (p ∈ I.terminalChart.chart.source ∧ ∀ᶠ z in 𝓝 p, g z = -(I.terminalChart.chart z).2) := by
    by_cases hx : (T.exit P p).2 ≤ 7/8
    · exact .inl (T.window_early P hp.2.1 hx)
    have hhx := lt_of_not_ge hx
    have hz : NormalCollarData.compactTime (A p) < 0 := by
      rw [he,T.exit_location P]
      exact mul_neg_of_neg_of_pos (by linarith) (P.depth_pos _)
    refine .inr ⟨(T.exitPart_mem P).mpr ⟨hp.2.1,hhx,T.exit_below P (hΩ p hp)⟩,?_⟩
    filter_upwards [(inverseStrip_isOpen T.chart).eventually_mem hf] with z hu
    change P.leafTest (A p) (A z) = -(T.exit P z).2
    rw [FaceProfile.leafTest,ite_eq_left hz,T.exit_direct P hu]
    change NormalCollarData.compactTime (A z) / P.depth (A z).1 = -(NormalCollarData.compactTime (A z) * -(P.depth (A z).1)⁻¹)
    rw [mul_neg,neg_neg,div_eq_mul_inv]
  obtain ⟨G,hG,hvG,heG,hrG⟩ := (I.window_fits B₀).level_test
    (T.window_smooth P hR (I.size.1.trans I.size.2))
    (T.weight_smooth P B₀ hR (I.size.1.trans I.size.2))
    (T.interior hp.2.1) hg (ht.2.mp hr) hh hβ hh'
  refine ⟨G,hG,hvG,heG,?_⟩
  have hm := hc.continuousAt.eventually (P.leafTest_order (A p))
  have hedge (z : M) (hz : z ∈ inverseStrip (left:= -R) (right:=R) T.chart) :
      NormalCollarData.compactTime (A z) = (T.chart.symm z).1 := by
    change (projIcc (-R) R (Fact.out : -R < R).le (T.chart.symm z).1).val = _
    rw [projIcc_of_mem (Fact.out : -R < R).le ⟨hz.2.1.le,hz.2.2.le⟩]
  have hnear : ∀ᶠ z in 𝓝 p, -P.depth (A z).1 < NormalCollarData.compactTime (A z) := by
    have hlower := (P.depth_smooth.continuous.continuousAt.comp
      (continuous_fst.continuousAt.comp hc.continuousAt)).neg
    have hupper := NormalCollarData.compactTime_smooth.continuous.continuousAt.comp hc.continuousAt
    exact hlower.eventually_lt hupper ((hΩ p hp).trans_eq he.symm)
  filter_upwards [hrG,hm,hnear,(inverseStrip_isOpen T.chart).eventually_mem hf] with z hGz hz hg hu _
  refine ⟨fun _ hle => hGz.1.mp (hz.1.mp hle),fun hle => hGz.2.mp (hz.2.mp ?_)⟩
  by_cases hq : NormalCollarData.compactTime (A z) ≤ W
  · rw [hedge z hu] at hq hg
    exact hle ⟨hu.1,hg.le,hq⟩
  have hlt := (he.trans_le hp.2.2.2).trans_lt (lt_of_not_ge hq)
  rw [P.leafOrder_nonneg (hW₀.trans (le_of_not_ge hq))]
  unfold FaceProfile.leafOrder
  exact (add_le_of_nonpos_left (min_le_right _ _)).trans
    (max_le hlt.le (hW₀.trans (le_of_not_ge hq)))

end JSPPenrose.FixedProfileJet.ExhaustionData
