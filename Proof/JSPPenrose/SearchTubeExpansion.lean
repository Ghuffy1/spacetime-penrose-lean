import JSPPenrose.FaceTubeLevels
import JSPPenrose.TimeExpansionStrip
import JSPPenrose.LevelExpansionShift

/-! The original signed expansion equals the search level on the zero leaf and stays in any prescribed open interval around it on a sufficiently small positive strip. -/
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

omit [CompactSpace S] in
theorem FaceTube.zero_normal (T : FaceTube X) (z : S) :
    mvfderiv (I:=𝓡∂ 3) (collarTime T.chart) (Y.map z) ≠ 0 ∧
    data.unitGradient (collarTime T.chart) (Y.map z) = X.value z := by
  have h := X.collarTime_gradient_at_zero T.chart (fun _ => 1) T.zero T.forward T.backward
    (fun x => by simpa only [one_smul] using T.velocity x) z (T.zero_mem z) one_pos
  exact ⟨h.2.1,h.2.2.2⟩

omit [CompactSpace S] in
theorem FaceTube.zero_expansion (T : FaceTube X) (σ : HorizonSign) (z : S) :
    signedLevel data σ.factor (collarTime T.chart) (Y.map z) = X.nullExpansion σ z := by
  have hz : Y.map z ∈ T.chart.target := T.zero z ▸ T.chart.map_source (T.zero_mem z)
  have hf := (collarTime_smooth T.chart T.backward).contMDiffAt
    (T.chart.open_target.mem_nhds hz)
  exact (X.nullExpansion_eq_levelExpansion _ _ hf (T.zero_normal z).1
    (Eventually.of_forall fun x => (T.zero_normal x).2) σ).symm

theorem FaceTube.compact_zero (T : FaceTube X) (ha : -T.width < a) (hb : b < T.width)
    (ha₀ : a < 0) (hb₀ : 0 < b) (σ : HorizonSign)
    (p : S × Icc a b) (hp : compactTime p = 0) :
    signedLevel (T.original ha hb) σ.factor compactTime p = X.nullExpansion σ p.1 ∧
      mvfderiv (I:=𝓡∂ 3) compactTime p ≠ 0 := by
  have h := T.original_level ha hb p (ha₀.trans_eq hp.symm) (hp.trans_lt hb₀) σ.factor
  have he : compactMap T.chart p = Y.map p.1 := by
    change T.chart (compactTime p,p.1) = _
    rw [hp,T.zero]
  rw [he,T.zero_expansion] at h
  exact ⟨h.1.symm,h.2.mp (T.zero_normal p.1).1⟩

variable [T2Space M]

theorem SearchFace.original_window (h : SearchFace N H) (hs : SignedSearch data B σ k μ H)
    (T : FaceTube (unshift N)) (ha : -T.width < a) (hb : b < T.width)
    (ha₀ : a < 0) (hb₀ : 0 < b)
    {V : Set ℝ} (hV : IsOpen V) (hk : k ∈ V) :
    ∃ W > (0:ℝ), W < b ∧ ∀ p : S × Icc a b, compactTime p ∈ Icc (0:ℝ) W →
      signedLevel (T.original ha hb) σ.factor compactTime p ∈ V := by
  let F := T.original ha hb
  let K := {p : S × Icc a b | 0 ≤ compactTime p}
  have hc : IsCompact K :=
    (isClosed_le continuous_const compactTime_smooth.continuous).isCompact
  have hn (p : S × Icc a b) (hp : p ∈ K) (h₀ : compactTime p ≤ 0) :
      ∀ᶠ q in 𝓝 p, signedLevel F σ.factor compactTime q ∈ V := by
    have ⟨he,hr⟩ := T.compact_zero ha hb ha₀ hb₀ σ p (le_antisymm h₀ hp)
    have hv : signedLevel F σ.factor compactTime p ∈ V := by
      rw [show F = T.original ha hb from rfl,he,h.expansion hs]
      exact hk
    exact (F.levelExpansion_smoothAt _ compactTime_smooth σ hr).continuousAt.eventually
      (hV.eventually_mem hv)
  obtain ⟨d,hd,hw⟩ := positive_sublevel_of_compact hc _ compactTime_smooth.continuous.continuousOn
    (fun q => signedLevel F σ.factor compactTime q ∈ V) hn
  obtain ⟨W,hW,hU⟩ := exists_between (lt_min hb₀ hd)
  exact ⟨W,hW,(lt_min_iff.mp hU).1,fun p hp => hw p hp.1 (hp.2.trans_lt (lt_min_iff.mp hU).2)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
