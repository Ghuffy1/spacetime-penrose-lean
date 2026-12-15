import JSPPenrose.TubeTaperWindows
import JSPPenrose.InsertedTerminalChart

/-! Compactness of the front yields a single scale. The taper has the needed local formulas on every part of the retained sheet. -/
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


variable {B₀ : ℝ}

theorem FaceProfile.exit_scale (P : FaceProfile X σ D η) (hm : 0 < m) :
    ∃ B₀ : ℝ, ∀ z : S, 4 ≤ (m/8) * (B₀ * P.exitLapse z) := by
  have hp (z : S) : 0 < m/8 * P.exitLapse z := mul_pos (by positivity) (P.exitLapse_pos z)
  have hc : Continuous (fun z => 4 / (m/8 * P.exitLapse z)) :=
    continuous_const.div (continuous_const.mul P.exitLapse_smooth.continuous)
      (fun z => (hp z).ne')
  obtain ⟨A,hA⟩ := (isCompact_range hc).bddAbove
  refine ⟨A,fun z => ?_⟩
  have he := (div_le_iff₀ (hp z)).mp (hA (show 4 / (m/8 * P.exitLapse z) ∈
    Set.range (fun y => 4 / (m/8 * P.exitLapse y)) from ⟨z,rfl⟩))
  linarith only [he]

namespace FaceTube
variable (T : FaceTube X) (P : FaceProfile X σ D η)

omit [CompactSpace S] in
theorem window_early (hp : p ∈ T.chart.target) (ht : (T.exit P p).2 ≤ 7/8) :
    T.exitWindow P =ᶠ[𝓝 p] fun _ => 1 := by
  have hv : p ∈ (T.exit P).source := by rw [T.exit_source]; exact hp
  have hn := ((T.exit P).continuousAt hv).snd
  have hl := hn.eventually (gt_mem_nhds (show (T.exit P p).2 < 57/64 by linarith))
  filter_upwards [T.chart.open_target.eventually_mem hp,hl] with z hz h
  exact (T.window_target P hz).trans (terminalWindow.at_left (le_of_lt h))

omit [CompactSpace S] in
theorem window_end (hp : p ∈ T.chart.target) (ht : (T.exit P p).2 = 1) :
    T.exitWindow P =ᶠ[𝓝 p] fun _ => 0 := by
  have hv : p ∈ (T.exit P).source := by rw [T.exit_source]; exact hp
  have hn := ((T.exit P).continuousAt hv).snd
  have hl := hn.eventually (Ioo_mem_nhds (show 61/64 < (T.exit P p).2 by linarith)
    (show (T.exit P p).2 < 9/8 by linarith))
  filter_upwards [T.chart.open_target.eventually_mem hp,hl] with z hz h
  exact (T.window_target P hz).trans (terminalWindow.at_end (Ioo_subset_Icc_self h))

omit [Fact (-R < R)] in
theorem window_exterior [T2Space M] (hR : R < T.width) (hD : 2*D < R)
    (hT : T.Represents A) (hp : p ∉ A) : T.exitWindow P =ᶠ[𝓝 p] fun _ => 1 := by
  by_cases h : p ∈ closedStrip T.chart R
  · have hu := ((mem_closedStrip_iff T.chart T.width R T.source hR p).mp h).1
    have he := lt_of_not_ge (fun hz => hp ((hT.side _ hu).mpr hz))
    apply T.window_early P hu
    rw [T.exit_time]
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le)
      (P.depth_pos _).le).trans (by norm_num)
  exact T.window_off P hR hD h

end FaceTube

include I in
theorem SignedInsertion.window_fits (B₀ : ℝ) :
    I.terminalChart.Fits B₀ (T.exitWindow P) (T.exitWeight P B₀) := by
  constructor
  · intro p hp
    exact T.window_target P ((T.exitPart_mem P).mp hp).1
  intro p hp
  obtain ⟨hx,ht⟩ := (T.exitPart_mem P).mp hp
  exact T.weight_target P B₀ hx (Ioo_subset_Icc_self ht)

end JSPPenrose.FixedProfileJet.ExhaustionData
