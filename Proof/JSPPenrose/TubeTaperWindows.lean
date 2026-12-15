import JSPPenrose.TubeCompactExtension

/-! Two scalar fields on the whole ambient manifold implementing the taper and the change of time. -/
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

def lapseWindow (t : ℝ) := (1-floorPenalty (8*t-6)) * floorPenalty (4*t-4)

theorem lapseWindow.smooth : ContDiff ℝ (⊤:ℕ∞) lapseWindow :=
  (contDiff_const.sub (floorPenalty_properties.1.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
    (floorPenalty_properties.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem lapseWindow.one (ht : t ∈ Icc (7/8 : ℝ) 1) : lapseWindow t = 1 := by
  unfold lapseWindow floorPenalty
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 8*t-6 by linarith [ht.1]),
    Real.smoothTransition.zero_of_nonpos (show 4*t-4 ≤ 0 by linarith [ht.2])]
  ring

theorem lapseWindow.off (ht : t ∉ Icc (3/4 : ℝ) (5/4)) : lapseWindow t = 0 := by
  unfold lapseWindow floorPenalty
  rcases lt_or_ge t (3/4) with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (show 8*t-6 ≤ 0 by linarith)]
    ring
  have hh := lt_of_not_ge (fun h' => ht ⟨h,h'⟩)
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 4*t-4 by linarith)]
  ring

theorem terminalWindow.off (ht : t ∉ Icc (3/4 : ℝ) (5/4)) : terminalWindow t - 1 = 0 := by
  apply sub_eq_zero.mpr
  rcases lt_or_ge t (3/4) with h|h
  · exact terminalWindow.at_left (by linarith)
  exact terminalWindow.at_right (le_of_not_gt (fun h' => ht ⟨h,h'.le⟩))

namespace FaceTube
variable (T : FaceTube X) (P : FaceProfile X σ D η)

def exitWindow (p : M) : ℝ :=
  1 + T.exitExtend P (fun z => terminalWindow z.2 - 1) p

def exitWeight (C : ℝ) (p : M) : ℝ :=
  T.exitExtend P (fun z => C * P.exitLapse z.1 * lapseWindow z.2) p

theorem window_target (hp : p ∈ T.chart.target) :
    T.exitWindow P p = terminalWindow (T.exit P p).2 := by
  rw [exitWindow,T.exitExtend_local P _ hp]
  ring

theorem weight_target (C : ℝ) (hp : p ∈ T.chart.target)
    (ht : (T.exit P p).2 ∈ Icc (7/8 : ℝ) 1) :
    T.exitWeight P C p = C * P.exitLapse (T.exit P p).1 := by
  rw [exitWeight,T.exitExtend_local P _ hp,lapseWindow.one ht,mul_one]

variable [CompactSpace S] [T2Space M]

theorem window_off (hr : r < T.width) (hD : 2*D < r)
    (hp : p ∉ closedStrip T.chart r) : T.exitWindow P =ᶠ[𝓝 p] fun _ => 1 := by
  have he := T.exitExtend_off P hr hD (g:=fun z => terminalWindow z.2 - 1)
    (fun _ ht => terminalWindow.off ht) hp
  filter_upwards [he] with z hz
  unfold exitWindow
  rw [hz,add_zero]

theorem window_smooth (hr : r < T.width) (hD : 2*D < r) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (T.exitWindow P) :=
  contMDiff_const.add (T.exitExtend_smooth P hr hD
    ((terminalWindow.smooth.contMDiff.comp contMDiff_snd).sub contMDiff_const)
    (fun _ ht => terminalWindow.off ht))

theorem weight_smooth (C : ℝ) (hr : r < T.width) (hD : 2*D < r) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (T.exitWeight P C) :=
  T.exitExtend_smooth P hr hD
    ((contMDiff_const.mul (P.exitLapse_smooth.comp contMDiff_fst)).mul
      (lapseWindow.smooth.contMDiff.comp contMDiff_snd))
    (fun _ ht => by simp only [Pi.mul_apply,Function.comp_apply,lapseWindow.off ht,mul_zero])

end FaceTube

end JSPPenrose.FixedProfileJet.ExhaustionData
