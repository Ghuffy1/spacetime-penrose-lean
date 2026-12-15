import JSPPenrose.TubeExitRegion

/-! A smooth field supported in an interior segment of the normal tube extends to zero outside the tube. -/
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

namespace FaceTube
variable (T : FaceTube X) (P : FaceProfile X σ D η)

open Classical in
def exitExtend (g : S × ℝ → ℝ) (p : M) :=
  if p ∈ T.chart.target then g (T.exit P p) else 0

theorem exitExtend_local (g : S × ℝ → ℝ) (hp : p ∈ T.chart.target) :
    T.exitExtend P g p = g (T.exit P p) := by
  simp only [exitExtend,ite_eq_left hp]

theorem exit_support (hr : r < T.width) (hD : 2*D < r)
    (hp : p ∈ T.chart.target) (ht : (T.exit P p).2 ∈ Icc (3/4 : ℝ) (5/4)) :
    p ∈ closedStrip T.chart r := by
  have hd := P.depth_pos (T.chart.symm p).2
  have hl : P.depth (T.chart.symm p).2 < D := P.fits _
  refine (mem_closedStrip_iff T.chart T.width r T.source hr p).mpr ⟨hp,?_,?_⟩
  · rw [T.exit_location P]
    linarith only [hl,hD,hd,mul_le_mul_of_nonneg_right ht.2 hd.le]
  · rw [T.exit_location P]
    linarith only [hl,hD,hd,mul_le_mul_of_nonneg_right ht.1 hd.le]

variable [T2Space M] [CompactSpace S]
variable {g : S × ℝ → ℝ}

theorem exitExtend_off (hr : r < T.width) (hD : 2*D < r)
    (hz : ∀ z : S × ℝ, z.2 ∉ Icc (3/4 : ℝ) (5/4) → g z = 0)
    (hp : p ∉ closedStrip T.chart r) : T.exitExtend P g =ᶠ[𝓝 p] fun _ => 0 := by
  have hc := (closedStrip_isCompact T.chart T.width r T.source hr).isClosed
  filter_upwards [hc.isOpen_compl.eventually_mem hp] with q hq
  unfold exitExtend
  split
  · rename_i hu
    exact hz _ (fun ht => hq (T.exit_support P hr hD hu ht))
  · rfl

theorem exitExtend_smooth (hr : r < T.width) (hD : 2*D < r)
    (hg : ContMDiff model 𝓘(ℝ,ℝ) ∞ g)
    (hz : ∀ z : S × ℝ, z.2 ∉ Icc (3/4 : ℝ) (5/4) → g z = 0) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (T.exitExtend P g) := by
  intro p
  by_cases hp : p ∈ T.chart.target
  · have he : T.exitExtend P g =ᶠ[𝓝 p] g ∘ T.exit P :=
      (T.chart.open_target.eventually_mem hp).mono (fun _ h => T.exitExtend_local P g h)
    have hx : ContMDiffAt (𝓡∂ 3) model ∞ (T.exit P) p := (T.exit_smooth P).contMDiffAt
      (by rw [T.exit_source]; exact T.chart.open_target.mem_nhds hp)
    exact (hg.contMDiffAt.comp p hx).congr_of_eventuallyEq he
  exact contMDiffAt_const.congr_of_eventuallyEq (T.exitExtend_off P hr hD hz
    (fun h => hp (((mem_closedStrip_iff T.chart T.width r T.source hr p).mp h).1)))

end FaceTube

end JSPPenrose.FixedProfileJet.ExhaustionData
