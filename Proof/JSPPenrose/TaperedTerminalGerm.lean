import JSPPenrose.TaperedSearchBand

/-! The terminal neighborhood has the exact product fields on both sides of the slice, before taking the double. -/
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



open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {R α cap : ℝ} {V : Set M}

open EmbeddedSurface



variable {β L a₀ : ℝ} [Fact (-R < R)] {hw : R < T.width}
attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable [T2Space M]
variable (J : TaperedInsertion T σ D η hw k Δ a₀ m ε cap H)

open ProductCollar

namespace TaperedInsertion

def tube := T.translate σ J.shift.r
def profile := J.shift.P
def coords := J.tube.exit J.profile

theorem near_end (hp : p ∈ T.chart.target) (ht : (J.coords p).2 = 1) :
    ∀ᶠ q in 𝓝 p, J.result.secondFundamentalForm q = 0 ∧
      ∀ v w : SpatialTangent q, J.result.metric.inner q v w =
        J.profile.exitLapse (J.coords q).1 ^ 2 *
          (mfderiv (𝓡∂ 3) model J.coords q v).2 * (mfderiv (𝓡∂ 3) model J.coords q w).2 +
        J.profile.exitMetric (J.coords q).1 (mfderiv (𝓡∂ 3) model J.coords q v).1
          (mfderiv (𝓡∂ 3) model J.coords q w).1 := by
  have h := (J.terminal hp ht).2
  have hg := J.shift.localData.signed.exit_germ hp
    (show (J.coords p).2 ∈ Ioc (7/8:ℝ) 1 by rw [ht]; norm_num)
  filter_upwards [h.metric,h.tensor,hg] with q hu hv hx
  rw [hu,hv]
  exact hx

end TaperedInsertion

end JSPPenrose.FixedProfileJet.ExhaustionData
