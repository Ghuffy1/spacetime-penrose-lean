import JSPPenrose.TubeTimeCompression

/-! Compression in the time coordinate and the velocity of the reparametrized normal curve. -/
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






variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {v : ℝ} {hv : 0 < v}

def timeStripMap (v : ℝ) (hv : 0 < v) :
    OpenPartialHomeomorph (ℝ × S) (ℝ × S) :=
  (bendChart v hv).prod (OpenPartialHomeomorph.refl S)

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
theorem timeStripMap_fwd :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (timeStripMap (S:=S) v hv) (timeStripMap (S:=S) v hv).source :=
  ((timeBend_smooth v).contMDiff.contMDiffOn (s:=univ)).prodMap
    ((show ContMDiff (𝓡 2) (𝓡 2) ∞ (id : S → S) from contMDiff_id).contMDiffOn (s:=univ))

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
theorem timeStripMap_back :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (timeStripMap (S:=S) v hv).symm (timeStripMap (S:=S) v hv).target :=
  (timeUnbend_smooth v).contMDiffOn.prodMap
    ((show ContMDiff (𝓡 2) (𝓡 2) ∞ (id : S → S) from contMDiff_id).contMDiffOn (s:=univ))

omit [CompactSpace S] in
theorem FaceTube.bend_velocity (T : FaceTube X) (hv : 0 < v) (z : S) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => T.chart (timeBend v t,z)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X.value z)) := by
  let γ : ℝ → M := fun t => T.chart (t,z)
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γ (timeBend v 0)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X.value z)) := by
    rw [timeBend_zero]
    exact T.velocity z
  have ht : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (timeBend v) 0 (1 : ℝ →L[ℝ] ℝ) := by
    rw [hasMFDerivAt_iff_hasFDerivAt]
    have hl : (1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ) := by
      ext
      simp
    rw [hl]
    exact (timeBend_derivative hv).hasFDerivAt
  have hh := hγ.comp 0 ht
  exact hh

end JSPPenrose.FixedProfileJet.ExhaustionData
