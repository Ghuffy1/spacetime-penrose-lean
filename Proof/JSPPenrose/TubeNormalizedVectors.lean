import JSPPenrose.TubeUniformStrip

/-! Projection of the differential of the normalized coordinates and the exact range of their auxiliary times. -/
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

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable {R : ℝ} (T : FaceTube X) (P : FaceProfile X σ D η) (A : DepthClock P.depth)

open ProductCollar

namespace FaceTube
omit [CompactSpace S]
variable {x : ℝ × S}

theorem normalized_chart (hx : x ∈ (T.normalized P A).target) :
    (T.normalized P A).symm x ∈ T.chart.target := by
  rw [← T.normalized_source P A]
  exact (T.normalized P A).map_target hx

theorem normalized_times (hx : x ∈ (T.normalized P A).target)
    (ht : x.1 ∈ Icc (-1:ℝ) 0) :
    (T.exit P ((T.normalized P A).symm x)).2 ∈ Icc (0:ℝ) 1 := by
  let p := (T.normalized P A).symm x
  have hi : T.normalized P A p = x := (T.normalized P A).right_inv hx
  have h₁ := (T.normalized_depth P A p).1.mp (by rw [hi]; exact ht.1)
  have h₂ := (T.normalized_upper P A p le_rfl).mp (by rw [hi]; exact ht.2)
  change (T.exit P p).2 ∈ _
  rw [T.exit_time]
  exact ⟨div_nonneg (neg_nonneg.mpr h₂) (P.depth_pos _).le,
    (div_le_iff₀ (P.depth_pos _)).mpr (by linarith only [h₁])⟩

theorem normalized_base (hx : x ∈ (T.normalized P A).target) :
    (T.exit P ((T.normalized P A).symm x)).1 = x.2 := by
  have h := congrArg Prod.snd ((T.normalized P A).right_inv hx)
  exact h

theorem normalized_horizontal (hx : x ∈ (T.normalized P A).target) (v : ℝ × SurfacePoint) :
    (mfderiv (𝓡∂ 3) model (T.exit P) ((T.normalized P A).symm x)
      (mfderiv 𝓟₃ (𝓡∂ 3) (T.normalized P A).symm x v)).1 = v.2 := by
  let H := T.normalized P A
  have hm : H.symm x ∈ (T.exit P).source := by
    rw [T.exit_source]
    exact T.normalized_chart P A hx
  have he : (Prod.fst ∘ T.exit P) ∘ H.symm =ᶠ[𝓝 x] Prod.snd :=
    (H.open_target.eventually_mem hx).mono (fun _ hy => T.normalized_base P A hy)
  have hd := he.mfderiv_eq (I:=𝓟₃) (I':=𝓡 2)
  have hk := ((T.exit_smooth P).contMDiffAt
    ((T.exit P).open_source.mem_nhds hm)).mdifferentiableAt (by simp)
  have hc := ((T.normalized_back P A).contMDiffAt
    (H.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [mfderiv_comp x (mdifferentiableAt_fst.comp _ hk) hc,
    mfderiv_comp _ mdifferentiableAt_fst hk,mfderiv_fst,mfderiv_snd] at hd
  exact congrArg (fun d => d v) hd

end FaceTube

end JSPPenrose.FixedProfileJet.ExhaustionData
