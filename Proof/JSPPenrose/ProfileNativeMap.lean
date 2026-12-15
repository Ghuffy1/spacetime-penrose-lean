import JSPPenrose.ProfileRelativeTime
import JSPPenrose.ProfileNativeLevel

/-! On the retained interior the two representations of the collar agree to first order, including the spatial variation of the depth. -/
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

attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth

variable (P : FaceProfile X σ D η)
open ProductCollar
set_option maxHeartbeats 380000

def FaceProfile.direct : S × Icc a b → S × ℝ :=
  outwardCompactInclusion (collarLapse P.first P.second P.scale)
    (collarLapse_joint_smooth P.first P.second P.scale P.first_smooth P.second_smooth
      P.first_pos P.second_pos)
    (fun p => (collarLapse_positive P.first P.second P.scale P.scale_pos p).ne')

omit [CompactSpace S] in
theorem FaceProfile.native_value (p : S × Icc a b) (hp : p ∈ (P.toNative (a:=a) (b:=b)).source) :
    rechartedInclusion (P.toNative p) = P.direct p :=
  scaledProductCollar_recharted P.weight P.weight_smooth P.weight_ne
    (timeFirstInclusion p) hp.2

omit [CompactSpace S] in
theorem FaceProfile.native_time (p : S × Icc a b) (hp : p ∈ (P.toNative (a:=a) (b:=b)).source) :
    nativeTime (P.toNative p) = P.relativeTime p := by
  have he := congrArg Prod.snd (P.native_value p hp)
  change (P.toNative p).2.val = p.2.val * -(P.depth p.1)⁻¹ at he
  change -(P.toNative p).2.val = p.2.val / P.depth p.1
  rw [he,mul_neg,neg_neg,div_eq_mul_inv]

omit [CompactSpace S] in
theorem FaceProfile.native_vector (p : S × Icc a b) (hp : p ∈ (P.toNative (a:=a) (b:=b)).source)
    (v : SpatialTangent p) :
    mfderiv (𝓡∂ 3) model rechartedInclusion (P.toNative p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) P.toNative p v) = mfderiv (𝓡∂ 3) model P.direct p v := by
  let W := P.toNative (a:=a) (b:=b)
  have he : (rechartedInclusion ∘ W) =ᶠ[𝓝 p] P.direct :=
    (W.open_source.eventually_mem hp).mono (fun z hz => P.native_value z hz)
  have hder : mfderiv (𝓡∂ 3) model (rechartedInclusion ∘ W) p =
      mfderiv (𝓡∂ 3) model P.direct p := he.mfderiv_eq
  have hm : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) W p :=
    (P.toNative_smooth.contMDiffAt (W.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd : mfderiv (𝓡∂ 3) model (rechartedInclusion ∘ W) p =
      (mfderiv (𝓡∂ 3) model rechartedInclusion (W p)).comp
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) W p) :=
    mfderiv_comp p (rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)) hm
  change ((mfderiv (𝓡∂ 3) model rechartedInclusion (W p)).comp
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) W p)) v = _
  rw [← hd,hder]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
