import JSPPenrose.SearchOffsetTrace

/-! The whole retained time interval has the native trace, including the seam and terminal face. -/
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

attribute [local instance] faceProfileInterval faceProfileAtlas faceProfileSmooth
variable (P : FaceProfile X σ D η)

theorem FaceProfile.trace_retained (p : S × Icc a b)
    (ha : a < -D) (hb : 0 < b)
    (hl : -P.depth p.1 ≤ compactTime p) (hu : compactTime p ≤ 0) :
    traceValue P.outward p = traceValue P.actual (P.toNative p) := by
  let γ : ℝ → S × Icc a b := fun t => (p.1,projIcc a b (Fact.out : a < b).le t)
  have hγ : Continuous γ := continuous_const.prodMk continuous_projIcc
  have hγ₀ : γ (compactTime p) = p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (projIcc a b (Fact.out : a < b).le (compactTime p)).val = compactTime p
    rw [projIcc_of_mem (Fact.out : a < b).le (show compactTime p ∈ Icc a b from p.2.property)]
  have hn : Continuous (P.toNative (a:=a) (b:=b)) := by
    have hx : Continuous (fun q : S × Icc a b => compactTime q * P.weight q.1) :=
      compactTime_smooth.continuous.mul (P.weight_smooth.continuous.comp continuous_fst)
    have ht : Continuous (fun q : S × Icc a b =>
        projIcc 0 1 (show (0:ℝ) ≤ 1 by norm_num) (compactTime q * P.weight q.1)) :=
      continuous_projIcc.comp hx
    exact continuous_fst.prodMk ht
  have hc : IsClosed {t | traceValue P.outward (γ t) = traceValue P.actual (P.toNative (γ t))} :=
    isClosed_eq ((trace_continuous _).comp hγ) ((trace_continuous _).comp (hn.comp hγ))
  have hi : Ioo (-P.depth p.1) 0 ⊆ {t | traceValue P.outward (γ t) = traceValue P.actual (P.toNative (γ t))} := by
    intro t ht
    have h₁ := (ha.trans (neg_lt_neg (P.fits p.1))).trans ht.1
    have h₂ := ht.2.trans hb
    have he : (γ t).2.val = t := by
      change (projIcc a b (Fact.out : a < b).le t).val = t
      rw [projIcc_of_mem (Fact.out : a < b).le ⟨h₁.le,h₂.le⟩]
    have hm := P.toNative_mem (γ t) (h₁.trans_eq he.symm) (he.trans_lt h₂)
      (ht.1.trans_eq he.symm) (he.trans_lt ht.2)
    change traceValue P.outward (γ t) = traceValue P.actual (P.toNative (γ t))
    exact ((P.nativePatch (a:=a) (b:=b)).trace (q:=γ t) hm).symm
  have hm : compactTime p ∈ closure (Ioo (-P.depth p.1) 0) := by
    rw [closure_Ioo (neg_lt_zero.mpr (P.depth_pos p.1)).ne]
    exact ⟨hl,hu⟩
  have h := closure_minimal hi hc hm
  change traceValue P.outward (γ (compactTime p)) = traceValue P.actual (P.toNative (γ (compactTime p))) at h
  rwa [hγ₀] at h

omit [CompactSpace S] in
theorem FaceProfile.toNative_zero (p : S × Icc a b) (hp : compactTime p = 0) :
    (P.toNative p).2.val = 0 := by
  change (projIcc 0 1 (by norm_num : (0:ℝ) ≤ 1) (compactTime p * P.weight p.1)).val = 0
  rw [hp,zero_mul,projIcc_of_mem _ (show (0:ℝ) ∈ Icc 0 1 by norm_num)]

end JSPPenrose.FixedProfileJet.ExhaustionData
