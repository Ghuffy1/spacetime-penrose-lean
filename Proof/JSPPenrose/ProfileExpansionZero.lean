import JSPPenrose.ProfileSeamRegular
import JSPPenrose.ProfileRelativeInterior

/-! The zero expansion on negative leaves extends to the seam and agrees there with the expansion computed using ordinary time. -/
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

set_option maxHeartbeats 380000

omit [CompactSpace S] in
theorem FaceProfile.negative_limit (p : S × Icc a b) (h₁ : a < 0) (h₂ : 0 < b)
    (hp : compactTime p = 0) (g : (S × Icc a b) → ℝ) (hg : ContinuousAt g p)
    (hz : ∀ q, a < compactTime q → compactTime q < b → -P.depth q.1 < compactTime q →
      compactTime q < 0 → g q = 0) : g p = 0 := by
  let γ : ℝ → S × Icc a b := fun t => (p.1,projIcc a b (Fact.out : a < b).le t)
  have hγ : Continuous γ := continuous_const.prodMk continuous_projIcc
  have hγ₀ : γ 0 = p := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change (projIcc a b (Fact.out : a < b).le 0).val = compactTime p
    rw [hp,projIcc_of_mem (Fact.out : a < b).le ⟨h₁.le,h₂.le⟩]
  have ht : Tendsto γ (𝓝[<] (0:ℝ)) (𝓝 p) := by
    have h := hγ.continuousAt (x := (0:ℝ))
    rw [ContinuousAt,hγ₀] at h
    exact h.mono_left nhdsWithin_le_nhds
  have he : (g ∘ γ) =ᶠ[𝓝[<] (0:ℝ)] fun _ => 0 := by
    have hh : ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 := self_mem_nhdsWithin
    filter_upwards [hh, (eventually_gt_nhds h₁).filter_mono nhdsWithin_le_nhds,
      (eventually_gt_nhds (neg_lt_zero.mpr (P.depth_pos p.1))).filter_mono nhdsWithin_le_nhds]
      with t ht ha' hl
    have he : compactTime (γ t) = t := by
      change (projIcc a b (Fact.out : a < b).le t).val = t
      rw [projIcc_of_mem (Fact.out : a < b).le ⟨ha'.le,(ht.trans h₂).le⟩]
    exact hz _ (ha'.trans_eq he.symm) (he.trans_lt (ht.trans h₂)) (hl.trans_eq he.symm) (he.trans_lt ht)
  exact tendsto_nhds_unique (hg.tendsto.comp ht) (tendsto_const_nhds.congr' he.symm)

theorem FaceProfile.outward_zero (p : S × Icc a b) (h₁ : a < 0) (h₂ : 0 < b)
    (hp : compactTime p = 0) :
    signedLevel P.outward σ.factor compactTime p = 0 := by
  rw [P.same_zero _ _ p h₁ h₂ hp]
  have hr := P.relative_regular_zero p h₁ h₂ hp
  refine P.negative_limit p h₁ h₂ hp _
    (((P.outward (a:=a) (b:=b)).levelExpansion_smoothAt _
      P.relative_smooth σ hr).continuousAt) ?_
  exact fun q l r hq hu => (P.relative_interior q l r hq hu).1

end JSPPenrose.FixedProfileJet.ExhaustionData
