import JSPPenrose.AMRoundBoundary

/-! The intrinsic boundary metric is the round metric of radius twice the mass in angular variables. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace Classical

local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "V" => SpatialPoint
local notation "W" => SurfacePoint
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "δ" => mvfderiv (I:=𝓡 2)
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {d : SmoothInitialData X} {A : X → Kruskal.Space} {m : ℝ}

namespace Realizes

variable (h : Realizes d m A)

include h in
lemma seam_metric_pullback (p : BoundaryPoint X) (v w : TangentSpace I₂ p) :
    d.metric.inner p.val
      (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p v)
      (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p w) =
    Kruskal.bil m 0 (δ (seam A) p v) (δ (seam A) p w) := by
  obtain ⟨_,c,g,_,hc,hg,he,_,_,ht⟩ := h.boundary _ p.property
  have hj (u : SpatialTangent p.val) :
      δ₃ A p.val u = fderiv ℝ g (c p.val) (diff c p.val u) := by
    rw [mvfderiv,he.mfderiv_eq,mfderiv_comp p.val (hg.contMDiffAt.mdifferentiableAt (by simp))
      (hc.reg.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  have hv (u : TangentSpace I₂ p) :
      δ (seam A) p u = δ₃ A p.val (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p u) :=
    mvfderiv_comp_apply p (h.regular.mdifferentiable (by simp) p.val)
      (BoundaryPoint.inclusion_isSmoothEmbedding.contMDiff.mdifferentiable (by simp) p) u
  rw [hv,hv,hj,hj]
  exact (ht _ _).1

/-- The angular map pulls the round metric of radius `2*m` back to the
induced boundary metric. The angular derivatives here are taken in ambient ℝ³. -/
theorem angular_metric (p : BoundaryPoint X) (v w : TangentSpace I₂ p) :
    d.metric.inner p.val
      (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p v)
      (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p w) =
    (2*m)^2 * inner ℝ
      (δ (fun q : BoundaryPoint X => (h.angular q).val) p v)
      (δ (fun q : BoundaryPoint X => (h.angular q).val) p w) := by
  rw [h.seam_metric_pullback,h.angular_velocity,h.angular_velocity]
  rcases h.horizon_velocity p with hu|hu <;>
    simp [Kruskal.bil,Kruskal.pair,Kruskal.beta,SchwarzschildGraph.radiusOfNorm,hu]

/-- Positive definiteness of the spacelike metric excludes loss of angular rank. -/
theorem angular_injective (p : BoundaryPoint X) :
    Function.Injective (mfderiv I₂ I₂ h.angular p) := by
  letI : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp [SpatialPoint,SpatialIndex]⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hs : ContMDiff I₂ Iₑ ∞ (Subtype.val : SpatialUnitSphere → V) :=
    contMDiff_coe_sphere (n := 2)
  have hz : δ (fun q : BoundaryPoint X => (h.angular q).val) p v = 0 := by
    change δ ((Subtype.val : SpatialUnitSphere → V) ∘ h.angular) p v = 0
    rw [mvfderiv_comp_apply p (hs.mdifferentiable (by simp) _)
      (h.angular_smooth.mdifferentiable (by simp) p),hv,map_zero]
  have hi := BoundaryPoint.inclusion_isImmersion.mfderiv_injective (by simp) p
  by_contra hn
  have hne : mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p v ≠ 0 :=
    fun he => hn (hi (he.trans (map_zero _).symm))
  have ht := h.angular_metric p v v
  rw [hz,inner_zero_left,mul_zero] at ht
  exact (d.metric.pos p.val _ hne).ne' ht

end Realizes

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
