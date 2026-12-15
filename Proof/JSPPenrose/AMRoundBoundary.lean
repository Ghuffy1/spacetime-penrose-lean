import JSPPenrose.KruskalOriginalRigidity
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Tangential velocities on the Schwarzschild horizon, including the bifurcation sphere. -/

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

/-- Restriction of the spacetime realization to the original boundary. -/
def seam (A : X → Kruskal.Space) : BoundaryPoint X → Kruskal.Space :=
  A ∘ Subtype.val

variable (h : Realizes d m A)

/-- The angular projection takes values in the ordinary unit sphere. -/
def angular (h : Realizes d m A) (p : BoundaryPoint X) : SpatialUnitSphere :=
  ⟨(A p.val).2, by
    rw [mem_sphere,dist_zero_right]
    exact (h.boundary _ p.property).1.2.2.2⟩

@[simp] lemma angular_val (p : BoundaryPoint X) : (h.angular p).val = (A p.val).2 := rfl

include h in
lemma seam_smooth : ContMDiff I₂ 𝓘(ℝ,Kruskal.Space) ∞ (seam A) :=
  h.regular.comp BoundaryPoint.inclusion_isSmoothEmbedding.contMDiff

lemma angular_smooth : ContMDiff I₂ I₂ ∞ h.angular := by
  letI : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp [SpatialPoint,SpatialIndex]⟩
  have hs : ContMDiff I₂ Iₑ ∞ (fun p : BoundaryPoint X => (A p.val).2) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) V).contDiff.contMDiff.comp h.seam_smooth
  exact hs.codRestrict_sphere (n := 2) (fun p => (h.angular p).property)

private lemma tangent_min {Y : Type*} [TopologicalSpace Y] [ChartedSpace W Y]
    {f : Y → ℝ} {p : Y} (hp : ∀ q, f p ≤ f q) (v : TangentSpace I₂ p) :
    δ f p v = 0 := by
  let c := chartAt W p
  have hs : p ∈ c.source := mem_chart_source W p
  have hm : IsLocalMin (f ∘ c.symm) (c p) := by
    apply Eventually.of_forall
    intro q
    change f (c.symm (c p)) ≤ f (c.symm q)
    rw [c.left_inv hs]
    exact hp _
  unfold mvfderiv mfderiv
  split
  · rw [modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    change fderiv ℝ (f ∘ c.symm) (c p) _ = 0
    rw [hm.fderiv_eq_zero]
    rfl
  · rfl

include h in
private lemma seam_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Kruskal.Space →L[ℝ] E) (p : BoundaryPoint X) (v : TangentSpace I₂ p) :
    δ (P ∘ seam A) p v = P (δ (seam A) p v) := by
  rw [mvfderiv_comp_apply p P.hasFDerivAt.differentiableAt.mdifferentiableAt
    (h.seam_smooth.mdifferentiable (by simp) p),mvfderiv_eq_fderiv,P.hasFDerivAt.fderiv]
  rfl

include h in
/-- At a horizon point at least one null coordinate is extremal on the
whole boundary. Its tangential differential vanishes, also at a branch change. -/
theorem horizon_velocity (p : BoundaryPoint X) :
    (∀ v, (δ (seam A) p v).1.1 = 0) ∨ (∀ v, (δ (seam A) p v).1.2 = 0) := by
  rcases mul_eq_zero.mp (h.boundary _ p.property).1.2.2.1 with hu|hv
  · left
    let P : Kruskal.Space →L[ℝ] ℝ :=
      -((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) V))
    have hm (q : BoundaryPoint X) : (P ∘ seam A) p ≤ (P ∘ seam A) q := by
      change -(A p.val).1.1 ≤ -(A q.val).1.1
      rw [hu,neg_zero]
      exact neg_nonneg.mpr (h.boundary _ q.property).1.1
    intro v
    have hz := tangent_min hm v
    rw [h.seam_deriv] at hz
    exact neg_eq_zero.mp hz
  · right
    let P : Kruskal.Space →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) V)
    have hm (q : BoundaryPoint X) : (P ∘ seam A) p ≤ (P ∘ seam A) q := by
      change (A p.val).1.2 ≤ (A q.val).1.2
      rw [hv]
      exact (h.boundary _ q.property).1.2.1
    intro v
    exact (h.seam_deriv P p v).symm.trans (tangent_min hm v)

lemma angular_velocity (p : BoundaryPoint X) (v : TangentSpace I₂ p) :
    δ (fun q : BoundaryPoint X => (h.angular q).val) p v = (δ (seam A) p v).2 :=
  h.seam_deriv (ContinuousLinearMap.snd ℝ (ℝ × ℝ) V) p v

end Realizes

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
