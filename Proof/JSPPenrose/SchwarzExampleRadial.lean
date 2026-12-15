import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleHess
import JSPPenrose.CoulombPotential

/-! The radial derivative, gradient and Coulomb derivative on the model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}

open RestCorrection
set_option synthInstance.maxHeartbeats 150000

theorem dxInj (hp : p ∈ B.C) : Function.Injective (δ B.x p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra h
  have he := B.flat.metric.pos p v h
  simpa [B.inner p hp, hv] using he

theorem dxSurj (hp : p ∈ B.C) : Function.Surjective (δ B.x p) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(δ B.x p).toLinearMap) rfl).mp (B.dxInj hp)

theorem dxGrad (hp : p ∈ B.C) :
    δ B.x p (B.flat.gradient B.f p) = B.x p := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨v,rfl⟩ := B.dxSurj hp z
  rw [← B.inner p hp, B.flat.gradient_pairing, B.df]

theorem normGrad (hp : p ∈ B.C) : δ B.f p (B.flat.gradient B.f p) = ‖B.x p‖^2 := by
  rw [B.df,B.dxGrad hp,real_inner_self_eq_norm_sq]

theorem du (p : X) (v : SpatialTangent p) :
    δ B.u p v = -(‖B.x p‖⁻¹^3) * δ B.f p v := by
  let U : V → ℝ := fun z => 1 + ‖z‖⁻¹
  have h := ((hasDerivAt_inv (B.pos p).ne').comp_hasFDerivAt (B.x p)
    (radius_diff (B.pos p))).const_add 1
  have hd : HasFDerivAt U ((-(‖B.x p‖⁻¹ ^ 3)) • innerSL ℝ (B.x p)) (B.x p) := by
    convert h using 1
    · rfl
    rw [smul_smul]
    congr 1
    have := B.pos p
    field_simp
  change δ (U ∘ B.x) p v = _
  rw [mvfderiv_comp _ hd.differentiableAt.mdifferentiableAt
    (B.regular.mdifferentiable (by simp) _),mvfderiv_eq_fderiv,hd.fderiv,B.df]
  rfl

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
