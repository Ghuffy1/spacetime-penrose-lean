import JSPPenrose.HorizonFaceChart

/-! A transverse nonnegative defining function fixes the inward orientation on all nearby faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Patch.Chart

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}
local notation "C" => extChartAt (𝓡∂ 3) o
open BoundaryPoint


variable {f : X → ℝ}

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma pull_eq {a : E → ℝ} (he : a =ᶠ[𝓝[U] (C o)] f ∘ (C).symm) :
    f =ᶠ[𝓝 o] a ∘ C := by
  filter_upwards [(into o).eventually he,extChartAt_source_mem_nhds (I := 𝓡∂ 3) o]
    with y hy hs
  rw [Function.comp_apply,hy,Function.comp_apply,(C).left_inv hs]

theorem simple (ho : o ∈ (𝓡∂ 3).boundary X)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hz : ∀ᶠ y in 𝓝 o, y ∈ (𝓡∂ 3).boundary X → f y = 0) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ ∀ᶠ y in 𝓝 o, f y = A.t (C y) * a (C y) := by
  obtain ⟨g,hg,he⟩ := extend_local (o := o) (Eventually.of_forall hf)
  have ht : ∀ᶠ z in 𝓝[U] (C o), A.t z = 0 → g z = 0 := by
    filter_upwards [he,(out o).eventually hz,extChartAt_target_mem_nhdsWithin
      (I := 𝓡∂ 3) o] with y hy h hs
    intro h0
    rw [hy,Function.comp_apply]
    apply h
    rwa [edge ((C).map_target hs),(C).right_inv hs]
  have hx : ∀ᶠ z in 𝓝 (C o), A.t z = 0 → g z = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp ht] with y hy
    intro ht
    exact hy (by rw [← half]; exact ht.ge) ht
  obtain ⟨a,ha,_,hh⟩ := A.simple (center ho) (Eventually.of_forall fun _ => hg.contDiffAt) hx
  refine ⟨a,ha,?_⟩
  filter_upwards [pull_eq he,(continuousAt_extChartAt (I := 𝓡∂ 3) o).eventually hh] with y hy hm
  exact hy.trans hm

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma on_derivative {a : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : Coordinate C x) (hx : A.t (C x) = 0)
    (he : ∀ᶠ y in 𝓝 x, f y = A.t (C y) * a (C y)) (v : SpatialTangent x) :
    δ f x v = A.t (diff C x v) * a (C x) := by
  have he' : f =ᶠ[𝓝 x] (A.t ∘ C) * (a ∘ C) := he
  have h : δ f x = δ ((A.t ∘ C) * (a ∘ C)) x := he'.mfderiv_eq
  have ht : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) A.t (C x) :=
    mdifferentiableAt_iff_differentiableAt.mpr A.t.differentiableAt
  have hu := hc.reg.mdifferentiableAt (by simp)
  have hv := ha.contDiffAt.comp_contMDiffAt hc.reg
  rw [h,mvfderiv_mul (ht.comp x hu) (hv.mdifferentiableAt (by simp)),add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mvfderiv_comp_apply x ht hu,
    mvfderiv_eq_fderiv,A.t.hasFDerivAt.fderiv]
  simp only [Function.comp_apply,hx,zero_mul,zero_add,diff,mul_comm]
  rfl

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
