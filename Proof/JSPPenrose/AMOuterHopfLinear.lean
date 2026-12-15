import JSPPenrose.AMOuterHopfTilt
import JSPPenrose.AMOuterHopfProjection

/-! Signed expansion of small tilted level sets is controlled linearly by height and tilt near a marginal boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Hopf

theorem choose_height (D : SmoothInitialData M) (z : BoundaryPoint M) :
    ∃ f : M → ℝ, BoundaryHeight D f ∧ ∀ᶠ y in 𝓝 z.val, BoundaryPoint.height z y ≤ f y := by
  obtain ⟨u,hu⟩ := boundary_height D
  let b : SmoothBumpFunction (𝓡∂ 3) z.val := Classical.choice inferInstance
  have hh := boundaryHeightBump_smooth z b
  refine ⟨fun y => u y + boundaryHeightBump z b y,⟨hu.smooth.add hh,
    fun y => add_nonneg (hu.nonneg _) (boundaryHeightBump_nonnegative z b y),?_,?_⟩,?_⟩
  · intro w
    rw [hu.vanish,boundaryHeightBump_boundary,add_zero]
  · intro w
    rw [mvfderiv_fun_add (hu.smooth.mdifferentiable (by simp) w.val)
      (hh.mdifferentiable (by simp) w.val),add_apply]
    exact add_pos_of_pos_of_nonneg (hu.speed w) (D.boundaryHeightBump_inward_nonnegative z b w)
  filter_upwards [b.eventuallyEq_one] with y hy
  rw [boundaryHeightBump,hy,Pi.one_apply,one_mul]
  exact le_add_of_nonneg_left (hu.nonneg _)

theorem linear_of_retract (z : BoundaryPoint M) {w : ℝ × M → ℝ}
    (hw : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡∂ 3)) 𝓘(ℝ,ℝ) ∞ w (0,z.val))
    (hh : ∀ᶠ y in 𝓝 z.val, BoundaryPoint.height z y ≤ f y)
    (hz : ∀ᶠ y in 𝓝 z.val, y ∈ (𝓡∂ 3).boundary M → w (0,y) = 0) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 ((0:ℝ),z.val), w x ≤ C * (|x.1| + f x.2) := by
  obtain ⟨C,hC,U,hU,hl⟩ := chart_lip hw
  obtain ⟨hr,he⟩ := retract_properties z
  have ht : Tendsto (fun x : ℝ × M => x.2) (𝓝 (0,z.val)) (𝓝 z.val) := continuous_snd.tendsto _
  have hc : Tendsto (fun x : ℝ × M => ((0:ℝ),retract z x.2)) (𝓝 (0,z.val)) (𝓝 (0,z.val)) :=
    tendsto_const_nhds.prodMk_nhds (hr.comp ht)
  refine ⟨C,hC,?_⟩
  filter_upwards [hU,hc.eventually (eventually_mem_set.mpr hU),ht.eventually he,
    ht.eventually hh,(hr.comp ht).eventually hz] with x hx hy he' hf hz'
  have hv := hl x hx (0,retract z x.2) hy
  dsimp only [Function.comp_apply] at hz' hv
  rw [hz' he'.1,sub_zero,he'.2,Real.dist_eq,sub_zero] at hv
  exact (le_abs_self _).trans (hv.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right ((BoundaryPoint.height_nonneg _ _).trans hf))
      (hf.trans (le_add_of_nonneg_left (abs_nonneg _)))) hC.le))

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}

theorem assigned_near (D : SmoothInitialData M) (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (z : BoundaryPoint M) : ∀ᶠ y in 𝓝 z.val, y ∈ (𝓡∂ 3).boundary M →
      y ∈ assigned (B (ConnectedComponents.mk z)) B := by
  let σ := B (ConnectedComponents.mk z)
  have hz : z.val ∈ assigned σ B := ⟨z,rfl,rfl⟩
  have he := (assigned_disjoint σ B).notMem_of_mem_left hz
  filter_upwards [(assigned_compact D σ.opposite B).isClosed.isOpen_compl.mem_nhds he] with y hy
  exact fun h => (assigned_cover σ B h).resolve_right hy

theorem marginal_linear (z : BoundaryPoint M)
    (hb : ∀ x : BoundaryPoint M, D.boundaryUnitNormal.nullExpansion (B (ConnectedComponents.mk x)) x = 0)
    (hf : BoundaryHeight D f) (hh : ∀ᶠ y in 𝓝 z.val, BoundaryPoint.height z y ≤ f y)
    (hg : C∞ g) :
    LinearBound D (B (ConnectedComponents.mk z)).factor f g z.val := by
  let σ := B (ConnectedComponents.mk z)
  let w : ℝ × M → ℝ := fun x => signedLevel D σ.factor (tilt f g x.1) x.2
  have hw : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡∂ 3)) 𝓘(ℝ,ℝ) ∞ w (0,z.val) :=
    (D.joint_levelMeanCurvature_smoothAt f g hf.smooth hg (hf.regular z)).add
      (contMDiffAt_const.mul (D.joint_levelTensorTrace_smoothAt f g hf.smooth hg (hf.regular z)))
  apply linear_of_retract z hw hh
  filter_upwards [assigned_near D B z] with y hy he
  obtain ⟨x,hx,rfl⟩ := hy he
  change B (ConnectedComponents.mk x) = σ at hx
  have h := hb x
  rw [hx,hf.expansion] at h
  change signedLevel D σ.factor (tilt f g 0) x.val = 0
  rw [tilt_zero]
  exact h

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
