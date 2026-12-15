import JSPPenrose.AMOuterMinRegular

/-! Contact of nested sublevels identifies their differential rays and tangential tensor traces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

variable {x : SpatialPoint}

def SamePlane (f g : M → ℝ) (p : M) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ mvfderiv (I:=𝓡∂ 3) g p = a • mvfderiv (I:=𝓡∂ 3) f p

theorem SamePlane.symm (h : SamePlane f g p) : SamePlane g f p := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,by rw [he,inv_smul_smul₀ ha]⟩

theorem SamePlane.trans (h : SamePlane f g p) (h' : SamePlane g u p) :
    SamePlane f u p := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := h'
  exact ⟨b*a,mul_ne_zero hb ha,by rw [hb',he,mul_smul]⟩

theorem SamePlane.trace (h : SamePlane f g p) (D : SmoothInitialData M) :
    D.levelTensorTrace f p = D.levelTensorTrace g p := by
  obtain ⟨a,ha,he⟩ := h
  have hg : D.gradient g p = a • D.gradient f p := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
    unfold SmoothInitialData.gradient
    rw [he,map_smul]
  have hu : D.unitGradient g p = (|a|⁻¹ * a) • D.unitGradient f p := by
    rw [unitGradient,unitGradient,hg,D.tangentNorm_smul,mul_inv,smul_smul,smul_smul]
    congr 1
    ring
  have hs : (|a|⁻¹ * a) ^ 2 = 1 := by
    rw [mul_pow,inv_pow,sq_abs,inv_mul_cancel₀ (pow_ne_zero _ ha)]
  rw [levelTensorTrace,levelTensorTrace,hu,map_smul,map_smul,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,hs,one_mul]

theorem derivative_coord (hx : x ∈ c.chart.target) (hf : C∞ f) (v : SpatialPoint) :
    fderiv ℝ (f ∘ c.chart.symm) x v =
      mvfderiv (I:=𝓡∂ 3) f (c.chart.symm x) (c.inverseDifferential x v) := by
  have h := mvfderiv_comp x (hf.mdifferentiable (by simp) (c.chart.symm x))
    (c.chart_differentiable.mdifferentiableAt_symm hx)
  rw [mvfderiv_eq_fderiv] at h
  exact congrArg (fun d => d v) h

theorem same_plane_at (hx : x ∈ c.chart.target) (hf : C∞ f) (hg : C∞ g)
    (ha : α ≠ 0) (he : ∀ v, fderiv ℝ (g ∘ c.chart.symm) x v =
      α * fderiv ℝ (f ∘ c.chart.symm) x v) : SamePlane f g (c.chart.symm x) := by
  refine ⟨α,ha,?_⟩
  ext v
  let w := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c.chart (c.chart.symm x) v
  have hw : c.inverseDifferential x w = v := by
    have h := congrArg (fun d => d v)
      (c.chart_differentiable.symm_comp_deriv (c.chart.map_target hx))
    change c.inverseDifferential (c.chart (c.chart.symm x)) w = v at h
    rwa [c.chart.right_inv hx] at h
  have h := he w
  rw [derivative_coord hx hg,derivative_coord hx hf,hw] at h
  exact h

theorem plane_nested_chart (hx : x ∈ c.chart.target)
    (hf : C∞ f) (hg : C∞ g)
    (hr : mvfderiv (I:=𝓡∂ 3) f (c.chart.symm x) ≠ 0)
    (hr' : mvfderiv (I:=𝓡∂ 3) g (c.chart.symm x) ≠ 0)
    (hh : ∀ᶠ z in 𝓝 (c.chart.symm x), f z ≤ f (c.chart.symm x) → g z ≤ g (c.chart.symm x)) :
    SamePlane f g (c.chart.symm x) := by
  have hs : SupportsBelow (g ∘ c.chart.symm) (f ∘ c.chart.symm) x :=
    (c.chart.continuousAt_symm hx).eventually hh
  obtain ⟨a,ha,he⟩ := hs.multiplier ((c.scalar_contDiffAt _ hf hx).differentiableAt (by simp))
    ((c.scalar_contDiffAt _ hg hx).differentiableAt (by simp))
    (level_covector hx (hf.mdifferentiable (by simp) (c.chart.symm x)) hr)
    (level_covector hx (hg.mdifferentiable (by simp) (c.chart.symm x)) hr')
  exact same_plane_at hx hf hg ha.ne' he

theorem plane_nested (hi : (𝓡∂ 3).IsInteriorPoint p) (hf : C∞ f) (hg : C∞ g)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hr' : mvfderiv (I:=𝓡∂ 3) g p ≠ 0)
    (hh : ∀ᶠ z in 𝓝 p, f z ≤ f p → g z ≤ g p) : SamePlane f g p := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have h := plane_nested_chart (c.chart.map_source hp) hf hg
  rw [c.chart.left_inv hp] at h
  exact h hr hr' hh

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
