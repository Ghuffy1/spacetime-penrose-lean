import JSPPenrose.AMOuterFlowJoint
import JSPPenrose.AMOuterFlowField
import JSPPenrose.NormalCurveDerivative

/-! A single time interval giving normalized gradient flow from the entire compact regular level. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.Orthogonal
open Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {V : SpatialVectorField M} {y : SpatialPoint} {p : M} {δ t r : ℝ}
    {f : M → ℝ} {D : SmoothInitialData M}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "ι₃" => 𝓡∂ 3
local notation "ι₂" => 𝓡 2
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)
def Valid (D : SmoothInitialData M) (f : M → ℝ) (V : SpatialVectorField M) (z : ℝ × M) : Prop :=
  ContMDiffAt (𝓘(ℝ,ℝ).prod ι₃) ι₃ ∞ (advance V) z ∧
  δ₃ f (advance V z) ≠ 0 ∧
  HasMFDerivAt ι₁ ι₃ (fun t => advance V (t,z.2)) z.1
    ((1:ℝ →L[ℝ] ℝ).smulRight (normalizedGradient D f (advance V z)))

theorem Valid.time (hf : C∞ f) (hp : f p = 0) (h₀ : advance V (0,p) = p)
    (hr : 0 < r) (hv : ∀ t ∈ Ioo (-r) r, Valid D f V (t,p)) (ht : t ∈ Ioo (-r) r) :
    f (advance V (t,p)) = t := by
  let γ := fun t => advance V (t,p)
  have hd (s) (hs : s ∈ Ioo (-r) r) : HasDerivAt (fun s => f (γ s) - s) 0 s := by
    have ha := hasDerivAt_scalar_on_curve f γ s (hf.mdifferentiable (by simp) _)
      (normalizedGradient D f (γ s)) (hv s hs).2.2
    rw [normalizedGradient_rate D (hv s hs).2.1] at ha
    simpa only [sub_self,Function.comp_def] using! ha.sub (hasDerivAt_id' s)
  have hh := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_neg_of_pos hr,hr⟩)
  simpa only [γ,h₀,hp,sub_self,sub_eq_zero] using hh

theorem uniform [T2Space M] [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (ι₃).IsInteriorPoint x) (hf : C∞ f)
    (hr : ∀ x, f x = 0 → δ₃ f x ≠ 0) (hc : IsCompact {x | f x = 0}) :
    ∃ V : SpatialVectorField M, (∀ p, advance V (0,p) = p) ∧
      ∃ r > (0:ℝ), ∀ p, f p = 0 → ∀ t ∈ Ioo (-r) r, Valid D f V (t,p) := by
  obtain ⟨V,hV,hg⟩ := extend D hf hr
  have hn (p : M) (hp : f p = 0) : ∀ᶠ z in 𝓝 ((0:ℝ),p), Valid D f V z := by
    have ha := advance_near hi hV p
    have ht := ha.self_of_nhds.1.continuousAt.tendsto
    rw [advance_zero hi hV] at ht
    filter_upwards [ha,ht.eventually (hg p hp)] with z hz h
    refine ⟨hz.1,h.2,?_⟩
    rw [← h.1]
    exact hz.2
  let S := {z | Valid D f V z}
  have hs : ({0}:Set ℝ) ×ˢ {x | f x = 0} ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hn x hx)
  obtain ⟨U,W,hu,_,hz,hw,hs⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior hs
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hz (mem_singleton _)))
  refine ⟨V,advance_zero hi hV,r,hr,fun p hp t ht => ?_⟩
  have ha : t ∈ U := hh (mem_ball.mpr (by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr ht))
  exact interior_subset (hs (show (t,p) ∈ U ×ˢ W from ⟨ha,hw hp⟩))

end AMOuter.Orthogonal
end JSPPenrose.FixedProfileJet.ExhaustionData
