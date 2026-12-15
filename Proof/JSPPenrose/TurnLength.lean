import JSPPenrose.SmoothSeam

/-! Metric agreement near the seam controls the negative extension by reflection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}


theorem strip_norm_transport {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    {base : SmoothInitialData N} {f : ℝ × S → M} {g : M → N}
    (hf : MDifferentiableAt 𝓟₃ (𝓡∂ 3) f x)
    (hg : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) g (f x))
    (h : ∀ v w : SpatialTangent (f x), base.metric.inner (g (f x))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) g (f x) v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) g (f x) w) =
        data.metric.inner (f x) v w)
    (v : ℝ × SurfacePoint) : stripNorm base (g ∘ f) x v = stripNorm data f x v := by
  unfold stripNorm SmoothInitialData.tangentNorm
  rw [mfderiv_comp x hg hf]
  exact congrArg Real.sqrt (h _ _)

theorem turn_differential (v : ℝ × SurfacePoint) :
    mfderiv 𝓟₃ 𝓟₃ turn x v = (-v.1,v.2) := by
  let g := fun t : ℝ => -2-t
  have h : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hd : deriv g x.1 = -1 := ((hasDerivAt_id' x.1).const_sub (-2)).deriv
  change mfderiv 𝓟₃ 𝓟₃ (Prod.map g (id : S → S)) x v = _
  rw [mfderiv_prodMap (h.contMDiff.mdifferentiable (by simp) x.1)
    (mdifferentiableAt_id (I:=𝓡 2)),mfderiv_id]
  refine Prod.ext ((scalar_deriv_apply g x.1 v.1).trans ?_) rfl
  change v.1 * deriv g x.1 = -v.1
  rw [hd,mul_neg_one]

variable (L : SheetStrip data altered U F V C κ S)
namespace SheetStrip
variable [IsManifold (𝓡 2) ∞ S]

theorem turn_length (hx : x ∈ L.e.target) (ht : turn x ∈ L.e.target)
    (ha : FlipAgreement altered (stripTurn L.e) (L.e.symm x)) (v : ℝ × SurfacePoint) :
    stripNorm altered L.e.symm (turn x) (-v.1,v.2) = stripNorm altered L.e.symm x v := by
  have hc := fun y (hy : y ∈ L.e.target) =>
    (L.backward.contMDiffAt (L.e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hh := (stripTurn_smooth L.e L.forward L.backward (L.e.map_target hx)
    (by rw [L.e.right_inv hx]; exact ht)).mdifferentiableAt (by simp)
  have he : stripTurn L.e ∘ L.e.symm =ᶠ[𝓝 x] L.e.symm ∘ turn := by
    filter_upwards [L.e.open_target.eventually_mem hx] with y hy
    simp only [Function.comp_apply,stripTurn,L.e.right_inv hy]
  have hn := strip_norm_transport (hc x hx) hh ha.2 v
  rw [stripNorm_local he] at hn
  unfold stripNorm at hn ⊢
  rw [mfderiv_comp x (hc _ ht) (turn_smooth.mdifferentiable (by simp) x)] at hn
  rw [← turn_differential (x:=x) v]
  exact hn

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
