import JSPPenrose.FlowScaling

/-! An intrinsic conical end and the structure supplied by the static equations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

structure Cone (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] where
  g : SmoothInitialData M
  V : SpatialVectorField M
  R : M → ℝ
  a : ℝ
  base : 0 ≤ a
  lt : ∀ x, a < R x
  slabs : ∀ l r, a < l → a < r → IsCompact (R ⁻¹' Icc l r)
  reg : Regular V
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ R
  inside : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x
  dilate : Infinitesimal g V
  rate : ∀ x, mvfderiv (I := 𝓡∂ 3) R x (V x) = R x
  radial : ∀ x (v : SpatialTangent x), g.metric.inner x (V x) v =
    R x * mvfderiv (I := 𝓡∂ 3) R x v

def cone [T2Space M] [SigmaCompactSpace M] (P : Static M) {m : ℝ}
    (h : P.Calibrated m) : Cone M where
  g := P.flat
  V := P.X m
  R := P.radius m
  a := m/2
  base := half_pos h.mass |>.le
  lt := P.half_lt_radius h.mass
  slabs := fun _ _ => P.radius_slab h.mass
  reg := P.X_smooth m
  smooth := P.radius_smooth m
  inside := P.inside
  dilate := P.dilation_identity h
  rate := P.radius_X h
  radial := P.X_pair m

namespace Cone

variable (D : Cone M)

def Scales (f : M → M) (t : ℝ) (x : M) : Prop :=
  ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x ∧ D.R (f x) = Real.exp t * D.R x ∧
    ∀ v w : SpatialTangent x, D.g.metric.inner (f x)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) f x v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) f x w) =
        Real.exp (2*t) * D.g.metric.inner x v w

lemma id_scales (x : M) : D.Scales id 0 x := by
  refine ⟨contMDiffAt_id,by simp,fun v w => ?_⟩
  simp [mfderiv_id]

lemma composition {f h : M → M} {t s : ℝ} {x : M}
    (hf : D.Scales f t x) (hh : D.Scales h s (f x)) : D.Scales (h ∘ f) (s+t) x := by
  refine ⟨hh.1.comp x hf.1, ?_, fun v w => ?_⟩
  · rw [Function.comp_apply,hh.2.1,hf.2.1, Real.exp_add,mul_assoc]
  · rw [mfderiv_comp x (hh.1.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt (by simp))]
    change D.g.metric.inner (h (f x)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) h (f x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) f x v))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) h (f x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) f x w)) = _
    rw [hh.2.2,hf.2.2,mul_add,Real.exp_add,mul_assoc]

lemma congr {f h : M → M} {t : ℝ} {x : M} (hf : D.Scales f t x)
    (he : h =ᶠ[𝓝 x] f) : D.Scales h t x := by
  refine ⟨hf.1.congr_of_eventuallyEq he,by rw [he.self_of_nhds,hf.2.1],fun v w => ?_⟩
  have e := he.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓡∂ 3)
  rw [e,he.self_of_nhds]
  exact hf.2.2 v w

end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
