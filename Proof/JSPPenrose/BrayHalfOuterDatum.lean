import JSPPenrose.BrayHalfOuterCut
import JSPPenrose.BrayHalfTraceWeight

/-! Smooth functions eventually constant on an open exterior. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfOuterDatumMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterDatumBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}

variable {u v : M → ℝ} {m B : ℝ}


structure EndValue (W : Set M) (f : M → ℝ) (m : ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  tail : ∃ K : Set M, IsCompact K ∧ ∀ x ∈ W, x ∉ K → f x = m

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem EndValue.sub (hu : EndValue W u m) (hv : EndValue W v 0) :
    EndValue W (fun x => u x - v x) m := by
  obtain ⟨K,hk,h₁⟩ := hu.tail
  obtain ⟨L,hl,h₂⟩ := hv.tail
  refine ⟨hu.smooth.sub hv.smooth,K ∪ L,hk.union hl,fun x hx hn => ?_⟩
  rw [h₁ x hx (fun h => hn (Or.inl h)),h₂ x hx (fun h => hn (Or.inr h)),sub_zero]

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem EndValue.normalize (hu : EndValue W u m) (hm : m ≠ 0) :
    EndValue W (fun x => m⁻¹ * u x) 1 := by
  obtain ⟨K,hk,h₁⟩ := hu.tail
  refine ⟨contMDiff_const.mul hu.smooth,K,hk,fun x hx hn => ?_⟩
  rw [h₁ x hx hn,inv_mul_cancel₀ hm]

theorem EndValue.integrable (hu : EndValue W u m) (ho : IsOpen W)
    (hr : Integrable D.scalarCurvature D.volume) :
    IntegrableOn (density D u) W D.volume := by
  obtain ⟨K,hk,h₁⟩ := hu.tail
  have ht : IntegrableOn (density D u) (W \ K) D.volume := by
    have h : Integrable (fun x => D.scalarCurvature x * m ^ 2 / 8) D.volume :=
      (hr.mul_const _).div_const _
    apply h.integrableOn.congr_fun _ (ho.sdiff hk.isClosed).measurableSet
    intro x hx
    have he : u =ᶠ[𝓝 x] fun _ => m := by
      filter_upwards [(ho.sdiff hk.isClosed).mem_nhds hx] with y hy
      exact h₁ y hy.1 hy.2
    simp only [density,speed_zero D he,he.eq_of_nhds,zero_pow two_ne_zero,zero_add]
  exact (ht.union (D.continuous_integrableOn_compact (density_continuous D hu.smooth) hk)).mono_set
    (fun x hx => by by_cases hn : x ∈ K; exact Or.inr hn; exact Or.inl ⟨hx,hn⟩)

omit [T2Space M] in
theorem density_scale (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) (m : ℝ) (x : M) :
    density D (fun y => m * u y) x = m ^ 2 * density D u x := by
  have he : D.gradient (fun y => m * u y) x = m • D.gradient u x := by
    simpa only [zero_add] using D.gradient_affine ((hu x).mdifferentiableAt (by simp)) 0 m
  rw [density,density,speed,speed,he,D.tangentNorm_smul,mul_pow,sq_abs]
  ring

omit [T2Space M] in
theorem density_sub (D : SmoothInitialData M)
    (hr : ∀ x, 0 < D.scalarCurvature x)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) (hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ v) (x : M) :
    density D (fun y => u y - v y) x ≤ 2 * (density D u x + density D v x) := by
  have hl := pow_le_pow_left₀ (speed_nonneg _ _ _) (speed_sub D hu hv x) 2
  unfold density
  linarith only [hl,sq_nonneg (speed D u x - speed D v x),
    mul_nonneg (hr x).le (sq_nonneg (u x + v x))]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

