import JSPPenrose.BrayHalfPositiveExterior
import JSPPenrose.AdaptedSurfaceNormal

/-! Lowering a transition by a smooth compact fraction controls its weighted variation. -/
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

local instance BrayHalfOuterCompetitorMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterCompetitorBorel : BorelSpace M := ⟨rfl⟩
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


omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem small_multiple (hθ : Continuous θ) (hk : HasCompactSupport θ) :
    ∃ t > (0:ℝ), ∀ x, t * θ x ≤ 1 := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hθ.continuousOn
  have hp : 0 < |C|+1 := by positivity
  refine ⟨(|C|+1)⁻¹,inv_pos.mpr hp,fun x => ?_⟩
  rw [inv_mul_le_iff₀ hp,mul_one]
  by_cases hx : x ∈ tsupport θ
  · exact ((le_abs_self _).trans (hC x hx)).trans ((le_abs_self _).trans (lt_add_one _).le)
  rw [image_eq_zero_of_notMem_tsupport hx]
  exact hp.le

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem lower_transition (hf : Transition W f)
    (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ) (hk : HasCompactSupport θ)
    (hn : ∀ x, 0 ≤ θ x) (ht : 0 < t) (hb : ∀ x, t * θ x ≤ 1) :
    Transition W (fun x => (1-t*θ x)*f x) := by
  obtain ⟨L,hL,hl⟩ := hf.tail
  refine ⟨(contMDiff_const.sub (contMDiff_const.mul hθ)).mul hf.smooth,fun x =>
    ⟨mul_nonneg (sub_nonneg.mpr (hb _)) (hf.bounds x).1,?_⟩,
    fun x hx => by simp [hf.zero _ hx],L ∪ tsupport θ,hL.union hk,fun x hx ha => ?_⟩
  · exact (mul_le_of_le_one_left (hf.bounds x).1
      (sub_le_self _ (mul_nonneg ht.le (hn _)))).trans (hf.bounds x).2
  simp [hl x hx (fun h => ha (Or.inl h)),image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport θ from fun h => ha (Or.inr h))]

omit [T2Space M] in
theorem lower_speed (D : SmoothInitialData M) (hf : Transition W f)
    (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ) (ht : 0 < t) (hb : ∀ x, t * θ x ≤ 1)
    (x : M) :
    speed D (fun y => (1-t*θ y)*f y) x + t * (θ x * speed D f x) ≤
      speed D f x + t * (f x * speed D θ x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hf' := hf.smooth.mdifferentiable (by simp) x
  have hθ' := hθ.mdifferentiable (by simp) x
  have h₁ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => t*θ y) x := mdifferentiableAt_const.mul hθ'
  have h₂ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => 1-t*θ y) x := mdifferentiableAt_const.sub h₁
  have he : D.gradient (fun y => (1-t*θ y)*f y) x =
      (1-t*θ x) • D.gradient f x + f x • -(t • D.gradient θ x) := by
    unfold SmoothInitialData.gradient
    rw [mvfderiv_fun_mul h₂ hf',mvfderiv_fun_sub mdifferentiableAt_const h₁,
      mvfderiv_fun_mul mdifferentiableAt_const hθ']
    simp only [mvfderiv_const,zero_sub,map_neg,map_add,map_smul,smul_zero,add_zero]
  have ht' := tangent_add_le D ((1-t*θ x) • D.gradient f x) (f x • -(t • D.gradient θ x))
  rw [D.tangentNorm_smul,D.tangentNorm_smul,D.tangentNorm_neg,D.tangentNorm_smul,
    abs_of_nonneg (sub_nonneg.mpr (hb x)),abs_of_nonneg (hf.bounds x).1,abs_of_pos ht] at ht'
  unfold speed
  rw [he]
  linarith only [ht']

theorem weighted_cost (D : SmoothInitialData M)
    (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ) (hk : HasCompactSupport θ)
    (hn : ∀ x, 0 ≤ θ x) :
    ∃ C : ℝ, ∀ f, Transition W f →
      (∫ x, θ x * speed D f x ∂D.volume) ≤
      (∫ x, f x * speed D θ x ∂D.volume) + C * (cost D (fun _ => 1) f - area D W (fun _ => 1)) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  obtain ⟨t,ht,hb⟩ := small_multiple hθ.continuous hk
  refine ⟨t⁻¹,fun f hf => ?_⟩
  have hg := lower_transition hf hθ hk hn ht hb
  have hi := integrable_speed D hf hθ.continuous
  have hc : HasCompactSupport (speed D θ) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (tsupport_speed D _)
  have hj : Integrable (fun x => f x * speed D θ x) D.volume :=
    (hf.smooth.continuous.mul (D.defining_gradient_norm_continuous _ hθ)).integrable_of_hasCompactSupport hc.mul_left
  have he := integral_mono ((speed_integrable D hg).add (hi.const_mul t))
    ((speed_integrable D hf).add (hj.const_mul t)) (fun x => lower_speed D hf hθ ht hb x)
  simp only [Pi.add_apply] at he
  rw [integral_add (speed_integrable D hg) (hi.const_mul t),
    integral_add (speed_integrable D hf) (hj.const_mul t),integral_const_mul,integral_const_mul] at he
  have ha := area_le D (fun _ => 1) hg
  simp only [cost,one_pow,one_mul] at ha ⊢
  rw [← sub_le_iff_le_add',le_inv_mul_iff₀ ht]
  linarith only [he,ha]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

