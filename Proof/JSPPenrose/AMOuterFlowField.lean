import JSPPenrose.AMOuterFlowChart
import JSPPenrose.IntrinsicBochner

/-! The normalized gradient has a smooth global extension agreeing near the whole regular zero set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter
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
def normalizedGradient (D : SmoothInitialData M) (f : M → ℝ) (x : M) : SpatialTangent x :=
  (D.tangentNorm x (D.gradient f x) ^ 2)⁻¹ • D.gradient f x

theorem normalizedGradient_value (D : SmoothInitialData M) (f : M → ℝ) (x : M) :
    normalizedGradient D f x = (D.tangentNorm x (D.gradient f x))⁻¹ • D.unitGradient f x := by
  rw [unitGradient,smul_smul,normalizedGradient,sq,mul_inv]

theorem normalizedGradient_rate (D : SmoothInitialData M) (hr : δ₃ f p ≠ 0) :
    δ₃ f p (normalizedGradient D f p) = 1 := by
  rw [normalizedGradient_value,map_smul,smul_eq_mul,D.unitGradient_derivative hr,
    inv_mul_cancel₀ (D.gradient_norm_pos hr).ne']

theorem Orthogonal.extend [T2Space M] [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hf : C∞ f) (hr : ∀ x, f x = 0 → δ₃ f x ≠ 0) :
    ∃ V : SpatialVectorField M, Regular V ∧ ∀ p, f p = 0 →
      ∀ᶠ x in 𝓝 p, V x = normalizedGradient D f x ∧ δ₃ f x ≠ 0 := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional ι₃
  let a := fun x => D.tangentNorm x (D.gradient f x)^2
  have ha : C∞ a := by
    refine ((contMDiff_const (c:=(2:ℝ))).mul (D.gradientEnergy_smooth f hf)).congr ?_
    intro x
    unfold a
    rw [D.tangentNorm_sq,Pi.mul_apply]
    unfold gradientEnergy
    ring
  have hpos (x) (hx : f x = 0) : 0 < a x := pow_pos (D.gradient_norm_pos (hr x hx)) 2
  have hd : Disjoint {x | f x = 0} {x | a x = 0} :=
    disjoint_left.mpr fun x h h' => (hpos x h).ne' h'
  obtain ⟨b,h₀,h₁,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed ι₃
    (isClosed_eq hf.continuous continuous_const) (isClosed_eq ha.continuous continuous_const)
    hd (n:=(⊤:ℕ∞))
  have hv (x) : 0 < a x + b x := by
    by_cases h : a x = 0
    · rw [h,h₁.self_of_nhdsSet _ h,zero_add]
      exact one_pos
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)) (hb x).1
  refine ⟨fun x => (a x + b x)⁻¹ • D.gradient f x,?_,?_⟩
  · intro x
    exact (((ha x).add (b.property x)).inv₀ (hv x).ne').smul_section (D.gradient_smooth (hf x))
  intro p hp
  filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show p ∈ {x | f x = 0} from hp)),
    ha.continuous.continuousAt.eventually_const_lt (hpos p hp)] with y hy ha'
  constructor
  · simp only [hy,add_zero,normalizedGradient,a]
  intro hz
  exact ha'.ne' (by simp [a,(D.gradient_eq_zero_iff _ _).mpr hz])

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
