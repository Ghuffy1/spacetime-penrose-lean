import JSPPenrose.RobinsonSquare
import JSPPenrose.RobinsonDefect

/-! Static vacuum equations, the Bochner formula, and the full tensor defect. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData ContinuousLinearMap


structure Static (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  h : SmoothInitialData M
  L : M → ℝ
  regular : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ L
  positive : ∀ x, 0 < L x
  below : ∀ x, L x < 1
  harmonic : ∀ x, h.laplacian L x = 0
  static : ∀ x (v w : SpatialTangent x), h.hessianTensor L x v w = L x * h.ricciValue x v w
  inside : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x
  slabs : ∀ a b : ℝ, 0 < a → b < 1 → IsCompact ((fun x => L x ^ 2) ⁻¹' Icc a b)

namespace Static
variable (P : Static M)

def s (x : M) : ℝ := P.L x ^ 2
def d (x : M) : ℝ := 1 - P.s x
def E := P.h.gradientEnergy P.L
def W (x : M) : ℝ := 2 * P.E x
def V := P.h.gradient P.L
def Z (x : M) : ℝ := P.W x / (P.d x)^4
def Q := P.h.intrinsicTensorNormSq (P.h.hessianTensor P.L)
def A (x : M) : ℝ := P.h.hessianTensor P.L x (P.V x) (P.V x)
def D (x : M) : ℝ :=
  P.Q x + 12*(P.L x / P.d x)*P.A x + 24*(P.L x / P.d x)^2*(P.W x)^2

lemma bounds (x : M) : P.s x ∈ Ioo (0 : ℝ) 1 := by
  have h := P.positive x
  exact ⟨sq_pos_of_pos h, by unfold s; nlinarith [P.below x]⟩

lemma d_pos (x : M) : 0 < P.d x := sub_pos.mpr (P.bounds x).2

lemma E_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ P.E :=
  P.h.gradientEnergy_smooth _ P.regular

lemma s_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ P.s := P.regular.pow 2

lemma d_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ P.d := contMDiff_const.sub P.s_smooth

lemma W_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ P.W := contMDiff_const.mul P.E_smooth

lemma W_eq (x : M) : P.W x = P.h.metric.inner x (P.V x) (P.V x) := by
  unfold W E gradientEnergy V
  ring

lemma W_nn (x : M) : 0 ≤ P.W x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨P.h.metric.toRiemannianMetric⟩
  have h : P.W x = ‖P.V x‖^2 := (P.W_eq x).trans (real_inner_self_eq_norm_sq (P.V x))
  exact (sq_nonneg _).trans_eq h.symm

lemma L_deriv (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) P.L x v = P.h.metric.inner x (P.V x) v :=
  (P.h.gradient_pairing _ _ _).symm

lemma E_deriv (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) P.E x v = P.h.hessianTensor P.L x v (P.V x) :=
  P.h.gradientEnergy_derivative _ P.regular x v

lemma L_energy (x : M) : mvfderiv (I := 𝓡∂ 3) P.L x (P.h.gradient P.E x) = P.A x := by
  rw [P.L_deriv, P.h.metric.symm, P.h.gradient_pairing, P.E_deriv]
  rfl

lemma bochner (x : M) : P.h.laplacian P.E x = P.Q x + P.A x / P.L x := by
  have hb := P.h.bochner_identity_in_chart (interiorSmoothCoordinateChart x)
    (mem_interiorSmoothCoordinateChart_source (P.inside x)) P.L P.regular
  have he : P.h.laplacian P.L = 0 := funext P.harmonic
  rw [he, mvfderiv_zero, zero_apply, add_zero] at hb
  unfold A
  rw [P.static, mul_div_cancel_left₀ _ (P.positive x).ne']
  exact hb

lemma defect_norm (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨P.h.metric.toRiemannianMetric⟩
    P.D x = MetricContraction.normSq (correction (P.h.hessianTensor P.L x)
      (P.V x) (P.L x / P.d x)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨P.h.metric.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (SpatialTangent x) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have ht : MetricContraction.trace (P.h.hessianTensor P.L x) = 0 := P.harmonic x
  have hw : P.W x = ‖P.V x‖^2 :=
    (P.W_eq x).trans (real_inner_self_eq_norm_sq (P.V x))
  rw [D, corrected_square _ _ _ hdim ht, hw]
  rfl

lemma D_nn (x : M) : 0 ≤ P.D x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨P.h.metric.toRiemannianMetric⟩
  rw [P.defect_norm x]
  exact MetricContraction.normSq_nonneg _

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
