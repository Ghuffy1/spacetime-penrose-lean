import JSPPenrose.CutWeightedGreen
import JSPPenrose.CutTaperCost

/-! Localized balance of the transition against the defining gradient, including the wall contribution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


omit [T2Space X] in
lemma product_green (D : SmoothInitialData X) (hη : C∞ η) (hf : C∞ f)
    (g : X → ℝ) (x : X) :
    D.scalarGreenIntegrand g (fun y => f y * η y) x =
      f x * D.scalarGreenIntegrand g η x + η x * ∂₃ f x (D.gradient g x) := by
  simp only [SmoothInitialData.scalarGreenIntegrand]
  rw [mvfderiv_fun_mul (hf.mdifferentiable (by simp) x) (hη.mdifferentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

def wall (D : SmoothInitialData X) (g η : X → ℝ) :=
  ∫ x in (𝓡∂ 3).boundary X, η x * D.originalBoundaryOutwardFluxDensity g x ∂D.surfaceAreaMeasure

namespace Strip
variable (h : Strip d R g U K r) (hε : ε ∈ Ioc (0:ℝ) r)

include h hε

lemma weighted_balance (he : SmoothUnit η) :
    (∫ x, η x * (speed d g x * speed d (taper R g U ε) x) ∂d.volume) =
      (∫ x, taper R g U ε x * d.scalarGreenIntegrand g η x ∂d.volume) - wall d g η := by
  let f := taper R g U ε
  have hf : Admissible f := h.admissible hε
  have hi := integrable_left he (mul_speed d hf.unit.1 hf.compact (speed_cont d h.smooth))
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have hj : Integrable (fun x => f x * d.scalarGreenIntegrand g η x) d.volume :=
    (hf.unit.1.continuous.mul (d.scalarGreenIntegrand_continuous h.smooth he.1)).integrable_of_hasCompactSupport
      hf.compact.mul_right
  have hG : (∫ x, d.scalarGreenIntegrand g (fun y => f y * η y) x ∂d.volume) =
      wall d g η := by
    rw [(d.integral_scalarGreenIntegrand_compact_test e g (fun y => f y * η y) h.smooth (hf.unit.1.mul he.1)
      hf.compact.mul_right).2.2,wall]
    apply setIntegral_congr_fun d.compact_boundary.isClosed.measurableSet
    intro x hx
    dsimp only
    rw [(hf.face x hx).eq_of_nhds,one_mul]
  have ha : d.scalarGreenIntegrand g (fun y => f y * η y) = fun x =>
      f x * d.scalarGreenIntegrand g η x - η x * (speed d g x * speed d f x) := by
    funext x
    rw [product_green d he.1 hf.unit.1,h.direction hε,mul_neg,sub_eq_add_neg]
  rw [ha,integral_sub hj hi] at hG
  rw [← hG]
  exact (sub_sub_cancel _ _).symm

lemma weighted_error (he : SmoothUnit η) {δ : ℝ}
    (hu : ∀ x : X, speed d (taper R g U ε) x ≠ 0 → |speed d g x - 1| < δ) :
    |(∫ x, η x * speed d (taper R g U ε) x ∂d.volume) -
      (∫ x, η x * (speed d g x * speed d (taper R g U ε) x) ∂d.volume)| ≤
        δ * (∫ x, η x * speed d (taper R g U ε) x ∂d.volume) := by
  let f := taper R g U ε
  have hf := h.admissible hε
  have hi := integrable_left he (int_speed d hf.unit.1 hf.compact)
  have hj := integrable_left he (mul_speed d hf.unit.1 hf.compact (speed_cont d h.smooth))
  rw [← integral_sub hi hj,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs (hi.const_mul δ) ?_)
  intro x
  change |η x * speed d f x - η x * (speed d g x * speed d f x)| ≤ δ * (η x * speed d f x)
  by_cases hz : speed d f x = 0
  · simp [hz]
  have hs : 0 ≤ η x * speed d f x := mul_nonneg (he.2 x).1 (d.tangentNorm_nonneg _ _)
  rw [mul_left_comm (η x) (speed d g x),← one_sub_mul,abs_mul,abs_of_nonneg hs,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hu x hz).le hs

end Strip

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
