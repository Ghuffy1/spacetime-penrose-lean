import JSPPenrose.CutSplice

/-! An intrinsic local comparison with error equal to the excess in total variation. -/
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

lemma mul_speed (D : SmoothInitialData X) (hf : C∞ f) (hc : HasCompactSupport f)
    (hv : Continuous v) : Integrable (fun x => v x * speed D f x) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact (hv.mul (speed_cont D hf)).integrable_of_hasCompactSupport (speed_supp D hc).mul_left

lemma blend_bound (D : SmoothInitialData X) (he : SmoothUnit η)
    (hv : SmoothUnit v) (hf : SmoothUnit f) (x : X) :
    speed D (splice η v f) x ≤
      (η x * speed D v x + (speed D f x - η x * speed D f x)) +
        speed D η x * |v x - f x| := by
  unfold speed
  rw [splice_grad D he hv hf]
  apply (triangle _ _ _ _).trans
  apply (add_le_add (triangle D x (η x • D.gradient v x)
    ((1-η x) • D.gradient f x)) le_rfl).trans
  rw [D.tangentNorm_smul,D.tangentNorm_smul,D.tangentNorm_smul,
    abs_of_nonneg (he.2 x).1,abs_of_nonneg (sub_nonneg.mpr (he.2 x).2)]
  exact le_of_eq (by ring)

lemma Admissible.comparison [SecondCountableTopology X] (D : SmoothInitialData X)
    (h : Admissible f) : Compare D f (total D f - D.minimumSmoothEnclosingArea) := by
  intro _ η v he hc _ hi hv
  have hu := h.splice he hc hi hv
  have h₁ := int_speed D h.unit.1 h.compact
  have h₂ := mul_speed D h.unit.1 h.compact he.1.continuous
  have h₃ := int_speed D hu.unit.1 hu.compact
  have h₄ : Integrable (fun x => η x * speed D v x) D.volume := by
    let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
    exact (he.1.continuous.mul (speed_cont D hv.1)).integrable_of_hasCompactSupport hc.mul_right
  have h₅ : Integrable (fun x => speed D η x * |v x - f x|) D.volume :=
    (mul_speed D he.1 hc ((hv.1.continuous.sub h.unit.1.continuous).abs)).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  have ht := integral_mono h₃ ((h₄.add (h₁.sub h₂)).add h₅) (blend_bound D he hv h.unit)
  rw [integral_add' (h₄.add (h₁.sub h₂)) h₅,integral_add' h₄ (h₁.sub h₂),
    integral_sub' h₁ h₂] at ht
  have ha := hu.lower D
  unfold total at ha ⊢
  linarith only [ha,ht]

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
