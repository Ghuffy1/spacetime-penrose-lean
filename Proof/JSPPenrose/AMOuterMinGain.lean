import JSPPenrose.AMOuterMinRegular
import JSPPenrose.BrayHalfContact
import JSPPenrose.CutWeightedL1

/-! One-sided comparison controls the first variation against a smooth normal calibration. -/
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

open BrayHalf.Diffuse (gain regularOn normalWeight weight_smooth weight_support gain_continuous
  gain_compact green_product d_normal_le)
variable {θ : M → ℝ}

structure FillsIn (D : SmoothInitialData M) (S : Set M) (f : M → ℝ) (ε : ℝ) : Prop where
  smooth : C∞ f
  fill : ∀ θ : M → ℝ, SmoothUnit θ → HasCompactSupport θ → tsupport θ ⊆ S →
    (∫ x, θ x * speed D f x ∂D.volume) ≤ (∫ x, (1-f x) * speed D θ x ∂D.volume) + ε
  green : ∀ F w : M → ℝ, C∞ F → C∞ w → HasCompactSupport w → tsupport w ⊆ S →
    (∫ x, D.scalarGreenIntegrand F (fun y => (1-f y) * w y) x ∂D.volume) = 0

def NonpositiveGain (D : SmoothInitialData M) (E S : Set M) : Prop :=
  ∀ F θ : M → ℝ, C∞ F → SmoothUnit θ → HasCompactSupport θ → tsupport θ ⊆ S →
    regularOn F θ → (∫ x in E, gain D F θ x ∂D.volume) ≤ 0

theorem FillsIn.gain_bound (h : FillsIn D S f ε) (hF : C∞ F) (hθ : SmoothUnit θ)
    (hk : HasCompactSupport θ) (hs : tsupport θ ⊆ S) (hr : regularOn F θ) :
    (∫ x, gain D F θ x * (1-f x) ∂D.volume) ≤ ε := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let w := normalWeight D F θ
  let test := fun x => (1-f x) * w x
  have hw : C∞ w := BrayHalf.Diffuse.weight_smooth D hF hθ.1 hr
  have hc : HasCompactSupport w := hk.of_isClosed_subset
    (isClosed_tsupport _) (weight_support D F θ)
  have ht : C∞ test := (contMDiff_const.sub h.smooth).mul hw
  have htt : HasCompactSupport test := hc.mul_left
  have he := h.green F w hF hw hc ((weight_support D F θ).trans hs)
  have hgreen : Integrable (D.scalarGreenIntegrand F test) D.volume :=
    (D.continuous_integrableOn_compact (D.scalarGreenIntegrand_continuous hF ht)
        htt).integrable_of_forall_notMem_eq_zero
      (fun _ hx => D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport _ _ hx)
  have ht' : Integrable (fun x => θ x * speed D f x) D.volume :=
    (hθ.1.continuous.mul (speed_cont D h.smooth)).integrable_of_hasCompactSupport hk.mul_right
  have hd : Integrable (fun x => (1-f x) * speed D θ x) D.volume := Robinson.Cuts.mul_speed D hθ.1 hk
    ((continuous_const (y:=(1:ℝ))).sub h.smooth.continuous)
  have hg : Integrable (fun x => gain D F θ x * (1-f x)) D.volume := ((gain_continuous D hF hθ.1 hr).mul
    ((continuous_const (y:=(1:ℝ))).sub h.smooth.continuous)).integrable_of_hasCompactSupport
      (μ:=D.volume) (gain_compact D F hk).mul_right
  have hb : (∫ x, gain D F θ x * (1-f x) ∂D.volume) +
      (∫ x, (1-f x) * speed D θ x ∂D.volume) ≤
      (∫ x, D.scalarGreenIntegrand F test x ∂D.volume) +
      ∫ x, θ x * speed D f x ∂D.volume := by
    rw [← integral_add hg hd,← integral_add hgreen ht']
    apply integral_mono (hg.add hd) (hgreen.add ht')
    intro x
    dsimp only [Pi.add_apply,gain,test,w]
    rw [green_product D hF hθ.1 hr h.smooth]
    have hh : mvfderiv (I:=𝓡∂ 3) f x (D.unitGradient F x) ≤ speed D f x := d_normal_le D f F x
    rw [show BrayHalf.Diffuse.speed D θ x = speed D θ x from rfl]
    linarith only [mul_le_mul_of_nonneg_left hh (hθ.2 x).1]
  have ha := h.fill _ hθ hk hs
  change (∫ x, D.scalarGreenIntegrand F test x ∂D.volume) = 0 at he
  linarith only [ha,hb,he]

theorem gain_nonpositive {V : ℕ → M → ℝ} {a₀ : ℕ → ℝ} (hE : MeasurableSet E)
    (hl : LocalL1 D E (fun n x => 1-V n x)) (ha : Tendsto a₀ atTop (𝓝 0))
    (h : ∀ n, FillsIn D S (V n) (a₀ n)) : NonpositiveGain D E S := by
  intro F θ hF hθ hk hs hr
  have hc := gain_continuous D hF hθ.1 hr
  have hm := gain_compact D F hk
  have ht := Robinson.Cuts.weighted_L1 D (f:=Robinson.Cuts.flag E) (H:=fun n x => 1-V n x)
    (fun K hK => Robinson.Cuts.integrable_flag D hK hE)
    (fun n K hK => D.continuous_integrableOn_compact
      (continuous_const.sub (h n).smooth.continuous) hK) hl hc hm
  have he : (∫ x, gain D F θ x * Robinson.Cuts.flag E x ∂D.volume) =
      ∫ x in E, gain D F θ x ∂D.volume := by
    rw [← integral_indicator hE]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ E <;> simp [Robinson.Cuts.flag,hx])
  rw [he] at ht
  exact le_of_tendsto_of_tendsto ht ha
    (Eventually.of_forall fun n => (h n).gain_bound hF hθ hk hs hr)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
