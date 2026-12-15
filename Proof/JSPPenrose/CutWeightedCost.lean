import JSPPenrose.CutWeightedBalance

/-! Convergence of weighted transition costs and a comparison independent of a coordinate chart. -/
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


lemma Strip.weighted_cost (h : Strip d R g U K r)
    (hκ : ∀ n, κ n ∈ Ioc (0:ℝ) r) (ht : Tendsto κ atTop (𝓝 0)) (he : SmoothUnit η) :
    Tendsto (fun n => ∫ x, η x * speed d (taper R g U (κ n)) x ∂d.volume) atTop
      (𝓝 (∫ x in C.carrier, η x ∂d.surfaceAreaMeasure)) := by
  let P := fun n => ∫ x, η x * (speed d g x * speed d (taper R g U (κ n)) x) ∂d.volume
  have hp : Tendsto P atTop (𝓝 (∫ x in C.carrier, η x ∂d.surfaceAreaMeasure)) := by
    have hl := (h.probe hκ ht (d.scalarGreenIntegrand_continuous h.smooth he.1)).sub_const (wall d g η)
    have hr : (∫ x in R.region, d.scalarGreenIntegrand g η x ∂d.volume) - wall d g η =
        (∫ x in C.carrier, η x ∂d.surfaceAreaMeasure) := by
      rw [weighted_green d R h.smooth he,wall,add_sub_cancel_right]
      apply setIntegral_congr_fun C.isClosed.measurableSet
      intro x hx
      simp only [flux,SmoothInitialData.surfaceNormalExtension,dite_eq_left hx]
      have hn : d.gradient g x = (R.outwardNormal d).value ⟨x,hx⟩ := h.normal ⟨x,hx⟩
      rw [← d.gradient_pairing,hn]
      exact (congrArg (fun z => η x * z) ((R.outwardNormal d).isUnitNormal ⟨x,hx⟩).1).trans (mul_one _)
    rw [hr] at hl
    exact hl.congr' (Eventually.of_forall fun n => (h.weighted_balance (hκ n) he).symm)
  apply relative_limit hp
  intro δ hδ
  have hn : Tendsto κ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => (hκ n).1⟩
  exact (hn.eventually (h.uniform hδ)).mono fun n hu => h.weighted_error (hκ n) he hu

lemma Admissible.test [SecondCountableTopology X] (D : SmoothInitialData X)
    (h : Admissible f) (he : SmoothUnit η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (hv : SmoothUnit v) :
    (∫ x, η x * speed D f x ∂D.volume) ≤
      (∫ x, η x * speed D v x ∂D.volume) +
      (∫ x, speed D η x * |v x - f x| ∂D.volume) + (total D f - D.minimumSmoothEnclosingArea) := by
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
