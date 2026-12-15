import JSPPenrose.AMOuterMinFill
import JSPPenrose.AMOuterMinStrict
import JSPPenrose.CompactScalarGreen

/-! The exterior phase satisfies the outer support inequality up to and including the obstacle. -/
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

open Robinson.Cuts
variable {θ : M → ℝ}

theorem fill_transition (h : Admissible f) (he : SmoothUnit θ) (hc : HasCompactSupport θ) :
    Admissible (splice θ (fun _ => 1) f) := by
  have hv : SmoothUnit (fun _ : M => (1:ℝ)) := ⟨contMDiff_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  refine ⟨⟨(he.1.mul hv.1).add ((contMDiff_const.sub he.1).mul h.unit.1),
    fun y => Robinson.Cuts.convex (he.2 y) (hv.2 y) (h.unit.2 y)⟩,?_,?_⟩
  · exact (hc.mul_right).add (h.compact.mul_left)
  intro x hx
  filter_upwards [h.face x hx] with y hy
  simp only [splice,hy,mul_one]
  ring

theorem fill_compare [SecondCountableTopology M] (D : SmoothInitialData M)
    (h : Admissible f) (he : SmoothUnit θ) (hc : HasCompactSupport θ) :
    (∫ x, θ x * speed D f x ∂D.volume) ≤ (∫ x, (1-f x) * speed D θ x ∂D.volume) +
      (total D f - D.minimumSmoothEnclosingArea) := by
  have hv : SmoothUnit (fun _ : M => (1:ℝ)) := ⟨contMDiff_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hu := fill_transition h he hc
  have h₁ := int_speed D h.unit.1 h.compact
  have h₂ := mul_speed D h.unit.1 h.compact he.1.continuous
  have h₃ := int_speed D hu.unit.1 hu.compact
  have h₄ : Integrable (fun x => (1-f x) * speed D θ x) D.volume :=
    mul_speed D he.1 hc (continuous_const.sub h.unit.1.continuous)
  have ht := integral_mono h₃ ((h₁.sub h₂).add h₄) (fun x => by
    have hh := blend_bound D he hv h.unit x
    have hz : speed D (fun _ => 1) x = 0 := speed_zero D (EventuallyEq.refl _ _)
    rw [hz,mul_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr (h.unit.2 x).2),
      mul_comm (speed D θ x)] at hh
    exact hh)
  rw [integral_add' (h₁.sub h₂) h₄,integral_sub' h₁ h₂] at ht
  have ha := hu.lower D
  unfold total at ha ⊢
  linarith only [ha,ht]

theorem obstacle_fill (e : AsymptoticEnd M) (D : SmoothInitialData M) (h : Admissible f) :
    FillsIn D univ f (total D f - D.minimumSmoothEnclosingArea) := by
  let : SecondCountableTopology M := e.secondCountableTopology
  refine ⟨h.unit.1,fun θ he hc _ => fill_compare D h he hc,?_⟩
  intro F w hF hw hk _
  have ht := (D.integral_scalarGreenIntegrand_compact_test e F
    (fun y => (1-f y)*w y) hF ((contMDiff_const.sub h.unit.1).mul hw) hk.mul_left).2.2
  rw [ht]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
    simp only [(h.face x hx).self_of_nhds,sub_self,zero_mul]

theorem exterior_gain (e : AsymptoticEnd M) (h : Minimizer D E) :
    NonpositiveGain D Eᶜ univ := by
  obtain ⟨V,h⟩ := h
  have ht := h.cost.sub_const D.minimumSmoothEnclosingArea
  rw [sub_self] at ht
  exact gain_nonpositive h.meas.compl (local_compl h.converge) ht
    (fun n => obstacle_fill e D (h.adm n))

theorem exterior_support (e : AsymptoticEnd M) (h : Minimizer D E)
    (hp : p ∈ phase D Eᶜ) (hF : C∞ F) (h0 : F p = 0) (hr : mvfderiv (I:=𝓡∂ 3) F p ≠ 0)
    (hsep : ∀ᶠ x in 𝓝 p, x ∈ phase D Eᶜ → x ≠ p → F x < 0) :
    D.levelMeanCurvature F p ≤ 0 := by
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  exact (exterior_gain e h).strict h.choose_spec.meas.compl univ_mem hp hF h0 hr hsep

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
