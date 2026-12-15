import JSPPenrose.BrayHalfYoung
import JSPPenrose.BrayHalfCost

/-! A single smooth Bray step, using the residual in the new metric.
Only the difference in Dirichlet energy contributes to the accumulated area error. -/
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

local instance BrayHalfStepMeas : MeasurableSpace M := borel M
local instance BrayHalfStepBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g g₀ : M → ℝ} {a d ε B : ℝ}

theorem step [SigmaCompactSpace M]
    (h₀ : Transition Ω g₀) (hθ : Cutoff Ω θ) (hg : Cutoff Ω g)
    (hu : Continuous U) (hv : Continuous V) (ha : 0 < a) (hd : 0 ≤ d)
    (hl : ∀ x, a ≤ U x) (hh : ∀ x, V x ≤ 1) (he : ∀ x, V x = U x + d * θ x)
    (hG : MissingBound D Ω ((cost D (fun _ => 1) g₀ + 1)/a^4) B)
    (hc : Away D Ω U g) (he' : FiniteEnergy D g)
    (hd' : FiniteEnergy D (fun x => θ x - g x)) (hε : 0 < ε) :
    area D Ω V ≤ area D Ω U + (4*d/a^4) *
      (ε*(2*B+1) + ε⁻¹ * energy D (fun x => θ x - g x)) := by
  have hU (x : M) : U x ^ 4 ≤ 1 := by
    have h := hh x
    rw [he] at h
    exact pow_le_one₀ (ha.le.trans (hl x))
      ((le_add_of_nonneg_right (mul_nonneg hd (hθ.bounds x).1)).trans h)
  obtain ⟨C,hC⟩ := defect_bound hθ hg hu hU hG hc he' hd' hε (pow_pos hε 2)
  apply bound_on_near D U (C:=1+(4*d/a^4)*(C+1)) ⟨_,h₀⟩
  intro f hf hn
  have h₁ := hC f hf (near_bound D h₀ hu ha hl hU hf hn)
  have h₂ := (trace D hf hθ hu).trans (add_le_add_left h₁ _)
  have h₃ := (cost_loss D hf hθ hu hv ha hd hl hh he).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [mul_add ε⁻¹,show ε⁻¹ * ε^2 = ε by field_simp] at h₃
  linarith only [area_le D V hf,h₃]

theorem step_of_energy [SigmaCompactSpace M]
    (h₀ : Transition Ω g₀) (hθ : Cutoff Ω θ) (hg : Cutoff Ω g)
    (hu : Continuous U) (hv : Continuous V) (ha : 0 < a) (hd : 0 ≤ d)
    (hl : ∀ x, a ≤ U x) (hh : ∀ x, V x ≤ 1) (he : ∀ x, V x = U x + d * θ x)
    (hG : MissingBound D Ω ((cost D (fun _ => 1) g₀ + 1)/a^4) B)
    (hc : Away D Ω U g) (he' : FiniteEnergy D g)
    (hd' : FiniteEnergy D (fun x => θ x - g x)) (hε : 0 < ε)
    (hinc : energy D (fun x => θ x - g x) ≤ energy D g - energy D θ) :
    area D Ω V ≤ area D Ω U + (4*d/a^4) *
      (ε*(2*B+1) + ε⁻¹ * (energy D g - energy D θ)) :=
  (step h₀ hθ hg hu hv ha hd hl hh he hG hc he' hd' hε).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hinc (by positivity)) _)
      (by positivity)) _)
end Diffuse

end JSPPenrose.BrayHalf

