import JSPPenrose.AMOuterMinForce

/-! Uniform interior height control independent of the force outside the core. -/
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

open Gradient

theorem Equation.operator (he : Equation D F u m ν p) :
    Gradient.L D u ν u p =
      D.jangWeight u p * ((2 + 1 / D.jangWeight u p ^ 2) * F p + m*u p) := by
  rw [← he]
  unfold Gradient.L jangMeanCurvature
  have hw := D.jangWeight_pos u p
  field_simp
  ring

theorem Equation.bound (he : Equation D F u m ν p) (hf : |F p| ≤ 1) :
    (m*u p - 3) * D.jangWeight u p ≤ Gradient.L D u ν u p ∧
      Gradient.L D u ν u p ≤ (m*u p + 3) * D.jangWeight u p := by
  have hw := D.jangWeight_pos u p
  have hy := trace_weight D u p
  have h : |(2 + 1 / D.jangWeight u p ^ 2) * F p| ≤ 3 := by
    rw [abs_mul,abs_of_nonneg (zero_le_two.trans hy.1)]
    exact (mul_le_of_le_one_right (zero_le_two.trans hy.1) hf).trans hy.2
  rw [he.operator,mul_comm (D.jangWeight u p)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp h).1]) hw.le,
    mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp h).2]) hw.le⟩

theorem operator_translate (D : SmoothInitialData M) (hu : C∞ u) (ν b : ℝ) (p : M) :
    D.jangWeight (fun x => b + 1 * u x) p = D.jangWeight u p ∧
    Gradient.L D (fun x => b + 1 * u x) ν (fun x => b + 1 * u x) p =
      Gradient.L D u ν u p := by
  have hg := D.gradient_affine ((hu p).mdifferentiableAt (by simp)) b 1
  rw [one_smul] at hg
  rw [L_affine D _ ν 1 b hu,one_mul]
  simp only [Gradient.L,jangWeight,hg,and_self]

variable [SigmaCompactSpace M] {U : Set M}

theorem interior_bound (D : SmoothInitialData M) (hT : IsCompact T)
    (ho : IsOpen U) (ht : T ⊆ U) (hi : U ⊆ (𝓡∂ 3).interior M) :
    ∃ A > (0:ℝ), ∃ d > (0:ℝ), ∀ (u F : M → ℝ) (ν m : ℝ),
      C∞ u → 0 ≤ ν → 0 < m → m ≤ d →
      (∀ p ∈ U, ν * D.jangWeight u p ^ 3 ≤ 1) →
      (∀ p ∈ U, |F p| ≤ 1) → (∀ p ∈ U, Equation D F u m ν p) →
      ∀ x ∈ T, |m * u x| ≤ A := by
  obtain ⟨A,hA,d,hd,H⟩ := compact_barrier D hT ho ht hi
  refine ⟨A+3,by positivity,d,hd,?_⟩
  intro u F ν m hu hν hm hmd hv hF he
  have aux (v : M → ℝ) (hs : C∞ v)
      (hw : ∀ p ∈ U, ν * D.jangWeight v p ^ 3 ≤ 1)
      (hb : ∀ p ∈ U, (m*v p-3)*D.jangWeight v p ≤ Gradient.L D v ν v p) :
      ∀ x ∈ T, m*v x ≤ A+3 := by
    let b := -(A+3)/m
    have hmb : m*b = -(A+3) := mul_div_cancel₀ _ hm.ne'
    have hh := H (fun x => b + 1 * v x) ν m
      (contMDiff_const.add (contMDiff_const.mul hs)) hν hm hmd
      (by
        intro p hp
        rw [(operator_translate D hs ν b p).1]
        exact hw p hp)
      (by
        intro p hp
        rw [ForcedAbove,(operator_translate D hs ν b p).1,(operator_translate D hs ν b p).2,
          show A + m*(b+1*v p) = m*v p - 3 by linarith only [hmb]]
        exact hb p hp)
    intro x hx
    linarith only [hmb,hh x hx]
  have h₁ := aux u hu hv (fun p hp => ((he p hp).bound (hF p hp)).1)
  have h₂ := aux (fun x => -u x) hu.neg
    (fun p hp => by rw [weight_neg D u hu]; exact hv p hp)
    (by
      intro p hp
      rw [weight_neg D u hu,L_neg D u hu]
      linarith only [((he p hp).bound (hF p hp)).2])
  intro x hx
  exact abs_le.mpr ⟨by linarith only [h₂ x hx],h₁ x hx⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
