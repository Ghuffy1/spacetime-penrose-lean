import JSPPenrose.TraceContactAlgebra
import JSPPenrose.TraceCovariantEquation

/-! The signed physical equation at a contact with a monotone transform, including its explicit error term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

variable {K : TensorField} {z : SpatialPoint → ℝ} {n : ℝ} {hn : 0 < n}

def firstLapse (g : TensorField) (f z : SpatialPoint → ℝ) (n : ℝ)
    (hn : 0 < n) (x : SpatialPoint) :=
  profileLapse n (height (g x)⁻¹ n hn (traceJet g f z x))

attribute [local irreducible] tangentialValue traceValue tangentMatrix covL

theorem TraceAt.contact (h : TraceAt g K f z n τ hn x) (hτ : 0 < τ) (hs : |s| = 1)
    (hφ : ContDiffAt ℝ 2 φ x) (hv : grad φ x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hmono : Monotone ψ)
    (hm : IsLocalMax (fun y => φ y - ψ (signedCap s τ f y)) x) :
    let u := signedCap s τ f
    let l := firstLapse g f z n hn x
    let b := (deriv ψ (u x) * τ / l)^2
    let S := covSquare (g x)⁻¹ (grad φ x)
    ∃ e ∈ Icc 0 b, tangentialValue (g x)⁻¹ (s • K x) (grad φ x) (coordinateHessian g φ x) e b ≤
      u x + (Real.sqrt (S+b))⁻¹ * (|deriv (deriv ψ) (u x)| * (τ/l)^2) := by
  intro u l b S
  let j := traceJet g f z x
  let A := traceMatrix g f z n hn
  let a := deriv ψ (u x) * τ
  have hA : (A x).PosDef := tracePrincipal_posDef _ h.positive.inv _ _ _
  have hu : ContDiffAt ℝ 2 u x := contDiffAt_const.mul h.smooth
  have hu' := hψ.contDiffAt.comp x hu
  have hu'' := covL_max g hA hφ hu' hm
  obtain ⟨h₁,h₂⟩ := cap_derivatives h.smooth hψ s τ A g
  have hg : grad φ x = (a*s) • grad f x := (same_gradient hφ hu' hm).trans h₁
  have ha : 0 < a := (mul_nonneg hmono.deriv_nonneg hτ.le).lt_of_ne fun eq => by
    rw [← show 0 = a from eq,zero_mul,zero_smul] at hg
    exact hv hg
  have hl : 0 < l := by unfold l firstLapse; exact profileLapse_pos _ _
  have hS : 0 < S := covSquare_pos h.positive.inv hv
  have hs' := sign_square hs
  obtain ⟨e,he,hA',hw⟩ := projection_scale (g x)⁻¹ h.positive.inv n hn j hs' ha (v:=grad φ x) hg
  change e ∈ Icc 0 b at he
  change A x = tangentMatrix (g x)⁻¹ (grad φ x) e at hA'
  change fluxWeight (g x)⁻¹ n hn j = a * (Real.sqrt (S+b))⁻¹ at hw
  have hq : τ^2 * covSquare (A x) (grad f x) ≤ (τ/l)^2 := by
    rw [hA']
    exact projection_error hl hs' ha hS he hg
  have heq : tensorTrace (A x) (K x) + a * (Real.sqrt (S+b))⁻¹ * covL A g f x = τ * f x := by
    rw [← hw]
    exact (trace_covar g K f z n hn x).symm.trans h.equation
  have hz : 0 ≤ (Real.sqrt (S+b))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have H := reparametrized_inequality hs' hz (covSquare_nonneg hA (grad f x)) hq heq
    (hu''.trans_eq h₂)
  refine ⟨e,he,?_⟩
  rw [tangentialValue,← hA',trace_sign]
  rw [covL_eq (A:=A) (g:=g) (f:=φ)] at H
  exact H

end JSPPenrose.FixedProfileJet.Exterior
