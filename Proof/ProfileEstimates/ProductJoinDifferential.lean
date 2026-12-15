module

public import ProfileEstimates.ReflectedJoin
public import WeakPenrose.CriticalBochnerWeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates Filter Set Matrix
open scoped Topology Manifold

/-- A product collar near a point in its two-sided coordinate chart. -/
structure ProductCollarAt (g : TensorField) (x : SpatialPoint) : Prop where
  normalRow : ∀ i, (fun y => g y 0 i) =ᶠ[𝓝 x] (fun _ => if i = 0 then 1 else 0)
  normalColumn : ∀ i, (fun y => g y i 0) =ᶠ[𝓝 x] (fun _ => if i = 0 then 1 else 0)
  stationary : ∀ i k, (fun y => partialDerivative 0 (fun z => g z i k) y) =ᶠ[𝓝 x] (fun _ => 0)

private theorem partial_zero_of_locally_constant {f : SpatialPoint → ℝ} {x : SpatialPoint} {c : ℝ}
    (h : f =ᶠ[𝓝 x] (fun _ => c)) (i : SpatialIndex) : partialDerivative i f x = 0 := by
  unfold partialDerivative
  rw [h.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

theorem product_christoffel_normal_germ (g : TensorField) (x : SpatialPoint) (h : ProductCollarAt g x)
    (a j : SpatialIndex) : (fun y => coordinateChristoffel g y a 0 j) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hnear (k : SpatialIndex) : ∀ᶠ y in 𝓝 x,
      partialDerivative 0 (fun z => g z k j) y = 0 ∧
      partialDerivative j (fun z => g z 0 k) y = 0 ∧
      partialDerivative k (fun z => g z 0 j) y = 0 := by
    filter_upwards [h.stationary k j, (h.normalRow k).eventuallyEq_nhds, (h.normalRow j).eventuallyEq_nhds] with y hs hr hc
    exact ⟨hs, partial_zero_of_locally_constant hr j, partial_zero_of_locally_constant hc k⟩
  filter_upwards [Filter.eventually_all.mpr hnear] with y hy
  unfold coordinateChristoffel
  simp only [(hy _).1, (hy _).2.1, (hy _).2.2, add_zero, sub_zero, mul_zero, Finset.sum_const_zero, zero_div]

/-- The normal Ricci component in the actual coordinate curvature formula
vanishes on a product collar. The tangential metric may be curved. -/
theorem product_ricci_normal (g : TensorField) (x : SpatialPoint) (h : ProductCollarAt g x) :
    coordinateRicci g x 0 0 = 0 := by
  have hΓ := product_christoffel_normal_germ g x h
  have hpoint (a j : SpatialIndex) : coordinateChristoffel g x a 0 j = 0 := (hΓ a j).self_of_nhds
  unfold coordinateRicci
  simp only [partial_zero_of_locally_constant (hΓ _ _) _, hpoint, mul_zero, sub_zero,
    Finset.sum_const_zero, add_zero]

/-- If a trace flux agrees locally with f times a differentiable coefficient,
only the derivative of f survives where f vanishes. -/
theorem divergence_of_vanishing_trace_factor (x : SpatialPoint) (f : SpatialPoint → ℝ)
    (R A : SpatialIndex → SpatialPoint → ℝ) (hf : DifferentiableAt ℝ f x) (hz : f x = 0)
    (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hR : ∀ i, R i =ᶠ[𝓝 x] (fun y => f y * A i y)) :
    (∑ i, partialDerivative i (R i) x) = ∑ i, partialDerivative i f x * A i x := by
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDerivative
  rw [(hR i).fderiv_eq, fderiv_fun_mul hf (hA i), hz]
  simp [mul_comm]

/-- The differentiated tensor-free first equation yields the capillary term
without differentiating any Hessian. The scalar weight is the exact factor
multiplying the unweighted projected trace in the Bochner flux decomposition. -/
theorem trace_flux_divergence_at_join
    (x : SpatialPoint) (f t density trace : SpatialPoint → ℝ)
    (grad : SpatialPoint → CartesianPoint) (D : SpatialPoint → ℝ) (scale τ : ℝ)
    (hf : DifferentiableAt ℝ f x) (hz : f x = 0)
    (hA : ∀ i, DifferentiableAt ℝ (fun y => density y * Real.exp (2*t y) *
      (profileLapse scale (t y))^2 * τ * grad y i) x)
    (hfirst : ∀ᶠ y in 𝓝 x, profileLapse scale (t y) / Real.sqrt (D y) * trace y = τ * f y) :
    (∑ i, partialDerivative i (fun y => density y * (Real.exp (2*t y) *
        (profileLapse scale (t y))^3 / Real.sqrt (D y)) * trace y * grad y i) x) =
      density x * Real.exp (2*t x) * (profileLapse scale (t x))^2 * τ *
        (∑ i, partialDerivative i f x * grad x i) := by
  let A := fun i y => density y * Real.exp (2*t y) * (profileLapse scale (t y))^2 * τ * grad y i
  let R := fun i y => density y * (Real.exp (2*t y) * (profileLapse scale (t y))^3 /
        Real.sqrt (D y)) * trace y * grad y i
  have hR (i : SpatialIndex) : R i =ᶠ[𝓝 x] (fun y => f y * A i y) := by
    filter_upwards [hfirst] with y hy
    dsimp only [R, A]
    linear_combination (density y * Real.exp (2*t y) * (profileLapse scale (t y))^2 * grad y i) * hy
  rw [divergence_of_vanishing_trace_factor x f R A hf hz hA hR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by dsimp [A]; ring

end JSPPenrose.FixedProfileJet
