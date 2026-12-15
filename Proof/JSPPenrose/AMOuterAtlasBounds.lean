import JSPPenrose.AMOuterAtlas
import JSPPenrose.AMOuterHeightCurvature

/-! Comparison of intrinsic and coordinate steepness and viscosity powers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}
open Curvature Curvature.Higher

theorem upper_inv {A : Background} (hn : Normalized A x) :
    ∀ᶠ y in 𝓝 x, ∀ v, bil (invAt A y) v v ≤ 2*d₁ v v := by
  have he : invAt A x = eye := funext fun i => funext fun j => hn.orth i j
  have hm : Tendsto (invAt A) (𝓝 x) (𝓝 eye) := by
    rw [← he,tendsto_pi_nhds]
    exact fun i => tendsto_pi_nhds.mpr fun j => (hn.metric i j).smooth.continuousAt
  have hh : Tendsto (fun y => eye + eye - invAt A y) (𝓝 x) (𝓝 eye) := by
    simpa only [add_sub_cancel_right] using (tendsto_const_nhds (x:=eye+eye)).sub hm
  have hp : coercive eye 1 := fun v => by rw [bil_eye,one_mul]
  filter_upwards [hh.eventually (coercive_near hp zero_lt_one)] with y hy v
  have h := hy v
  rw [zero_mul,bil_sub,bil_add,bil_eye] at h
  linarith only [h]

theorem lower_slope (hx : x ∈ c.chart.target)
    (hb : ∀ v, bil (invAt (background c D) x) v v ≤ 2*d₁ v v)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hw : 2 ≤ D.jangWeight u (c.chart.symm x)) :
    1 ≤ d₁ (grad (u ∘ c.chart.symm) x) (grad (u ∘ c.chart.symm) x) := by
  have hh := pow_le_pow_left₀ (by norm_num) hw 2
  rw [← weight D hx hu,Wsq] at hh
  linarith only [hh,hb (grad (u ∘ c.chart.symm) x)]

theorem coordinate_viscosity {j n : ℕ} (hx : x ∈ c.chart.target)
    (hd : ∀ i : SpatialIndex, c.metricInCoordinates D x i i ≤ 2)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hν : 0 ≤ ν)
    (hn : j ≤ n) (hh : ν * D.jangWeight u (c.chart.symm x)^n ≤ 1) :
    ν * Real.sqrt (Wsq eye (grad (u ∘ c.chart.symm) x))^j ≤ 3^j := by
  have h := coordinate_slope hx hd hu zero_le_one
  rw [cosine,div_inv_eq_mul,one_mul,one_mul,← Wsq_eye] at h
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h j
  rw [mul_pow] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ hν).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Gradient.weight_one _ _ _) hn) hν).trans hh)

end JSPPenrose.AMOuter.Chart
