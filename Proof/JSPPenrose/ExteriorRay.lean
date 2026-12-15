import JSPPenrose.ExteriorLinearEquations
import JSPPenrose.ExteriorFirstDerivative

/-! Sequences for the normalized exterior estimate. Only the normalized jets are required to converge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

structure Ray (D : Parameters) where
  u : ℕ → Fields
  x : ℕ → SpatialPoint
  a : ℕ → ℝ
  m : ℕ → ℝ
  t : ℝ
  T : CovariantTensor
  p : CartesianPoint
  solves : ∀ᶠ i in atTop, D.Solves (u i) (x i)
  large : Tendsto m atTop atTop
  state : Tendsto (fun i => (u i).state (x i)) atTop (𝓝 (flat t))
  zgrad : Tendsto (fun i => (a i)⁻¹ • grad (u i).z (x i)) atTop (𝓝 p)
  fhess : Tendsto (fun i => (a i)⁻¹ • hess (u i).f (x i)) atTop (𝓝 T)
  fsmall : Tendsto (fun i => (a i)⁻¹ * (u i).f (x i)) atTop (𝓝 0)
  first : Tendsto (fun i => (a i)⁻¹ • grad (u i).f (x i)) atTop (𝓝 0)
  second : Tendsto (fun i => ((a i)⁻¹)^2 • grad (u i).f (x i)) atTop (𝓝 0)
  weighted : Tendsto (fun i => m i • grad (u i).f (x i)) atTop (𝓝 0)
  metric : Tendsto (fun i => (a i)⁻¹ • fderiv ℝ (u i).g (x i)) atTop (𝓝 0)
  christ : ∀ k j l, Tendsto (fun i => gamma (u i).g (x i) k j l) atTop (𝓝 0)
  small : ∀ k j l, Tendsto (fun i => (a i)⁻¹ * gamma (u i).g (x i) k j l) atTop (𝓝 0)
  dchrist : ∀ v k j l,
    Tendsto (fun i => (a i)⁻¹ * partialD v (fun y => gamma (u i).g y k j l) (x i)) atTop (𝓝 0)
  qzero : Tendsto (fun i => (u i).q (x i) / (a i)^2) atTop (𝓝 0)
  rzero : Tendsto (fun i => (u i).r (x i)) atTop (𝓝 0)

variable {D : Parameters} (R : Ray D)

theorem Ray.coefficient :
    Tendsto (fun i => D.A (R.u i) (R.x i)) atTop (𝓝 1) := by
  rw [← mat_flat D.n D.hn R.t]
  exact (coefficients_smooth D.n D.hn R.t).1.continuousAt.tendsto.comp R.state

theorem Ray.multiplier :
    Tendsto (fun i => factor D.n D.hn ((R.u i).state (R.x i))) atTop
      (𝓝 (factor D.n D.hn (flat R.t))) :=
  (coefficients_smooth D.n D.hn R.t).2.2.1.continuousAt.tendsto.comp R.state

theorem Ray.c_trend :
    Tendsto (fun i => D.c (R.u i) (R.x i)) atTop
      (𝓝 (D.τ * mass D.n D.hn (flat R.t))) :=
  tendsto_const_nhds.mul ((coefficients_smooth D.n D.hn R.t).2.1.continuousAt.tendsto.comp R.state)

theorem Ray.regular :
    ∀ᶠ i in atTop, ContDiffAt ℝ 1 (D.A (R.u i)) (R.x i) ∧
      ContDiffAt ℝ 1 (D.B (R.u i)) (R.x i) ∧ DifferentiableAt ℝ (D.c (R.u i)) (R.x i) := by
  obtain ⟨ha,hc,_,hb⟩ := coefficients_smooth D.n D.hn R.t
  filter_upwards [R.solves,R.state.eventually ((ha.of_le (m:=1) (by simp)).eventually (by norm_num)),
    R.state.eventually ((hb.of_le (m:=1) (by simp)).eventually (by norm_num)),
    R.state.eventually ((hc.of_le (m:=1) (by simp)).eventually (by norm_num))] with i h a b c
  exact ⟨a.comp _ h.state_C1,b.comp _ h.state_C1,
    ((c.comp _ h.state_C1).differentiableAt one_ne_zero).const_mul _⟩

end JSPPenrose.FixedProfileJet.Exterior
