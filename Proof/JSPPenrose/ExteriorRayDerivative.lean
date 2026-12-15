import JSPPenrose.ExteriorRayLimits

/-! The normalized first derivatives of all coefficients converge, without bounds on the unscaled second jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

def Ray.increment (k : SpatialIndex) : State := (0,R.p k,R.T k)

theorem Ray.derivative_state (k : SpatialIndex) :
    Tendsto (fun i => (R.a i)⁻¹ • fderiv ℝ (R.u i).state (R.x i) (spatialDirection k))
      atTop (𝓝 (R.increment k)) := by
  have ht : Tendsto (fun i => ((R.a i)⁻¹ • hess (R.u i).f (R.x i)) k) atTop (𝓝 (R.T k)) :=
    tendsto_pi_nhds.mpr (entry R.fhess k)
  have hm := clm_limit R.metric (tendsto_const_nhds (x:=spatialDirection k))
  refine (hm.prodMk_nhds ((R.zgrad.apply_nhds k).prodMk_nhds ht)).congr' ?_
  filter_upwards [R.solves] with i h
  rw [h.state_derivative]
  rfl

theorem Ray.chain_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : State → E} (hF : ContDiffAt ℝ ∞ F (flat R.t)) (k : SpatialIndex) :
    Tendsto (fun i => (R.a i)⁻¹ • fderiv ℝ (F ∘ (R.u i).state) (R.x i) (spatialDirection k))
      atTop (𝓝 (fderiv ℝ F (flat R.t) (R.increment k))) := by
  have h := (hF.continuousAt_fderiv (by simp)).tendsto.comp R.state
  refine (clm_limit h (R.derivative_state k)).congr' ?_
  filter_upwards [R.solves,R.state.eventually
      ((hF.of_le (m:=1) (by simp)).eventually (by norm_num))] with i hi hfi
  rw [fderiv_comp _ (hfi.differentiableAt one_ne_zero)
    (hi.state_C1.differentiableAt one_ne_zero),ContinuousLinearMap.comp_apply]
  exact map_smul _ _ _

theorem Ray.tensor_limit_entry {F : State → CovariantTensor} (hF : ContDiffAt ℝ ∞ F (flat R.t))
    (k j l : SpatialIndex) :
    Converges (fun i => (R.a i)⁻¹ *
      tensorPartialDerivative k (F ∘ (R.u i).state) (R.x i) j l) := by
  refine ⟨_,(entry (R.chain_limit hF k) j l).congr' ?_⟩
  filter_upwards [R.solves,R.state.eventually
      ((hF.of_le (m:=1) (by simp)).eventually (by norm_num))] with i hi hfi
  rw [tensorPartialDerivative_eq_fderiv
    ((hfi.comp _ hi.state_C1).differentiableAt one_ne_zero)]
  rfl

theorem Ray.dA (k j l : SpatialIndex) :
    Converges (fun i => (R.a i)⁻¹ * tensorPartialDerivative k (D.A (R.u i)) (R.x i) j l) :=
  R.tensor_limit_entry (coefficients_smooth D.n D.hn R.t).1 k j l

theorem Ray.dB (k j l : SpatialIndex) :
    Converges (fun i => (R.a i)⁻¹ * tensorPartialDerivative k (D.B (R.u i)) (R.x i) j l) :=
  R.tensor_limit_entry (coefficients_smooth D.n D.hn R.t).2.2.2 k j l

theorem Ray.dc (k : SpatialIndex) :
    Converges (fun i => (R.a i)⁻¹ * partialD k (D.c (R.u i)) (R.x i)) := by
  have h : ContDiffAt ℝ ∞ (fun y => D.τ * mass D.n D.hn y) (flat R.t) :=
    contDiffAt_const.mul (coefficients_smooth D.n D.hn R.t).2.1
  exact ⟨_,R.chain_limit h k⟩

end JSPPenrose.FixedProfileJet.Exterior
