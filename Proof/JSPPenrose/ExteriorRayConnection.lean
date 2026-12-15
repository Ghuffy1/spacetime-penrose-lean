import JSPPenrose.ExteriorRayDerivative

/-! Estimates for the normalized connection terms in the differentiated equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem cv {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) : Converges f :=
  ⟨_,h⟩

theorem Ray.connect (k : SpatialIndex) :
    Converges (fun i => (R.a i)⁻¹ * connection (D.A (R.u i)) (R.u i).g (R.x i) k) := by
  simp only [connection,Finset.mul_sum]
  apply Converges.sum
  intro j
  apply Converges.sum
  intro l
  refine ((cv (entry R.coefficient j l)).mul (cv (R.small k j l))).congr ?_
  exact Eventually.of_forall fun i => mul_left_comm _ _ _

theorem Ray.dconnect (v k : SpatialIndex) :
    Converges (fun i => (R.a i)⁻¹ *
      partialD v (fun y => connection (D.A (R.u i)) (R.u i).g y k) (R.x i)) := by
  have h : Converges (fun i => ∑ j, ∑ l,
      ((R.a i)⁻¹ * tensorPartialDerivative v (D.A (R.u i)) (R.x i) j l *
        gamma (R.u i).g (R.x i) k j l +
       D.A (R.u i) (R.x i) j l * ((R.a i)⁻¹ *
        partialD v (fun y => gamma (R.u i).g y k j l) (R.x i)))) := by
    apply Converges.sum
    intro j
    apply Converges.sum
    intro l
    exact ((R.dA v j l).mul (cv (R.christ k j l))).add
      ((cv (entry R.coefficient j l)).mul (cv (R.dchrist v k j l)))
  refine h.congr ?_
  filter_upwards [R.solves,R.regular] with i hi hr
  rw [hi.connect_derivative hr.1]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem Ray.first_rhs (v : SpatialIndex) :
    Converges (fun i => ((R.a i)⁻¹)^2 * partialD v (D.firstRhs (R.u i)) (R.x i)) := by
  have h : Converges (fun i => ∑ k, ((R.a i)⁻¹ *
      partialD v (fun y => connection (D.A (R.u i)) (R.u i).g y k) (R.x i) *
      ((R.a i)⁻¹ * grad (R.u i).f (R.x i) k) +
      (R.a i)⁻¹ * connection (D.A (R.u i)) (R.u i).g (R.x i) k *
        ((R.a i)⁻¹ * hess (R.u i).f (R.x i) v k))) := by
    apply Converges.sum
    intro k
    exact ((R.dconnect v k).mul (cv (R.first.apply_nhds k))).add
      ((R.connect k).mul (cv (entry R.fhess v k)))
  have b := ((R.dc v).mul (cv R.fsmall)).add
    ((cv R.c_trend).mul (cv (R.second.apply_nhds v)))
  refine (b.add h).congr ?_
  filter_upwards [R.solves,R.regular] with i hi hr
  rw [hi.rhs_derivative hr.1 hr.2.2,mul_add,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · simp only [Pi.smul_apply,smul_eq_mul]
    ring
  apply Finset.sum_congr rfl
  intro k _
  ring

end JSPPenrose.FixedProfileJet.Exterior
