import JSPPenrose.AMOuterJacobi

/-! Bochner identity for the logarithm of the Euclidean angle in graph frames. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def projected (h g : Seq) (i : I) : Seq :=
  fun n z => ∑ j, tangent h i j n z * der g j n z

def gradSq (h g : Seq) : Seq := fun n z => ∑ i, der g i n z * projected h g i n z

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}

theorem Gauge.project (G : Gauge R h d v a A T y B w l) (i : I) :
    JL (center R) (projected h (logAngle h d) i) (y i) (B i)
      (-2 * mv B y i - 2 * contract T A i - 2 * mv (sqMat A) y i) := by
  have hk := JL.sum fun j => (G.tangentLap i j).mul (G.jacobi_der j) G.coeff
  refine hk.rewrite (eye_dot y i) ?_ ?_
  · simp only [smul_zero,zero_add]
    exact eye_mul B i
  · simp only [d₁,Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,add_zero,
      Finset.sum_add_distrib]
    rw [eye_dot (fun j => -2 * mv B y j - 2 * contract T A j) i]
    simp_rw [mul_comm (y _) (-2 * _),mul_assoc (-2 : ℝ)]
    rw [← Finset.mul_sum]
    change -2 * mv (sqMat A) y i + _ = _
    ring

theorem sum_square_gradient {X : V₂} (hx : Sym X) (y : V₁) :
    (∑ i, (y i • X i + y i • X i)) = (2 : ℝ) • mv X y := by
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mv,d₁,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i j]; ring

theorem Gauge.gradSq (G : Gauge R h d v a A T y B w l) :
    JL (center R) (Curvature.gradSq h (logAngle h d)) (d₁ y y) ((2 : ℝ) • mv B y)
      (2 * d₂ B B - 4 * d₁ y (mv B y) - 4 * d₁ y (contract T A) -
        2 * d₁ (mv A y) (mv A y)) := by
  have hk := JL.sum fun i => (G.jacobi_der i).mul (G.project i) G.coeff
  refine hk.rewrite rfl (sum_square_gradient G.logsym y) ?_
  rw [← G.sym.mv y (mv A y),← sqMat_mv G.sym]
  change _ = 2 * (∑ i, d₁ (B i) (B i)) - 4 * (∑ i, y i * mv B y i) -
    4 * (∑ i, y i * contract T A i) - 2 * (∑ i, y i * mv (sqMat A) y i)
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end JSPPenrose.AMOuter.Curvature
