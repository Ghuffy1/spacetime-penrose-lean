import JSPPenrose.DeformedDensity
import JSPPenrose.ConformalDelta

/-! First derivatives, linearity and product rule for coordinate flux densities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {g : TensorField} {u : SpatialPoint → ℝ} {x : SpatialPoint}
  {v w : SpatialPoint → CartesianPoint}

theorem D1.differentiableAt (h : D1 v x) : DifferentiableAt ℝ v x :=
  differentiableAt_pi.mpr h

theorem D1.add (hv : D1 v x) (hw : D1 w x) : D1 (v+w) x :=
  fun i => (hv i).add (hw i)

theorem D1.sub (hv : D1 v x) (hw : D1 w x) : D1 (v-w) x :=
  fun i => (hv i).sub (hw i)

theorem D1.smul (hv : D1 v x) (hu : DifferentiableAt ℝ u x) :
    D1 (fun y => u y • v y) x := fun i => hu.mul (hv i)

theorem D1.flux (hv : D1 v x) (hd : ContDiffAt ℝ 1 g x) (hg : (g x).PosDef) :
    D1 (vectorFlux g v) x := hv.smul (density_differentiable hd hg)

theorem D1.raised (hv : D1 v x) (hd : ContDiffAt ℝ 1 g x) (hg : (g x).PosDef) :
    D1 (fun y => (g y)⁻¹ *ᵥ v y) x := by
  have hi := contDiffAt_tensor_inverse_order 1 hd hg.det_pos.ne'
  intro i
  change DifferentiableAt ℝ (fun y => ∑ j, (g y)⁻¹ i j * v y j) x
  apply DifferentiableAt.fun_sum
  intro j _
  exact (component_differentiable hi i j).mul (hv j)

theorem div_congr (h : v =ᶠ[𝓝 x] w) : div v x = div w x := by
  apply Finset.sum_congr rfl
  intro i _
  have eq : (fun y => v y i) =ᶠ[𝓝 x] (fun y => w y i) := h.mono fun y hy => congrFun hy i
  unfold partialDerivative
  rw [eq.fderiv_eq]

theorem div_add (hv : D1 v x) (hw : D1 w x) :
    div (v+w) x = div v x + div w x := by
  unfold div
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,partialDerivative,fderiv_fun_add (hv i) (hw i),add_apply]

theorem div_sub (hv : D1 v x) (hw : D1 w x) :
    div (v-w) x = div v x - div w x := by
  unfold div
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => partialDerivative_sub (hv i) (hw i) i

theorem div_smul (hu : DifferentiableAt ℝ u x) (hv : D1 v x) :
    div (fun y => u y • v y) x = (∑ i, partialDerivative i u x * v x i) + u x * div v x := by
  unfold div
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => partialDerivative_mul hu (hv i) i

theorem div_const (a : ℝ) (hv : D1 v x) : div (fun y => a • v y) x = a * div v x := by
  rw [div_smul (u := fun _ => a) (differentiableAt_const a) hv]
  simp only [partialDerivative_const,zero_mul,Finset.sum_const_zero,zero_add]

theorem div_gradient (hd : ContDiffAt ℝ 1 g x) (hp : (g x).PosDef)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i)) (hu : ContDiffAt ℝ 2 u x) :
    div (vectorFlux g (coordinateGradient g u)) x = density g x * coordinateLaplacian g u x := by
  have dh := contDiffAt_coordinateGradient_order 1 hd hu hp.det_pos.ne'
  have dv : D1 (coordinateGradient g u) x := fun i =>
    (contDiffAt_pi.mp dh i).differentiableAt (by norm_num)
  have a := density_divergence g (coordinateGradient g u) hd hp dv
  simp_rw [gradient_derivative g u hd hp hs hu] at a
  unfold div vectorFlux density coordinateLaplacian tensorTrace
  simp only [Pi.smul_apply,smul_eq_mul]
  exact a

end JSPPenrose.Deformation
