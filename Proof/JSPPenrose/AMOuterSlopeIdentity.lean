import JSPPenrose.AMOuterCurvature

/-! Graph curvature and logarithmic angle combine to a sum of row norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff
variable {x : SpatialPoint} {f : Field} {H : V₂}

theorem pd_sum {ι : Type*} [Fintype ι] {g : ι → Field} (h : ∀ i, Germ (g i) x) (a : I) :
    pd a (fun y => ∑ i, g i y) x = ∑ i, pd a (g i) x :=
  partialDerivative_sum Finset.univ (fun i _ => (h i).diff) _

theorem grad_d₁ (h : Germ f x) (a : I) :
    pd a (fun y => d₁ (grad f y) (grad f y)) x = 2 * mv (hess f x) (grad f x) a := by
  let g : I → Field := fun i y => pd i f y * pd i f y
  have hk (i : I) : Germ (g i) x := (h.pdiff i).mul (h.pdiff i)
  rw [show (fun y => d₁ (grad f y) (grad f y)) = (fun y => ∑ i, g i y) by rfl, pd_sum hk]
  unfold mv d₁
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [g, hess, grad]
  rw [pd_mul (h.pdiff i) (h.pdiff i), pd_comm h a i]
  ring

theorem grad_heightLog (h : Germ f x) :
    grad (heightLog f) x =
      (-(Wsq eye (grad f x))⁻¹) • mv (hess f x) (grad f x) := by
  have hg : Germ (fun y => d₁ (grad f y) (grad f y)) x :=
    germ_sum fun i => (h.pdiff i).mul (h.pdiff i)
  have hp := Wsq_eye_pos (grad f x)
  rw [Wsq_eye] at hp ⊢
  have hw := (germ_const x 1).add hg
  ext i
  change pd i (fun y => -1 / 2 * Real.log (1 + d₁ (grad f y) (grad f y))) x = _
  rw [pd_mul (germ_const _ _) (hw.log hp.ne'), pd_const,
    pd_unary hw (Real.hasDerivAt_log hp.ne'), pd_add (germ_const _ _) hg, pd_const, grad_d₁ h,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem compose_slope (h : Sym H) (p : V₁) (i j : I) :
    compose (graphInv eye p) H i j =
      H i j - (Wsq eye p)⁻¹ * p i * mv H p j := by
  unfold compose
  have ha (a : I) : graphInv eye p i a * H a j =
      eye i a * H j a - (Wsq eye p)⁻¹ * p i * (H j a * p a) := by
    simp only [graphInv, mv_eye, Pi.sub_apply, Pi.smul_apply, ot, smul_eq_mul,h a j]
    ring
  simp_rw [ha]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h i j]
  change d₁ (eye i) (H j) - _ = _
  rw [d₁_eye]
  rfl

theorem square_slope (h : Sym H) (p : V₁) :
    squareTrace (graphInv eye p) H = d₂ H H -
      2 * (Wsq eye p)⁻¹ * d₁ (mv H p) (mv H p) +
      (Wsq eye p)⁻¹ ^ 2 * d₁ p (mv H p) ^ 2 := by
  let t := (Wsq eye p)⁻¹
  let v := mv H p
  let q := fun i j => t * v i * (H i j * p j)
  have hh (i j : I) : compose (graphInv eye p) H i j * compose (graphInv eye p) H j i =
      H i j * H i j - q i j - q j i + t ^ 2 * (p i * v i) * (p j * v j) := by
    rw [compose_slope h, compose_slope h]
    dsimp only [q,t,v]
    rw [h i j]
    ring
  have he : (∑ i, ∑ j, q i j) = t * d₁ v v := by
    unfold d₁
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    exact (Finset.mul_sum _ (fun j => H i j * p j) _).symm
  have he' : (∑ i, ∑ j, q j i) = t * d₁ v v := Finset.sum_comm.trans he
  have hp : (∑ i, ∑ j, t ^ 2 * (p i * v i) * (p j * v j)) = t ^ 2 * d₁ p v ^ 2 := by
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [d₁,sq,mul_assoc]
  unfold squareTrace
  simp_rw [hh]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [he, he', hp]
  change d₂ H H - t * d₁ v v - t * d₁ v v + t ^ 2 * d₁ p v ^ 2 =
    d₂ H H - 2 * t * d₁ v v + t ^ 2 * d₁ p v ^ 2
  ring

theorem size_identity (h : Germ f x) :
    size f x = (Wsq eye (grad f x))⁻¹ * (d₂ (hess f x) (hess f x) -
      (Wsq eye (grad f x))⁻¹ * d₁ (mv (hess f x) (grad f x)) (mv (hess f x) (grad f x))) := by
  rw [size,origCurv,origGrad,square_slope (hess_sym h),grad_heightLog h,
    bil_smul_left,bil_smul_right,bil_graphInv,bil_eye,bil_eye,d₁_comm _ (grad f x)]
  ring

end JSPPenrose.AMOuter.Curvature
