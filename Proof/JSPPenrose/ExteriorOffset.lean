import JSPPenrose.ExteriorSecondForm
import JSPPenrose.QuadraticRadiusHessian

/-! The localized test function has an exact trace correction and the same derivative at the center. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {u : SpatialPoint → ℝ} {x : SpatialPoint}

theorem form_entry_eq (h : ContDiffAt ℝ 2 u x) (i j : SpatialIndex) :
    formEntry (secondForm u x) i j = hess u x i j := by
  have h' := ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have d := (h'.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (spatialDirection j) x)).fderiv
  change _ = fderiv ℝ (fun z => fderiv ℝ u z (spatialDirection j)) x (spatialDirection i)
  rw [d]
  simp [formEntry,secondForm]

def offset (u : SpatialPoint → ℝ) (p : SpatialPoint) (a : ℝ) :=
  u + a • (fun z => quadraticRadius (-p+z))

theorem offset_eq (u : SpatialPoint → ℝ) (p : SpatialPoint) (a : ℝ) (y : SpatialPoint) :
    offset u p a y = u y + a/2 * ‖y-p‖^2 := by
  simp only [offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul,quadraticRadius,neg_add_eq_sub]
  ring

theorem offset_smooth (hu : ContDiffAt ℝ 2 u x) (p : SpatialPoint) (a : ℝ) :
    ContDiffAt ℝ 2 (offset u p a) x := by
  have hq : ContDiff ℝ 2 quadraticRadius := quadraticRadius_contDiff.of_le (by simp)
  have hr : ContDiffAt ℝ 2 (fun z => quadraticRadius (-p+z)) x := by fun_prop
  exact hu.add (contDiffAt_const.smul hr)

theorem form_offset (hu : ContDiffAt ℝ 2 u x) (p : SpatialPoint) (a : ℝ) (i j : SpatialIndex) :
    formEntry (secondForm (offset u p a) x) i j = hess u x i j + a*(1 : CovariantTensor) i j := by
  have hq : ContDiff ℝ 2 quadraticRadius := quadraticRadius_contDiff.of_le (by simp)
  have hr : ContDiffAt ℝ 2 (fun z => quadraticRadius (-p+z)) x := by fun_prop
  let v : Fin 2 → SpatialPoint := ![spatialDirection i,spatialDirection j]
  have he (f : SpatialPoint → ℝ) (y : SpatialPoint) :
      iteratedFDeriv ℝ 2 f y v = formEntry (secondForm f y) i j := by
    rw [iteratedFDeriv_two_apply]; rfl
  have h' : ContDiffAt ℝ 2 (a • fun z => quadraticRadius (-p+z)) x :=
    contDiffAt_const.smul hr
  rw [← he,offset,iteratedFDeriv_add_apply hu h',
    iteratedFDeriv_const_smul_apply hr,iteratedFDeriv_comp_add_left,
    add_apply,smul_apply,smul_eq_mul,he,he,
    form_entry_eq hu,form_entry_eq hq.contDiffAt]
  exact congrArg (fun y => hess u x i j + a*y) (quadraticRadius_second_partial i j _)

theorem contract_offset (hu : ContDiffAt ℝ 2 u x) (p : SpatialPoint) (a : ℝ) (A : TensorField) :
    contract (A x) (secondForm (offset u p a) x) = L A u x + a * ∑ i, A x i i := by
  simp only [contract,form_offset hu,L,mul_add,Finset.sum_add_distrib,Matrix.one_apply]
  simp [mul_ite,Finset.mul_sum,mul_comm]

theorem near_trace {A : CovariantTensor} (ha : ∀ i j, |(A-1) i j| ≤ 1/1000) :
    ∑ i, A i i ≤ 6 := by
  have h (i) : A i i ≤ 2 := by
    have h₁ := (abs_le.mp (ha i i)).2
    rw [Matrix.sub_apply,Matrix.one_apply_eq] at h₁
    linarith only [h₁]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans_eq ?_
  norm_num [SpatialIndex]

end JSPPenrose.FixedProfileJet.Exterior
