import JSPPenrose.ExteriorADMAlgebra

/-! Identification of the differentiated remainder in the ADM formula by equality in a neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

theorem defect_identity {g H : TensorField} {z : SpatialPoint → ℝ} {x : SpatialPoint}
    (hH : DifferentiableAt ℝ H x) (hg : DifferentiableAt ℝ g x)
    (hz : DifferentiableAt ℝ z x) (i j k : SpatialIndex) :
    partialD k (fun y => H y i j - g y i j - 4*z y*(1:CovariantTensor) i j) x =
      entryDefect g H z i j k x := by
  have h₁ : DifferentiableAt ℝ (fun y => H y i j) x :=
    (tensorEntryMap i j).differentiableAt.comp _ hH
  have h₂ : DifferentiableAt ℝ (fun y => g y i j) x :=
    (tensorEntryMap i j).differentiableAt.comp _ hg
  have hw := ((hz.hasFDerivAt.const_mul 4).mul_const ((1:CovariantTensor) i j))
  change fderiv ℝ _ x (spatialDirection k) = _
  rw [fderiv_fun_sub (h₁.fun_sub h₂) hw.differentiableAt,fderiv_fun_sub h₁ h₂,hw.fderiv]
  simp only [entryDefect,sub_apply,smul_apply,smul_eq_mul,grad]
  rw [mul_comm ((1:CovariantTensor) i j)]
  rfl

theorem RegularEnd.energy_error (h : RegularEnd U D q) {H : TensorField}
    (hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ H x)
    (he : ∀ᶠ x in cocompact SpatialPoint, ∀ i j,
      (fun y => H y i j) =ᶠ[𝓝 x] physicalEntry D.n D.hn i j ∘ U.state) :
    EndSmall (q+(q+1)) (fun x => energyFluxIntegrand H x - energyFluxIntegrand U.g x +
      8 * radialContraction (grad U.z) x) := by
  apply adm_remainder
  intro i j k
  apply (h.entry_error k i j).congr
  filter_upwards [h.solves,hd,he] with x hx h₁ h₂
  rw [← defect_identity h₁ (hx.metric.differentiableAt (by simp))
    (hx.second.differentiableAt (by norm_num))]
  have eq : (fun y => H y i j - U.g y i j - 4*U.z y*(1:CovariantTensor) i j)
      =ᶠ[𝓝 x] nonlinearEntry D.n D.hn i j ∘ U.state := by
    filter_upwards [h₂ i j] with y hy
    rw [hy]
    rfl
  unfold partialD
  rw [eq.fderiv_eq]

end JSPPenrose.FixedProfileJet.Exterior
