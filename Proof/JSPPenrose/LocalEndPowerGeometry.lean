module
public import ProfileEstimates.PowerEndBarrier
import all ProfileEstimates.PowerEndBarrier
public import TwoEndedOuterUnique
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Bundle Elliptic CoupledWarp Matrix Filter Set Metric Manifold SmoothCoordinateChart

open scoped Topology Manifold ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- The quantitative AF bound in a local smooth end chart forces both radial matrices to
approach the identity. Only the first derivative of the metric is used. -/
theorem local_AF_radial_limits (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (base rate:ℝ) (hrate:0<rate) (hchart:∀ x:SpatialPoint, base<‖x‖ → x∈c.chart.target)
    (hdec : TensorDecay 1 rate (fun x => c.metricInCoordinates data x-1)) :
    let g := c.metricInCoordinates data
    Tendsto (fun x => (g x)⁻¹) (cocompact SpatialPoint) (𝓝 1) ∧
      Tendsto (coordinateHessian g quadraticRadius) (cocompact SpatialPoint) (𝓝 1) := by
  intro g
  have hg : Tendsto g (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [g,sub_add_cancel,zero_add] using (hdec.tendsto_zero hrate).add_const (1:CovariantTensor)
  have hscalar : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1:CovariantTensor).det) := by
    have heq : (Ring.inverse : ℝ → ℝ)=Inv.inv := by ext x;exact Ring.inverse_eq_inv x
    rw [Matrix.det_one,heq]
    exact continuousAt_inv₀ one_ne_zero
  have hI : Tendsto (fun x => (g x)⁻¹) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,inv_one] using (continuousAt_matrix_inv (1:CovariantTensor) hscalar).tendsto.comp hg
  refine ⟨hI,?_⟩
  obtain ⟨C,hC,r,hr,dec⟩ := hdec
  have hn := tendsto_norm_cocompact_atTop (E:=SpatialPoint)
  have hb := hI.norm.eventually_lt_const (lt_add_one ‖(1:CovariantTensor)‖)
  have hadd : Tendsto (fun x => coordinateHessian g quadraticRadius x-1) (cocompact SpatialPoint) (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x:SpatialPoint => ((27/2:ℝ)*(‖(1:CovariantTensor)‖+1)*C)*‖x‖^(-rate))
    · filter_upwards [hn.eventually_gt_atTop base,hn.eventually_gt_atTop r,hb] with x hx hrx hxI
      have hnx := hr.trans hrx
      have hfst : ‖fderiv ℝ g x‖≤C*‖x‖^(-(rate+1)) := by
        simpa only [g,norm_iteratedFDeriv_one,fderiv_sub_const,Nat.cast_one] using dec 1 le_rfl x hrx
      have hpow : ‖x‖^(-(rate+1))*‖x‖=‖x‖^(-rate) := by
        simpa only [show -(rate+1)+1 = -rate by ring,Real.rpow_one] using (Real.rpow_add hnx (-(rate+1)) 1).symm
      calc _ ≤ (27/2:ℝ)*‖(g x)⁻¹‖*‖fderiv ℝ g x‖*‖x‖ :=
              norm_coordinateHessian_quadraticRadius_sub_one_le ((c.metricInCoordinates_contDiffAt data (hchart x hx)).differentiableAt (by simp))
           _ ≤ (27/2:ℝ)*(‖(1:CovariantTensor)‖+1)*(C*‖x‖^(-(rate+1)))*‖x‖ := by gcongr <;> assumption
           _ = _ := by rw [show (27/2:ℝ)*(‖(1:CovariantTensor)‖+1)*(C*‖x‖^(-(rate+1)))*‖x‖ =
                   ((27/2:ℝ)*(‖(1:CovariantTensor)‖+1)*C)*(‖x‖^(-(rate+1))*‖x‖) by ring,hpow]
    · simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop hrate).comp hn).const_mul ((27/2:ℝ)*(‖(1:CovariantTensor)‖+1)*C)
  simpa only [sub_add_cancel,zero_add] using hadd.add_const (1:CovariantTensor)

/-- On either smooth exterior chart, every radially aligned first jet has strictly
negative inverse-power barrier trace at large radius. The radius is uniform in the jet. -/
theorem local_AF_radial_power_sign (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (base rate β:ℝ) (hrate:0<rate) (hβ:0<β) (hβ₁:β<1) (hchart:∀ x:SpatialPoint, base<‖x‖ → x∈c.chart.target)
    (hdec : TensorDecay 1 rate (fun x => c.metricInCoordinates data x-1)) :
    ∃ r > (0:ℝ), ∀ x : SpatialPoint, r<‖x‖ → ∀ (scale:ℝ) (hs:0<scale) (j:Input) (α:ℝ),
      (∀ i,j.2.2.1 i=α*x i) →
      let g := c.metricInCoordinates data
      (∑ i, ∑ k, tracePrincipal (g x)⁻¹ scale hs j i k * coordinateHessian g (fun y:SpatialPoint => ‖y‖^(-β)) x i k)<0 := by
  let g := c.metricInCoordinates data
  let B := coordinateHessian g quadraticRadius
  obtain ⟨hI,hB⟩ := local_AF_radial_limits c data base rate hrate hchart hdec
  have hall := (hI.prodMk_nhds hB).eventually (uniform_radial_sign β hβ hβ₁)
  obtain ⟨S,hS,hout⟩ := mem_cocompact.mp hall
  obtain ⟨r,hr,hbound⟩ := hS.isBounded.exists_pos_norm_le
  refine ⟨r,hr,?_⟩
  intro x hx scale hs j α hdf
  let e : SpatialPoint := ‖x‖⁻¹ • x
  let G := (g x)⁻¹
  let v := G *ᵥ (fun i => e i)
  let m := correction G scale hs j
  have hn := hr.trans hx
  have hnx := norm_pos_iff.mp hn
  have he : ‖e‖ = 1 := by simp [e,norm_smul,hn.ne']
  have hei (i : SpatialIndex) : e i = x i/‖x‖ := by simp [e,div_eq_inv_mul]
  obtain ⟨htr,hdir⟩ := hout (show x ∉ S from fun h => hx.not_ge (hbound x h)) e he
  change radialTrace β G (B x) e < 0 at htr
  change 0 < radialDirection β G (B x) e at hdir
  have hcov : j.2.2.1 = (α*‖x‖) • (fun i : SpatialIndex => e i) := by
    ext i
    rw [hdf]; simp only [Pi.smul_apply,smul_eq_mul,hei]; field_simp [hn.ne']
  have hgrad (i : SpatialIndex) : gradient G j i = (α*‖x‖)*v i := by
    simp [gradient,hcov,Matrix.mulVec_smul,v]
  have hm : 0 ≤ m := by
    apply mul_nonneg _ (sq_nonneg _)
    exact div_nonneg (by linarith only [(profileSlope_bounds hs.le (height G scale hs j)).1]) (response_pos G scale hs j).le
  have hcoef : 0 ≤ m*(α*‖x‖)^2 := mul_nonneg hm (sq_nonneg _)
  have hsign : radialTrace β G (B x) e-m*(α*‖x‖)^2*radialDirection β G (B x) e < 0 :=
    by linarith only [htr,mul_nonneg hcoef hdir.le]
  apply lt_of_eq_of_lt _ (mul_neg_of_pos_of_neg (mul_pos hβ (Real.rpow_pos_of_pos hn (-β-2))) hsign)
  
  change (∑ i, ∑ k, tracePrincipal G scale hs j i k * _) = _
  simp only [coordinateHessian_inverse_power (c.metricInCoordinates data) β x hnx,← hei,tracePrincipal,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply,hgrad,radialTrace,radialDirection,mul_sub,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [radialMatrix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _


  dsimp only [v,m,B,g]
  ring


end JSPPenrose.FixedProfileJet
