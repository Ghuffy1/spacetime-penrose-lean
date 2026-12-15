import JSPPenrose.BrayHalfMetricControl

/-! At infinity, every far rescaled ball has the uniform metric control. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Diffuse.Capacity
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix.Norms.Elementwise
open CompactFlatHessian
variable {G A : TensorField} {L : SpatialPoint → SpatialPoint}
  {u : SpatialPoint → ℝ} {x z : SpatialPoint} {B R q r : ℝ}

theorem on_rescaled_balls {P : SpatialPoint → Prop} (h : ∀ᶠ x in cocompact SpatialPoint, P x) :
    ∀ᶠ r : ℝ in atTop, ∀ z : SpatialPoint, ‖z‖ = 4 * r →
      ∀ x ∈ closedBall (0 : SpatialPoint) 2, P (z + r • x) := by
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp h
  obtain ⟨R,hR,hb⟩ := hK.isBounded.exists_pos_norm_le
  filter_upwards [eventually_gt_atTop R] with r hr
  intro z hz x hx
  apply he
  intro hm
  have hn := (norm_affine_rescale_bounds z x r (hR.trans hr).le hz hx).1
  linarith only [hn,hb _ hm,hR,hr]

theorem principal_near (hq : 0 < q) (hg : TensorDecay 2 q (fun y => G y - 1)) :
    ∀ᶠ x in cocompact SpatialPoint, ‖(G x)⁻¹‖ ≤ 2 ∧ ‖coordinatePrincipal G x - 1‖ ≤ 1/6 := by
  have hm : Tendsto G (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using (hg.tendsto_zero hq).add_const (1:CovariantTensor)
  have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1:CovariantTensor).det) := by
    rw [Matrix.det_one,show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have hit : Tendsto (fun y => (G y)⁻¹) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,inv_one] using (continuousAt_matrix_inv (1:CovariantTensor) hi).tendsto.comp hm
  have hc : Continuous Elliptic.matrixCLM := RegularizedNorm.matrixOperatorMap.continuous
  have ht : Tendsto (coordinatePrincipal G) (cocompact SpatialPoint) (𝓝 1) := by
    change Tendsto (fun x => Elliptic.matrixCLM ((G x)⁻¹)) (cocompact SpatialPoint) (𝓝 1)
    simpa only [Function.comp_def,Elliptic.matrixCLM,map_one] using (hc.tendsto _).comp hit
  have hl := (ht.sub_const 1).norm
  rw [sub_self,norm_zero] at hl
  have h₁ : ‖(1:CovariantTensor)‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    by_cases he : i = j <;> simp [Matrix.one_apply,he]
  filter_upwards [hit.norm.eventually_lt_const (h₁.trans_lt one_lt_two),
    hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/6)] with x hx hx'
  exact ⟨hx.le,hx'.le⟩

def zoom (G : TensorField) (z : SpatialPoint) (r : ℝ) : TensorField := fun x => G (z + r • x)

theorem uniform_metric_control (hq : 0 < q) (hg : TensorDecay 2 q (fun y => G y - 1))
    (hs : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ ∞ G x ∧ (G x).PosDef) :
    ∀ᶠ r : ℝ in atTop, ∀ z : SpatialPoint, ‖z‖ = 4 * r →
      ∀ x ∈ closedBall (0 : SpatialPoint) 2, MetricControl (zoom G z r) x := by
  obtain ⟨C,_,R,_,he⟩ := DerivativeDecay.exists_rescaled_bounds hg hq.le
  have hl : Tendsto (fun r : ℝ => C * r^(-q)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hq).const_mul C
  filter_upwards [eventually_gt_atTop R,hl.eventually_lt_const zero_lt_one,
    on_rescaled_balls (hs.and (principal_near hq hg))] with r hr hc h₁
  intro z hz x hx
  obtain ⟨⟨hsm,hpos⟩,hinv,hcl⟩ := h₁ z hz x hx
  have hd : fderiv ℝ (fun y => zoom G z r y - 1) = fderiv ℝ (zoom G z r) := by
    ext y
    rw [fderiv_sub_const]
  have hder (k) (hk : k ≤ 2) :
      ‖iteratedFDeriv ℝ k (fun y => zoom G z r y - 1) x‖ ≤ 1 :=
    (he _ hr _ hz _ hx _ hk).trans hc.le
  refine ⟨hsm.comp x (contDiffAt_const.add (contDiffAt_id.const_smul r)),hpos,hinv,hcl,?_,?_⟩
  · have h := hder 1 (by decide)
    rwa [norm_iteratedFDeriv_one,hd] at h
  have h := hder (1+1) le_rfl
  rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,hd] at h

end JSPPenrose.BrayHalf.Diffuse.Capacity
