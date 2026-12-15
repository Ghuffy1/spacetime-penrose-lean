import JSPPenrose.BrayHalfConfinement
import JSPPenrose.AsymptoticLimits
import JSPPenrose.ScalarEnergyEstimate

/-! Sharp end comparison for variation and Dirichlet energy. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfDistortionMeas : MeasurableSpace M := borel M
local instance BrayHalfDistortionBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


open InnerProductSpace
variable {d : ℝ} {z : SpatialPoint}

omit [T2Space M] in
theorem principal_limit (hq : 0 < q)
    (hg : TensorDecay 2 q (fun y => c.metricInCoordinates D y - 1)) :
    Tendsto (coordinatePrincipal (c.metricInCoordinates D))
      (cocompact SpatialPoint) (𝓝 1) ∧
    Tendsto (c.volumeDensity D) (cocompact SpatialPoint) (𝓝 1) := by
  have hm : Tendsto (c.metricInCoordinates D) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using (hg.tendsto_zero hq).add_const (1:CovariantTensor)
  have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1:CovariantTensor).det) := by
    rw [Matrix.det_one,show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have hit := (continuousAt_matrix_inv (1:CovariantTensor) hi).tendsto.comp hm
  have hc : Continuous Elliptic.matrixCLM :=
    (Matrix.toEuclideanCLM (n:=SpatialIndex) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  constructor
  · change Tendsto (fun x => Elliptic.matrixCLM ((c.metricInCoordinates D x)⁻¹))
      (cocompact SpatialPoint) (𝓝 1)
    simpa only [Function.comp_def,inv_one,Elliptic.matrixCLM,map_one] using
      (hc.tendsto _).comp hit
  have ht := (Real.continuous_sqrt.tendsto _).comp
    ((continuous_id.matrix_det.tendsto (1 : CovariantTensor)).comp hm)
  change Tendsto (fun x => Real.sqrt (c.metricInCoordinates D x).det)
    (cocompact SpatialPoint) (𝓝 1)
  simpa only [Function.comp_def,id_eq,Matrix.det_one,Real.sqrt_one] using ht

def dev (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (z : SpatialPoint) : ℝ :=
  ‖coordinatePrincipal (c.metricInCoordinates D) z - 1‖

structure Distortion (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (d : ℝ) (z : SpatialPoint) : Prop where
  target : z ∈ c.chart.target
  density : c.volumeDensity D z ≤ d
  upper : c.volumeDensity D z ^ 2 * (1 + dev D c z) ≤ d ^ 2
  lower : 1 ≤ (d * c.volumeDensity D z) ^ 2 * (1 - dev D c z)
  energy : 1 ≤ (d * c.volumeDensity D z) * (1 - dev D c z)

omit [T2Space M] in
theorem eventually_distortion (ht : ∃ r : ℝ, ∀ y : SpatialPoint, r < ‖y‖ → y ∈ c.chart.target)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun y => c.metricInCoordinates D y - 1))
    (hd : 1 < d) : ∀ᶠ z in cocompact SpatialPoint, Distortion D c d z := by
  obtain ⟨hp,hv⟩ := principal_limit hq hg
  have hδ : Tendsto (dev D c) (cocompact SpatialPoint) (𝓝 0) := by
    change Tendsto (fun z => ‖coordinatePrincipal (c.metricInCoordinates D) z - 1‖)
      (cocompact SpatialPoint) (𝓝 0)
    simpa only [sub_self,norm_zero] using (hp.sub_const 1).norm
  have h₁ := (hv.pow 2).mul (hδ.const_add 1)
  have h₂ := ((hv.const_mul d).pow 2).mul (hδ.const_sub 1)
  have h₃ := (hv.const_mul d).mul (hδ.const_sub 1)
  simp only [one_pow,add_zero,sub_zero,mul_one] at h₁ h₂ h₃
  obtain ⟨r,hr⟩ := ht
  have hd' := one_lt_pow₀ hd (by decide : (2:ℕ) ≠ 0)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop r),
    hv.eventually (gt_mem_nhds hd),h₁.eventually (gt_mem_nhds hd'),
    h₂.eventually (lt_mem_nhds hd'),h₃.eventually (lt_mem_nhds hd)] with z hz a b e k
  exact ⟨hr z hz,a.le,b.le,e.le,k.le⟩

omit [T2Space M] in
theorem speed_distortion (D : SmoothInitialData M) (hz : z ∈ c.chart.target)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) f (c.chart.symm z)) :
    (1-dev D c z) * ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ^ 2 ≤ speed D f (c.chart.symm z) ^ 2 ∧
    speed D f (c.chart.symm z) ^ 2 ≤ (1+dev D c z) * ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ^ 2 := by
  let P := coordinatePrincipal (c.metricInCoordinates D) z
  let v := gradient (f ∘ c.chart.symm) z
  have hv : ‖v‖ = ‖fderiv ℝ (f ∘ c.chart.symm) z‖ :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
  have he : |⟪P v,v⟫ - ‖v‖^2| ≤ dev D c z * ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← inner_sub_left,
      show P v - v = (P-1) v by rfl,real_inner_self_eq_norm_sq]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((P-1).le_opNorm _) (norm_nonneg _))
  rw [← hv,speed,c.gradientNorm_sq_eq_coordinate_inner_at D f hz hf]
  change (1-dev D c z)*‖v‖^2 ≤ ⟪P v,v⟫ ∧ ⟪P v,v⟫ ≤ (1+dev D c z)*‖v‖^2
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]
end Diffuse

end JSPPenrose.BrayHalf

