import JSPPenrose.SchwarzschildEmbedding

/-! The angular map stays fixed on integral curves of the static lapse gradient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}


namespace Static.Isotropic
open SchwarzschildGraph
variable (C : P.Isotropic m) {y : SpatialPoint} {p : M}

def angle (x : M) := (P.radius m x)⁻¹ • C.chart.chart x

lemma radius_pos (hm : 0 < m) (x : M) : 0 < P.radius m x :=
  lt_trans (half_pos hm) (P.half_lt_radius hm x)

lemma unit (hm : 0 < m) (x : M) : ‖C.angle x‖ = 1 := by
  have h := radius_pos (P := P) hm x
  rw [angle,norm_smul,C.radial,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_cancel₀ h.ne']

lemma angle_smooth (hm : 0 < m) (x : M) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ C.angle x :=
  ((P.radius_smooth m x).inv₀ (radius_pos hm x).ne').smul
    (C.chart.chart_smooth.contMDiffAt (C.chart.chart.open_source.mem_nhds (C.mem x)))

lemma multiply (hm : 0 < m) : (fun x => P.radius m x • C.angle x) = C.chart.chart := by
  funext x
  exact smul_inv_smul₀ (radius_pos hm x).ne' _

lemma separate (hm : 0 < m) {x z : M} (hl : P.L x = P.L z) (ha : C.angle x = C.angle z) : x = z := by
  apply C.chart.chart.injOn (C.mem x) (C.mem z)
  rw [← C.multiply hm]
  simp [Static.radius,hl,ha]

lemma radial_deriv (hy : y ∈ C.chart.chart.target) (v : SpatialPoint) :
    P.radius m (C.chart.chart.symm y) *
      mvfderiv (I := 𝓡∂ 3) (P.radius m) (C.chart.chart.symm y) (C.chart.inverseDifferential y v)
      = inner ℝ y v := by
  let f := P.radius m ∘ C.chart.chart.symm
  have hf : ContDiffAt ℝ ∞ f y := contMDiffAt_iff_contDiffAt.mp
    ((P.radius_smooth m _).comp y
      (C.chart.inverse_smooth.contMDiffAt (C.chart.chart.open_target.mem_nhds hy)))
  have he : f * f =ᶠ[𝓝 y] (fun z => ‖z‖^2) := by
    filter_upwards [C.chart.chart.open_target.mem_nhds hy] with z hz
    change P.radius m _ * P.radius m _ = _
    rw [← C.radial,C.chart.chart.right_inv hz,sq]
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hh := DFunLike.congr_fun ((hd.mul hd).fderiv.symm.trans he.fderiv_eq) v
  rw [fderiv_norm_sq_apply] at hh
  have hg := partial_scalar C.chart hy ((P.radius_smooth m _).mdifferentiableAt (by simp)) v
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,f,hg,Function.comp_apply,two_smul] at hh
  linarith

lemma push_dilation (hm : 0 < m) (x : M) : push C.chart x (P.X m x) = C.chart.chart x := by
  obtain ⟨y,hy,rfl⟩ : ∃ y ∈ C.chart.chart.target, C.chart.chart.symm y = x :=
    ⟨C.chart.chart x,C.chart.chart.map_source (C.mem x),C.chart.chart.left_inv (C.mem x)⟩
  rw [C.chart.chart.right_inv hy]
  apply ext_inner_right ℝ
  intro v
  have hx := P.X_pair m (C.chart.chart.symm y) (C.chart.inverseDifferential y v)
  rw [C.radial_deriv hy] at hx
  have h0 := P.isotropic_metric hm (C.chart.chart.symm y) (P.X m (C.chart.chart.symm y))
    (C.chart.inverseDifferential y v)
  rw [C.metric,C.radial,hx] at h0
  have hr := radius_pos (P := P) hm (C.chart.chart.symm y)
  have hx' := mul_left_cancel₀ (by positivity : (1 + m / (2 * P.radius m (C.chart.chart.symm y)))^4 ≠ 0) h0
  have he : push C.chart _ (C.chart.inverseDifferential y v) = v :=
    DFunLike.congr_fun (C.chart.chart_differentiable.comp_symm_deriv hy) v
  rw [he] at hx'
  exact hx'

end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
