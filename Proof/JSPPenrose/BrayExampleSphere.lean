import JSPPenrose.BrayExampleArchimedes

/-! Area of the Archimedes chart in the Euclidean Hausdorff normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

namespace Archimedes

local notation "E" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "P" => EuclideanSpace.proj (ι:=Fin 2) (𝕜:=ℝ)

/-- Tangent vectors at longitude and height coordinates. -/
theorem chart_diff {x : W} (hx : x ∈ strip) (v : W) :
    fderiv ℝ chart x v = (WithLp.toLp 2 ![
      -(width x * Real.sin (x 0)) * v 0 - x 1 / width x * Real.cos (x 0) * v 1,
      width x * Real.cos (x 0) * v 0 - x 1 / width x * Real.sin (x 0) * v 1,
      v 1] : V) := by
  have hp (i : Fin 2) : HasFDerivAt (fun y : W => y i) (P i) x :=
    (P i).hasFDerivAt
  have hw := (((hp 1).pow 2).const_sub 1).sqrt (width_aux hx).ne'
  have hd (i : Fin 3) := (EuclideanSpace.proj (ι:=Fin 3) (𝕜:=ℝ) i).hasFDerivAt.comp x
    ((chart_smooth hx).differentiableAt one_ne_zero).hasFDerivAt
  have hd₀ := congrArg (fun L : W →L[ℝ] ℝ => L v) ((hd 0).unique (hw.fun_mul (hp 0).cos))
  have hd₁ := congrArg (fun L : W →L[ℝ] ℝ => L v) ((hd 1).unique (hw.fun_mul (hp 0).sin))
  have hd₂ := congrArg (fun L : W →L[ℝ] ℝ => L v) ((hd 2).unique (hp 1))
  ext i
  fin_cases i
  · change (fderiv ℝ chart x v) 0 =
      -(width x * Real.sin (x 0)) * v 0 - x 1 / width x * Real.cos (x 0) * v 1
    refine Eq.trans hd₀ ?_
    simp only [_root_.add_apply, _root_.smul_apply,
      _root_.neg_apply,smul_eq_mul,pow_one, Nat.reduceSub,nsmul_eq_mul]
    change width x * (-Real.sin (x 0) * v 0) + Real.cos (x 0) *
      (1 / (2 * width x) * -((2:ℝ) * x 1 * v 1)) = _
    ring
  · change (fderiv ℝ chart x v) 1 =
      width x * Real.cos (x 0) * v 0 - x 1 / width x * Real.sin (x 0) * v 1
    refine Eq.trans hd₁ ?_
    simp only [_root_.add_apply, _root_.smul_apply,
      _root_.neg_apply,smul_eq_mul,pow_one, Nat.reduceSub,nsmul_eq_mul]
    change width x * (Real.cos (x 0) * v 0) + Real.sin (x 0) *
      (1 / (2 * width x) * -((2:ℝ) * x 1 * v 1)) = _
    ring
  · exact hd₂

theorem inner_three (a b c d e f : ℝ) :
    ⟪(WithLp.toLp 2 ![a,b,c] : V), WithLp.toLp 2 ![d,e,f]⟫ = a*d+b*e+c*f := by
  rw [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,Real.inner_apply,Real.inner_apply]
  rfl

theorem arch_det {r t c s : ℝ} (hp : 0 < r) (h : r ^ 2 = 1 - t ^ 2) (hc : s ^ 2 + c ^ 2 = 1)
    (u v : V) (hu : u = WithLp.toLp 2 ![-(r*s),r*c,0])
    (hv : v = WithLp.toLp 2 ![-(t/r*c),-(t/r*s),1]) :
    ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫ * ⟪v,u⟫ = 1 := by
  rw [hu,hv,inner_three,inner_three,inner_three,inner_three]
  have h₁ : -(r*s) * -(r*s) + r*c*(r*c) + 0*0 = r^2 := by
    linear_combination r^2 * hc
  have h₂ : -(t/r*c) * -(t/r*c) + -(t/r*s) * -(t/r*s) + 1*1 = (t/r)^2 + 1 := by
    linear_combination (t/r)^2 * hc
  have h₃ : -(r*s) * -(t/r*c) + r*c * -(t/r*s) + 0*1 = 0 := by ring
  rw [h₁,h₂,h₃,zero_mul,sub_zero,mul_add,mul_one,← mul_pow,mul_div_cancel₀ _ hp.ne',h]
  ring

theorem chart_jacobian {x : W} (hx : x ∈ strip) :
    (fderiv ℝ chart x).toLinearMap.normDet = 1 := by
  have hu : fderiv ℝ chart x (E 0) =
      WithLp.toLp 2 ![-(width x * Real.sin (x 0)),width x * Real.cos (x 0),0] := by
    rw [chart_diff hx]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hv : fderiv ℝ chart x (E 1) =
      WithLp.toLp 2 ![-(x 1 / width x * Real.cos (x 0)),
        -(x 1 / width x * Real.sin (x 0)),1] := by
    rw [chart_diff hx]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hj := (fderiv ℝ chart x).toLinearMap.normDet_sq_eq_det_gram E
  rw [Matrix.det_fin_two,Matrix.gram_apply,Matrix.gram_apply,Matrix.gram_apply,
    Matrix.gram_apply] at hj
  have hsq : (fderiv ℝ chart x).toLinearMap.normDet ^ 2 = 1 :=
    hj.trans (arch_det (width_pos hx) (width_sq hx) (Real.sin_sq_add_cos_sq (x 0)) _ _ hu hv)
  nlinarith only [hsq,(fderiv ℝ chart x).toLinearMap.normDet_nonneg]

theorem sphere_lower : ENNReal.ofReal (4 * Real.pi) ≤
    GeometricMeasure.ofDimension 2 V (Metric.sphere 0 1) := by
  rw [← strip_volume, ← chart_area strip_open (fun _ h => chart_smooth h) chart_injective
    (fun _ h => chart_jacobian h)]
  apply measure_mono
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_sphere,dist_zero_right,chart_norm hx]

end Archimedes

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
