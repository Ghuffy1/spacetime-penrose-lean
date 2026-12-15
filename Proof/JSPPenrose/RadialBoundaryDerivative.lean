module
public import JSPPenrose.LocalEndPowerGeometry
import all ProfileEstimates.PowerEndBarrier
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Bundle Elliptic CoupledWarp Matrix Filter Set Metric Manifold SmoothCoordinateChart
open scoped NNReal Topology Manifold ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

private theorem outer_derivative_from_tangent (R a:ℝ) (hR:0<R) (ha:0≤a)
    (f w : SpatialPoint → ℝ) (x:SpatialPoint) (hx:‖x‖=R) (L : SpatialPoint →L[ℝ] ℝ)
    (hf : HasFDerivWithinAt f L (outerShell R) x)
    (hw : HasFDerivWithinAt w ((-a) • innerSL ℝ x) (outerShell R) x)
    (hw0 : w x=0) (hbound : ∀ y∈outerShell R, |f y|≤w y) : ‖L‖≤a*R := by
  have hxS : x ∈ outerShell R := ⟨by rw [hx]; linarith only [hR], hx.le⟩
  have hf0 : f x = 0 := abs_nonpos_iff.mp (hw0 ▸ hbound x hxS)
  have hcone (y : SpatialPoint) (hy : ‖y‖ ≤ R) : y - x ∈ posTangentConeAt (outerShell R) x := by
    have hset : outerShell R = closedBall (0 : SpatialPoint) R ∩ {z | R / 2 ≤ ‖z‖} := by
      ext z
      simp [outerShell, and_comm]
    have hnear : {z : SpatialPoint | R / 2 ≤ ‖z‖} ∈ 𝓝 x :=
      (continuous_norm.continuousAt.eventually_const_lt (by rw [hx]; linarith only [hR] : R / 2 < ‖x‖)).mono
        fun _ hz => hz.le
    change y - x ∈ tangentConeAt ℝ≥0 (outerShell R) x
    rw [hset, tangentConeAt_inter_nhds hnear]
    exact sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : SpatialPoint) R).segment_subset (by simpa using hx.le) (by simpa using hy))
  have hdir (s : ℝ) (hs : |s| ≤ 1) (y : SpatialPoint) (hy : ‖y‖ ≤ R) :
      s * L (y - x) ≤ -a * ⟪x, y - x⟫ := by
    have hmax : IsMaxOn (fun z => s * f z - w z) (outerShell R) x := by
      apply isMaxOn_iff.mpr
      intro z hz
      rw [hf0, mul_zero, hw0, sub_zero]
      apply sub_nonpos.mpr
      calc
        s * f z ≤ |s * f z| := le_abs_self _
        _ ≤ |f z| := by rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg (f z))
        _ ≤ _ := hbound z hz
    have hle := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos ((hf.const_mul s).sub hw) (hcone y hy)
    simpa only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      _root_.neg_apply, innerSL_apply_apply, mul_neg, ← neg_mul, sub_nonpos] using hle
  have hunit (v : SpatialPoint) (hv : ‖v‖ = 1) : L v ≤ a * R := by
    have hy : ‖R • v‖ ≤ R := by simp [norm_smul, abs_of_pos hR, hv]
    have hplus := hdir 1 (by norm_num) (R • v) hy
    have hminus := hdir (-1) (by norm_num) (-(R • v)) (by simpa only [norm_neg] using hy)
    simp only [map_sub, map_neg, map_smul, smul_eq_mul, one_mul, neg_one_mul,
      inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx] at hplus hminus
    exact (le_of_mul_le_mul_left (by nlinarith only [hplus, hminus] : R * L v ≤ R * (a * R)) hR)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg ha hR.le)
  intro v hv
  rw [Real.norm_eq_abs, abs_le]
  have hneg := hunit (-v) (by simpa only [norm_neg] using hv)
  rw [map_neg] at hneg
  exact ⟨by linarith only [hneg], hunit v hv⟩

/-- A power barrier on the positive annulus controls the complete one-sided
differential on its outer sphere, including the exact radial factor β. -/
theorem square_shell_power_derivative (R C β:ℝ) (hR:0<R) (hC:0≤C) (hβ:0<β)
    (f : SpatialPoint → ℝ) (x:SpatialPoint) (hx:‖x‖=R) (L: SpatialPoint →L[ℝ] ℝ)
    (hf : HasFDerivWithinAt f L (outerShell R) x)
    (hbound : ∀ y∈outerShell R, |f y|≤C*(‖y‖^(-β)-R^(-β))) :
    ‖L‖≤C*β*R^(-(1+β)) := by
  let a := C*β*R^(-β-2)
  let w := fun y:SpatialPoint => C*(‖y‖^(-β)-R^(-β))
  have hpow := power_hasFDerivAt (-β) x (norm_pos_iff.mp (hx ▸ hR))
  have hW : HasFDerivWithinAt w ((-a) • innerSL ℝ x) (outerShell R) x := by
    convert (((hpow.sub_const (R^(-β))).const_mul C).hasFDerivWithinAt (s:=outerShell R)) using 1
    simp only [smul_smul,hx,a]
    congr 1
    ring
  have h := outer_derivative_from_tangent R a hR (by dsimp [a];positivity) f w x hx L hf hW (by simp [w,hx]) hbound
  have hrpow : R^(-β-2)*R=R^(-(1+β)) := by
    simpa only [show (-β-2)+1 = -(1+β) by ring,Real.rpow_one] using (Real.rpow_add hR (-β-2) 1).symm
  exact h.trans_eq (by dsimp only [a]; rw [mul_assoc,hrpow])
end JSPPenrose.FixedProfileJet
