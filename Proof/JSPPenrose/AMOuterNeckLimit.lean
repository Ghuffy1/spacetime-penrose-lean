import JSPPenrose.AMOuterSaddleTrace

/-! A fixed negative curvature margin survives the small-scale limit in any orthonormal chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

open FixedProfileJet Matrix
open scoped Matrix.Norms.Elementwise
variable {p z w : SpatialPoint} {d : SpatialPoint →L[ℝ] ℝ}
    {e : SpatialIndex} {s k ρ δ : ℝ} {g K : TensorField}
open FixedProfileJet.Exterior FixedProfileJet.ExhaustionData.SupportGap

def radialJet (d : SpatialPoint →L[ℝ] ℝ) (w : SpatialPoint) : CartesianPoint :=
  raw w - (8*d w) • slope d

theorem radialJet_cont (d : SpatialPoint →L[ℝ] ℝ) : Continuous (radialJet d) := by
  apply continuous_pi
  intro i
  simp only [radialJet,Pi.sub_apply,raw,Pi.smul_apply,smul_eq_mul]
  fun_prop

theorem saddle_scale (p w : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) :
    saddle p d (p + ρ • w) = ρ^2 * (‖w‖^2 - 8 * (d w)^2) := by
  rw [saddle,add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_pow]
  ring

theorem saddle_grad_scale (p w : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) :
    Exterior.grad (saddle p d) (p + ρ • w) = (2*ρ) • radialJet d w := by
  funext i
  change pd i (saddle p d) _ = _
  rw [pd_saddle,add_sub_cancel_left,map_smul]
  simp only [radialJet,PiLp.add_apply,PiLp.smul_apply,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,raw,slope]
  ring

theorem negative_near_disk {v : ℕ → SpatialPoint} {r : ℕ → ℝ}
    (hg : ContDiffAt ℝ ∞ g p) (hG : g p = 1) (hK : ContinuousAt K p)
    (s k : ℝ) (he : |d (spatialDirection e)| = 1)
    (hw : ‖w‖ = 1) (hd : d w = 0)
    (hv : Tendsto v atTop (𝓝 w)) (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0 < r n) :
    ∀ᶠ n in atTop, Exterior.grad (saddle p d) (p + r n • v n) ≠ 0 ∧
      levelTest g K s (saddle p d) (p + r n • v n) ≤ k := by
  let y := fun n => p + r n • v n
  have hy : Tendsto y atTop (𝓝 p) := by
    simpa [y] using tendsto_const_nhds (x:=p) |>.add (hr.smul hv)
  have hJ : Tendsto (fun n => radialJet d (v n)) atTop (𝓝 (raw w)) := by
    have h := ((radialJet_cont d).tendsto w).comp hv
    rwa [show radialJet d w = raw w by simp [radialJet,hd]] at h
  have hne : raw w ≠ 0 := by
    intro h
    simpa only [h,covSquare,zero_dotProduct,zero_ne_one] using norm_disk hw
  have hdet : (g p).det ≠ 0 := by simp [hG]
  have h₁ : Tendsto (fun n => (g (y n))⁻¹) atTop (𝓝 1) := by
    simpa only [hG,inv_one,Function.comp_def] using
      (inv_smooth hg hdet).continuousAt.tendsto.comp hy
  have h₂ : Tendsto (fun n => (2*r n) • (s • K (y n))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_smul,Function.comp_def] using
      (hr.const_mul 2).smul (tendsto_const_nhds (x:=s) |>.smul (hK.tendsto.comp hy))
  have h₃ := (test_hessian_continuous hg hdet
    ((saddle_smooth p d).contDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))).tendsto.comp hy
  have ha := tangential_limit h₁ hJ h₂ h₃ tendsto_const_nhds tendsto_const_nhds
    (show 0 < covSquare 1 (raw w) by rw [norm_disk hw]; exact zero_lt_one)
  have hb : Tendsto (fun n => 2*r n*k) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hr.const_mul 2).mul_const k
  filter_upwards [hJ.eventually (eventually_ne_nhds hne),
    ha.eventually_lt hb (saddle_negative g p hw hd he)] with n hn hh
  rw [levelTest,saddle_grad_scale]
  have hp' : 0 < 2*r n := mul_pos two_pos (hp n)
  refine ⟨smul_ne_zero hp'.ne' hn,le_of_mul_le_mul_left ?_ hp'⟩
  rw [scale_projection _ _ _ _ hp']
  exact hh.le

end Sheets

end JSPPenrose.AMOuter.Curvature
