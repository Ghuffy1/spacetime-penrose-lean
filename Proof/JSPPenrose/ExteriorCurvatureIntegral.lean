import JSPPenrose.ExteriorCurvatureLimit
import JSPPenrose.ExteriorPositiveFlux

/-! Nonnegative scalar curvature is integrable near infinity whenever the first-order end has finite ADM energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open MeasureTheory Bornology

variable {g : TensorField} {q a : ℝ}

theorem FirstOrderEnd.scalar_integrable (h : FirstOrderEnd g q a) {E : ℝ}
    (he : Tendsto (admEnergyFlux g) atTop (𝓝 E))
    {f : SpatialPoint → ℝ} (hf : ContinuousOn f {x | a < ‖x‖})
    (hp : ∀ x : SpatialPoint, a < ‖x‖ → 0 ≤ f x)
    (heq : ∀ x : SpatialPoint, a < ‖x‖ → f x = coordinateScalarCurvature g x) :
    ∃ R ≥ a, IntegrableOn f {x | R < ‖x‖} := by
  obtain ⟨s,hs,hb⟩ := h.remainder_integrable
  have hs₀ := h.radius.trans_le hs
  exact ⟨2*s,hs.trans (by linarith),integrable_from_positive_flux hs₀
    (fun _ hx => h.current_smooth (hs.trans_lt hx))
    (hf.mono fun _ hx => hs.trans_lt hx)
    (fun x hx => hp x (hs.trans_lt hx))
    (fun x hx => (heq x (hs.trans_lt hx)).trans (h.identity (hs.trans_lt hx))) hb (h.limit he)⟩

theorem FirstOrderEnd.density_bound (h : FirstOrderEnd g q a) :
    ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ → ‖Real.sqrt (g x).det‖ ≤ 2 := by
  have hd : Tendsto (fun x => (g x).det) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,id_eq,Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1 : CovariantTensor)).comp h.asymptotic
  have hh : Tendsto (fun x => Real.sqrt (g x).det) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hd
  obtain ⟨S,hS,out⟩ := mem_cocompact.mp (hh.norm.eventually_lt_const (by norm_num : ‖(1:ℝ)‖ < 2))
  obtain ⟨r,hr,bd⟩ := hS.isBounded.exists_pos_norm_le
  exact ⟨r,hr,fun x hx => le_of_lt (out (show x ∉ S by exact fun he => (bd x he).not_gt hx))⟩

end JSPPenrose.FixedProfileJet.Exterior
