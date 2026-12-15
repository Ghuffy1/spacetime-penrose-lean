import JSPPenrose.CollarFlatTranslation

/-! Conjugate a fixed translation cutoff by scaling each normal line. This straightens variable terminal depths without changing the coordinates near the old seam. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
variable {c : ℝ} {w : S → ℝ}


def variableShift (hc : 0 < c) (hw : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ w)
    (hp : ∀ z, 0 < w z) : (ℝ × S) ≃ₘ⟮𝓟₃, 𝓟₃⟯ (ℝ × S) where
  toFun x := (w x.2 * flatShift.homeo hc (x.1 / w x.2),x.2)
  invFun x := (w x.2 * (flatShift.homeo hc).symm (x.1 / w x.2),x.2)
  left_inv := by
    rintro ⟨t,z⟩
    simp only [mul_div_cancel_left₀ _ (hp z).ne',Homeomorph.symm_apply_apply,
      mul_div_cancel₀ _ (hp z).ne']
  right_inv := by
    rintro ⟨t,z⟩
    simp only [mul_div_cancel_left₀ _ (hp z).ne',Homeomorph.apply_symm_apply,
      mul_div_cancel₀ _ (hp z).ne']
  contMDiff_toFun := by
    have h : ContMDiff 𝓟₃ 𝓘(ℝ,ℝ) ∞ (fun x : ℝ × S => x.1 / w x.2) :=
      by
        simp only [div_eq_mul_inv]
        exact contMDiff_fst.mul ((hw.inv₀ (fun z => (hp z).ne')).comp contMDiff_snd)
    exact ((hw.comp contMDiff_snd).mul ((flatShift.smooth c).contMDiff.comp h)).prodMk contMDiff_snd
  contMDiff_invFun := by
    have h : ContMDiff 𝓟₃ 𝓘(ℝ,ℝ) ∞ (fun x : ℝ × S => x.1 / w x.2) :=
      by
        simp only [div_eq_mul_inv]
        exact contMDiff_fst.mul ((hw.inv₀ (fun z => (hp z).ne')).comp contMDiff_snd)
    exact ((hw.comp contMDiff_snd).mul ((flatShift.back hc).contMDiff.comp h)).prodMk contMDiff_snd

namespace variableShift
variable (hc : 0 < c) (hw : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ w) (hp : ∀ z, 0 < w z)
    {z : S} {s t : ℝ}

theorem inner (ht : t ≤ -c*w z) :
    variableShift hc hw hp (t,z) = (t-w z,z) := by
  change (w z * flatShift c (t/w z),z) = _
  rw [flatShift.inner hc ((div_le_iff₀ (hp z)).mpr ht),mul_sub,
    mul_div_cancel₀ _ (hp z).ne',mul_one]

theorem outer (ht : -(c/2)*w z ≤ t) :
    variableShift hc hw hp (t,z) = (t,z) := by
  change (w z * flatShift c (t/w z),z) = _
  rw [flatShift.outer hc ((le_div_iff₀ (hp z)).mpr ht),mul_div_cancel₀ _ (hp z).ne']

theorem strict (z : S) : StrictMono (fun t => (variableShift hc hw hp (t,z)).1) := by
  intro s t h
  exact mul_lt_mul_of_pos_left ((strictMono_of_deriv_pos (flatShift.positive hc))
    ((div_lt_div_iff_of_pos_right (hp z)).mpr h)) (hp z)

theorem inv_inner (ht : t+w z ≤ -c*w z) :
    (variableShift hc hw hp).symm (t,z) = (t+w z,z) := by
  refine (show Function.Injective (variableShift hc hw hp : ℝ × S → ℝ × S) from
    (variableShift hc hw hp).injective) ?_
  rw [Diffeomorph.apply_symm_apply,inner hc hw hp ht,add_sub_cancel_right]

theorem inv_outer (ht : -(c/2)*w z ≤ t) :
    (variableShift hc hw hp).symm (t,z) = (t,z) := by
  refine (show Function.Injective (variableShift hc hw hp : ℝ × S → ℝ × S) from
    (variableShift hc hw hp).injective) ?_
  rw [Diffeomorph.apply_symm_apply,outer hc hw hp ht]
end variableShift

end JSPPenrose.FixedProfileJet.ExhaustionData
