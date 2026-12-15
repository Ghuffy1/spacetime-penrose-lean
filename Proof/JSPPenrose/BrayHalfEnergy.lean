import JSPPenrose.BrayHalfMirror

/-! A level-truncated Dirichlet energy condition on Euclidean capacitary potentials.
The energy density bounds the squared derivative on every isometric real line.
This formulation is stable under polarization, including coincidence sets. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

local instance : IsFiniteMeasure unitSphereArea := by unfold unitSphereArea; infer_instance

def UpperEnergy (f g : SpatialPoint → ℝ) : Prop :=
  ∀ γ : ℝ → SpatialPoint, Isometry γ → ∀ᵐ s, (deriv (f ∘ γ) s)^2 ≤ g (γ s)

structure Potential (C : ℝ) (L : ℝ≥0) (f : SpatialPoint → ℝ) : Prop where
  lip : LipschitzWith L f
  range : ∀ x, f x ∈ Icc (0:ℝ) 1
  decay : ∀ γ : ℝ → SpatialPoint, Isometry γ → Tendsto (f ∘ γ) atTop (𝓝 0)
  levels : ∀ t ∈ Ioc (0:ℝ) 1, ∃ g : SpatialPoint → ℝ, Integrable g ∧
    (∀ x, 0 ≤ g x) ∧ UpperEnergy (fun x => min t (f x)) g ∧
    (∫ x, g x) ≤ 4*Real.pi*C*t

theorem lip_along {L : ℝ≥0} {f : SpatialPoint → ℝ} (hf : LipschitzWith L f)
    {γ : ℝ → SpatialPoint} (hγ : Isometry γ) :
    LipschitzWith L (f ∘ γ) := by simpa using hf.comp hγ.lipschitzWith

theorem lip_trunc {L : ℝ≥0} {f : SpatialPoint → ℝ} (hf : LipschitzWith L f) (t : ℝ) :
    LipschitzWith L (fun x => min t (f x)) := by simpa using (LipschitzWith.const t).min hf

theorem radial_isometry (v : SpatialUnitSphere) :
    Isometry (fun t : ℝ => t • (v : SpatialPoint)) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm,← sub_smul,norm_smul,mem_sphere_zero_iff_norm.mp v.property,
    mul_one,dist_eq_norm]

namespace Mirror
variable (J : Mirror)

theorem integral_turn (g : SpatialPoint → ℝ) :
    (∫ x, g (J.turn x)) = ∫ x, g x :=
  J.preserve.integral_comp J.rigid.isClosedEmbedding.measurableEmbedding g

theorem integrable_turn {g : SpatialPoint → ℝ} (hg : Integrable g) :
    Integrable (fun x => g (J.turn x)) :=
  (J.preserve.integrable_comp hg.aestronglyMeasurable).mpr hg

theorem integral_pair {g h : SpatialPoint → ℝ} (hg : Integrable g) (hh : Integrable h)
    (he : ∀ x, g x + g (J.turn x) = h x + h (J.turn x)) :
    (∫ x, g x) = ∫ x, h x := by
  have hp := integral_congr_ae (μ := volume) (Eventually.of_forall he)
  rw [integral_add hg (J.integrable_turn hg),integral_add hh (J.integrable_turn hh),
    J.integral_turn g,J.integral_turn h] at hp
  linarith

def shuffle (f g : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  if J.sort f x = f x then g x else g (J.turn x)

theorem shuffle_pair (f g : SpatialPoint → ℝ) (x : SpatialPoint) :
    J.shuffle f g x + J.shuffle f g (J.turn x) = g x + g (J.turn x) := by
  unfold shuffle
  simp only [← J.unchanged f x,J.twice x]
  split
  · rfl
  · exact add_comm _ _

theorem energy {f g : SpatialPoint → ℝ} {L : ℝ≥0} {t : ℝ} (hf : LipschitzWith L f)
    (h : UpperEnergy (fun x => min t (f x)) g) :
    UpperEnergy (fun x => min t (J.sort f x)) (J.shuffle f g) := by
  intro γ hγ
  have ht := J.rigid.comp hγ
  have hu := lip_along (lip_trunc (J.lipschitz hf) t) hγ
  filter_upwards [h γ hγ, h _ ht,
    same_deriv_ae hu (lip_along (lip_trunc hf t) hγ),
    same_deriv_ae hu (lip_along (lip_trunc hf t) ht)] with s hg hg' h₁ h₂
  unfold shuffle
  split
  · rename_i he
    rw [h₁ (by simp only [Function.comp_apply,he])]
    exact hg
  · rename_i he
    have he' := (J.select f (γ s)).resolve_left he
    rw [h₂ (by simp only [Function.comp_apply,he'])]
    exact hg'

theorem potential {C : ℝ} {L : ℝ≥0} {f : SpatialPoint → ℝ} (hf : Potential C L f) :
    Potential C L (J.sort f) := by
  refine ⟨J.lipschitz hf.lip,?_,?_,?_⟩
  · intro x
    rcases J.select f x with h|h <;> rw [h] <;> exact hf.range _
  · intro γ hγ
    have h₁ := hf.decay γ hγ
    have h₂ := hf.decay _ (J.rigid.comp hγ)
    have h₃ := h₁.max h₂
    rw [max_self] at h₃
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃
    · intro s
      rcases J.select f (γ s) with h|h <;> simp only [Function.comp_apply,h] <;>
        exact (hf.range _).1
    · intro s
      rcases J.select f (γ s) with h|h <;> simp only [Function.comp_apply,h] <;>
        first | exact le_max_left _ _ | exact le_max_right _ _
  · intro t ht
    obtain ⟨g,hg,hn,he,hC⟩ := hf.levels t ht
    have hi : Integrable (J.shuffle f g) := by
      have hs := (isClosed_eq (J.lipschitz hf.lip).continuous hf.lip.continuous).measurableSet
      classical
      convert Integrable.piecewise hs.nullMeasurableSet hg.integrableOn
        (J.integrable_turn hg).integrableOn using 1
      funext x
      simp only [shuffle,Set.piecewise,Set.mem_ofPred_eq]
    exact ⟨_,hi,fun x => by unfold shuffle; split <;> exact hn _, J.energy hf.lip he,
      (J.integral_pair hi hg (J.shuffle_pair f g)).le.trans hC⟩
end Mirror

/-- A plateau covering the sphere of radius `r` has Dirichlet energy at least
`4 π r t²`. For a capacitary potential, the energy below `t` is at most
`4 π C t`, which gives the sharp pointwise radial envelope. -/
theorem Potential.sphere {C r t : ℝ} {L : ℝ≥0} {f : SpatialPoint → ℝ}
    (h : Potential C L f) (hr : 0 < r) (ht : t ∈ Ioc (0:ℝ) 1)
    (hf : ∀ x : SpatialPoint, ‖x‖ = r → t ≤ f x) : r*t ≤ C := by
  obtain ⟨g,hg,hn,hd,hC⟩ := h.levels t ht
  have hi := (integrable_polarPullback_iff _).mpr hg
  have he : (∫ _v : SpatialUnitSphere, r*t^2 ∂unitSphereArea) ≤ ∫ x, g x := by
    rw [integral_eq_integral_polarPullback,integral_prod _ hi]
    apply integral_mono_ae (integrable_const _) hi.integral_prod_left
    filter_upwards [(integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1] with v hv
    let γ := fun s : ℝ => s • (v : SpatialPoint)
    let p := (fun x => min t (f x)) ∘ γ
    let e := fun s : ℝ => g (γ s)
    have hh : Isometry γ := radial_isometry v
    have hp : p r = t := min_eq_left (hf _ (by
      dsimp [γ]
      rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp v.property,mul_one]))
    have hl : Tendsto p atTop (𝓝 0) := by
      have hu := (tendsto_const_nhds (x := t)).min (h.decay _ hh)
      rwa [min_eq_right ht.1.le] at hu
    have hj := one_ray_lower (p := p) (lip_along (lip_trunc h.lip t) hh) hl
      ((integrable_volumeIoiPow_two_iff e).mp hv)
      (fun s => mul_nonneg (sq_nonneg _) (hn _))
      ((hd γ hh).mono fun s hs => mul_le_mul_of_nonneg_left hs (sq_nonneg s)) hr
    rw [hp] at hj
    exact hj.trans_eq (integral_volumeIoiPow_two e).symm
  rw [integral_const,unitSphereArea_total_real,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < 4*Real.pi*t by have := ht.1; positivity)
  linarith only [he,hC]

end JSPPenrose.BrayHalf

