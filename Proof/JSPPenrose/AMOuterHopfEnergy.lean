import JSPPenrose.AMOuterHopfBend

/-! Tangential energy stays strictly positive for small affine tilts transverse to the normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Hopf

def Transverse (f g : M → ℝ) (p : M) : Prop :=
  ∃ v : SpatialTangent p, mvfderiv (I:=𝓡∂ 3) f p v = 0 ∧ mvfderiv (I:=𝓡∂ 3) g p v ≠ 0

theorem Transverse.positive (h : Transverse f g p) (D : SmoothInitialData M)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) : 0 < energy D f g p := by
  obtain ⟨v,hv,hv'⟩ := h
  let c := mvfderiv (I:=𝓡∂ 3) g p (D.unitGradient f p)
  have hn : D.gradient g p - c • D.unitGradient f p ≠ 0 := by
    intro he
    apply hv'
    rw [← D.gradient_pairing,sub_eq_zero.mp he,map_smul,smul_apply,smul_eq_mul,
      D.unitGradient_pairing,hv,mul_zero,mul_zero]
  have ht := D.metric.pos p _ hn
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul] at ht
  rw [D.unitGradient_unit hr,D.metric.symm p (D.unitGradient f p) (D.gradient g p),
    ← D.tangentNorm_sq,D.gradient_pairing] at ht
  exact div_pos (by unfold c at ht; unfold speed; linarith) (D.gradient_norm_pos hr)

variable (D) (hf : C∞ f) (hg : C∞ g)
include hf hg

theorem tilt_speed :
    Continuous (fun x : ℝ × M => speed D (tilt f g x.1) x.2) := by
  have hh : Continuous (D.affineGradientNormSquare f g) :=
    (((D.smooth_gradient_pairing_continuous hf hf).comp continuous_snd).sub
      ((continuous_const.mul continuous_fst).mul
        ((D.smooth_gradient_pairing_continuous hf hg).comp continuous_snd))).add
      ((continuous_fst.pow 2).mul ((D.smooth_gradient_pairing_continuous hg hg).comp continuous_snd))
  apply hh.sqrt.congr
  intro x
  rw [D.affineGradientNormSquare_eq f g hf hg x.1 x.2]
  rfl

include D in
theorem tilt_regular (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    ∀ᶠ x : ℝ × M in 𝓝 (0,p), mvfderiv (I:=𝓡∂ 3) (tilt f g x.1) x.2 ≠ 0 := by
  have hp : 0 < speed D (tilt f g 0) p := by rw [tilt_zero]; exact D.gradient_norm_pos hr
  have hm : ∀ᶠ x : ℝ × M in 𝓝 (0,p), 0 < speed D (tilt f g x.1) x.2 :=
    (tilt_speed D hf hg).continuousAt.eventually_const_lt hp
  filter_upwards [hm] with x hx he
  rw [speed,(D.gradient_eq_zero_iff _ _).mpr he,D.tangentNorm_zero] at hx
  exact hx.ne rfl

theorem tilt_energy (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    ContinuousAt (fun x : ℝ × M => energy D (tilt f g x.1) g x.2) (0,p) := by
  have he : Continuous (fun x : ℝ × M => speed D g x.2 ^ 2) := by
    apply ((D.smooth_gradient_pairing_continuous hg hg).comp (continuous_snd (X:=ℝ))).congr
    exact fun _ => (D.tangentNorm_sq _ _).symm
  have hv : Continuous (fun x : ℝ × M => mvfderiv (I:=𝓡∂ 3) g x.2
      (D.gradient (tilt f g x.1) x.2)) := by
    apply (((D.smooth_gradient_pairing_continuous hg hf).comp continuous_snd).sub
      (continuous_fst.mul ((D.smooth_gradient_pairing_continuous hg hg).comp continuous_snd))).congr
    intro x
    simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply,D.gradient_pairing,tilt_gradient D hf hg,map_sub,map_smul,
      smul_eq_mul]
  have hn := (tilt_speed D hf hg).continuousAt (x:=(0,p))
  have hp : speed D (tilt f g 0) p ≠ 0 := by rw [tilt_zero]; exact (D.gradient_norm_pos hr).ne'
  have ht : ContinuousAt (fun x : ℝ × M => mvfderiv (I:=𝓡∂ 3) g x.2
      (D.unitGradient (tilt f g x.1) x.2)) (0,p) := by
    apply ((hn.inv₀ hp).mul hv.continuousAt).congr_of_eventuallyEq
    filter_upwards with x
    simp only [Pi.mul_apply,Pi.inv_apply,unitGradient,map_smul,smul_eq_mul,speed]
  exact (he.continuousAt.sub (ht.pow 2)).div hn hp

theorem tilt_bound (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (ht : Transverse f g p) :
    ∃ δ > (0:ℝ), ∀ᶠ x : ℝ × M in 𝓝 (0,p), mvfderiv (I:=𝓡∂ 3) (tilt f g x.1) x.2 ≠ 0 ∧
      δ < energy D (tilt f g x.1) g x.2 := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (ht.positive D hr)
  refine ⟨δ,hδ,(tilt_regular D hf hg hr).and ((tilt_energy D hf hg hr).eventually_const_lt ?_)⟩
  simpa only [tilt_zero] using hδ'

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
