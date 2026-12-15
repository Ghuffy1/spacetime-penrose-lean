import JSPPenrose.AMOuterHopfEnergy

/-! Choice of quadratic perturbations producing a strict signed barrier and a final obstacle test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

def LinearBound (D : SmoothInitialData M) (s : ℝ) (f g : M → ℝ) (p : M) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ x : ℝ × M in 𝓝 (0,p),
    signedLevel D s (tilt f g x.1) x.2 ≤ C * (|x.1| + f x.2)

theorem choose_bend {s : ℝ} (hf : C∞ f) (hg : C∞ g)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (ht : Transverse f g p)
    (hz : g p = 0) (hb : LinearBound D s f g p) :
    ∃ L > (0:ℝ), ∀ᶠ x : ℝ × M in 𝓝 (0,p), 0 < x.1 →
      0 < 1 + L*g x.2 ∧ g x.2 * (1 + L*g x.2) < 1 ∧
      mvfderiv (I:=𝓡∂ 3) (bend f g x.1 L) x.2 ≠ 0 ∧
      (f x.2 < x.1 → signedLevel D s (bend f g x.1 L) x.2 < 0) := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨δ,hδ,hδ'⟩ := tilt_bound D hf hg hr ht
  let L := 2*C/δ
  have hL : 0 < L := by unfold L; positivity
  have hd : 2*L*δ = 4*C := by unfold L; field_simp; ring
  have hc : Continuous (fun x : ℝ × M => (slope g x.1 L x.2,x.2)) := by
    exact (continuous_fst.mul (continuous_const.add (continuous_const.mul (hg.continuous.comp continuous_snd)))).prodMk continuous_snd
  have hc' : Tendsto (fun x : ℝ × M => (slope g x.1 L x.2,x.2)) (𝓝 (0,p)) (𝓝 (0,p)) := by
    simpa only [slope,zero_mul] using hc.tendsto ((0:ℝ),p)
  have hu := hg.continuous.comp (continuous_snd (X:=ℝ))
  have he : ∀ᶠ x : ℝ × M in 𝓝 (0,p), 0 < 1 + L*g x.2 ∧ g x.2 * (1 + L*g x.2) < 1 ∧
      |1 + 2*L*g x.2| < 2 := by
    have hl : Continuous (fun x : ℝ × M => 1 + L * g x.2) :=
      continuous_const.add (continuous_const.mul hu)
    have hv : Continuous (fun x : ℝ × M => |1 + 2*L*g x.2|) :=
      (continuous_const.add (continuous_const.mul hu)).abs
    exact (hl.continuousAt.eventually_const_lt (by simp [hz])).and
      (((hu.mul hl).continuousAt.eventually_lt_const (by simp [hz])).and
        (hv.continuousAt.eventually_lt_const (by norm_num [hz])))
  refine ⟨L,hL,?_⟩
  filter_upwards [hc'.eventually (hb.and hδ'),he] with x h hx hx'
  obtain ⟨ha,hr',hd'⟩ := h
  refine ⟨hx.1,hx.2.1,bend_regular D hf hg _ _ _ hr',?_⟩
  intro hft
  rw [bend_signed D hf hg,sub_neg]
  have hu' : |slope g x.1 L x.2| < x.1 * 2 := by
    rw [slope,abs_mul,abs_of_pos hx']
    exact mul_lt_mul_of_pos_left hx.2.2 hx'
  apply ha.trans_lt
  apply lt_trans _ (mul_lt_mul_of_pos_left hd' (show 0 < 2*x.1*L by positivity))
  change C * (|slope g x.1 L x.2| + f x.2) < 2*x.1*L*δ
  rw [show 2*x.1*L*δ = C * (4*x.1) by linear_combination x.1 * hd]
  exact mul_lt_mul_of_pos_left (by linarith) hC

theorem final_bend (D : SmoothInitialData M) (hf : C∞ f) (hg : C∞ g)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (ht : Transverse f g p) (hz : g p = 0) :
    ∀ᶠ a : ℝ in 𝓝 0, 0 < a → ∃ L : ℝ,
       mvfderiv (I:=𝓡∂ 3) (bend f g a L) p ≠ 0 ∧ D.levelMeanCurvature (bend f g a L) p < 0 := by
  obtain ⟨δ,hδ,hδ'⟩ := tilt_bound D hf hg hr ht
  have hh : Tendsto (fun a : ℝ => (a,p)) (𝓝 0) (𝓝 (0,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hh.eventually hδ'] with a ha ha'
  have hu : 0 < energy D (tilt f g a) g p := hδ.trans ha.2
  obtain ⟨L,hL⟩ := exists_gt (D.levelMeanCurvature (tilt f g a) p /
    (2*a*energy D (tilt f g a) g p))
  rw [div_lt_iff₀ (by positivity)] at hL
  have he : slope g a L p = a := by simp [slope,hz]
  refine ⟨L,bend_regular D hf hg _ _ _ (by rw [he]; exact ha.1),?_⟩
  rw [bend_mean D hf hg,he,sub_neg]
  linarith

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
