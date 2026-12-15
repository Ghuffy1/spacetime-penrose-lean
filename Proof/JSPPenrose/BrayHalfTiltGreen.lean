import JSPPenrose.BrayHalfCutExterior

/-! Green's formula on the exterior with a weight vanishing on the cut. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfTiltGreenMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltGreenBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Tilt
open SmoothPositivePartApproximation
variable {φ ψ η v w : M → ℝ} {Ω H : Set M} {δ k₀ : ℝ}

theorem green_mul (D : SmoothInitialData M) (f : M → ℝ)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (hw : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ w) (x : M) :
    D.scalarGreenIntegrand f (g*w) x =
      g x * D.scalarGreenIntegrand f w x + w x * pairing D f g x := by
  unfold SmoothInitialData.scalarGreenIntegrand pairing
  rw [show g*w = fun x => g x*w x from rfl,mvfderiv_fun_mul
    (hg.mdifferentiable (by simp) x) (hw.mdifferentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

variable [T2Space M]

theorem outside_green [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (hw : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ w) (hk : HasCompactSupport w) :
    (∫ x in outside g, D.scalarGreenIntegrand f (g*w) x ∂D.volume) = 0 := by
  classical
  let a (n : ℕ) := approximation 0 (1/((n:ℝ)+1))
  let v (n : ℕ) := (a n ∘ g)*w
  have ha (n) : ContDiff ℝ ∞ (a n) := approximation_contDiff _ _
  have hv (n) : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (v n) := ((ha n).contMDiff.comp hg).mul hw
  let F := fun n => D.scalarGreenIntegrand f (v n)
  have he (n) (x : M) : F n x = a n (g x) * D.scalarGreenIntegrand f w x +
      w x * (deriv (a n) (g x) * pairing D f g x) := by
    unfold F v
    rw [green_mul D f ((ha n).contMDiff.comp hg) hw,pairing_comp D f hg (ha n)]
    rfl
  let b := fun x => ‖g x‖ * ‖D.scalarGreenIntegrand f w x‖ + ‖w x‖ * ‖pairing D f g x‖
  have hc : Continuous b := (hg.continuous.norm.mul
    (D.scalarGreenIntegrand_continuous hf hw).norm).add
      (hw.continuous.norm.mul (pairing_continuous D hf hg).norm)
  have hb : Integrable b D.volume := by
    apply (D.continuous_integrableOn_compact hc hk).integrable_of_forall_notMem_eq_zero
    intro x hx
    simp [b,D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport f w hx,
      image_eq_zero_of_notMem_tsupport hx]
  have hdom (n : ℕ) (x : M) : ‖F n x‖ ≤ b x := by
    have hp : 0 < 1/((n:ℝ)+1) := by positivity
    have h₁ : ‖a n (g x)‖ ≤ ‖g x‖ := by
      rw [Real.norm_eq_abs,abs_of_nonneg (approximation_nonneg hp _),Real.norm_eq_abs]
      simpa only [sub_zero] using (approximation_le_positivePart (level:=0) hp (g x)).trans
        (max_le (by simpa using le_abs_self (g x)) (abs_nonneg _))
    have h₂ : ‖deriv (a n) (g x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs,show a n = approximation 0 (1/((n:ℝ)+1)) from rfl,approximation_deriv,
        abs_of_nonneg (SmoothPositivePartApproximation.slope_nonneg _ _ _)]
      exact SmoothPositivePartApproximation.slope_le_one _ _ _
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    · rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h₂) (norm_nonneg _)
  let L := (outside g).indicator (D.scalarGreenIntegrand f (g*w))
  have hl (x : M) : Tendsto (fun n => F n x) atTop (𝓝 (L x)) := by
    simp_rw [he]
    have hh := ((approximation_tendsto_positivePart 0 (g x)).mul_const
      (D.scalarGreenIntegrand f w x)).add
        (((approximation_deriv_tendsto_indicator 0 (g x)).mul_const (pairing D f g x)).const_mul (w x))
    by_cases hx : 0 < g x
    · simpa only [L,indicator_of_mem (show x ∈ outside g from hx),green_mul D f hg hw,
        sub_zero,max_eq_left hx.le,ite_eq_left hx,one_mul,a] using hh
    simpa only [L,indicator_of_notMem (show x ∉ outside g from hx),sub_zero,
      max_eq_right (le_of_not_gt hx),ite_eq_right hx,zero_mul,mul_zero,add_zero,a] using hh
  have ht : Tendsto (fun n => ∫ x, F n x ∂D.volume) atTop (𝓝 (∫ x, L x ∂D.volume)) :=
    tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun n => (D.scalarGreenIntegrand_continuous hf (hv n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall (hdom n)) hb (Eventually.of_forall hl)
  rw [← integral_indicator (outside_open hg).measurableSet]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (green D hi hf (hv n) hk.mul_left).symm))

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
