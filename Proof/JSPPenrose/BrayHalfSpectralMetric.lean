import JSPPenrose.BrayHalfWeakClassical
import JSPPenrose.ConformalScalarCurvature

/-! A positive conformal quadratic form on a closed three-manifold gives a
strictly positive scalar curvature metric in the conformal class. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Function TopologicalSpace
open scoped Manifold
open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {f g u q s : M → ℝ}

local instance BrayHalfSpectralMetricMeas : MeasurableSpace M := borel M
local instance BrayHalfSpectralMetricBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
variable [CompactSpace M]


def conformalOperator (D : SmoothInitialData M) (f : M → ℝ) (x : M) : ℝ :=
  -D.laplacian f x + potential D x * f x

omit [CompactSpace M] [T2Space M] in
theorem operator_smooth (D : SmoothInitialData M) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (conformalOperator D f) :=
  (lap_smooth D hf).neg.add ((potential_smooth D).mul hf)

theorem WeakEquation.classical_solution {U : Sob D}
    (h : WeakEquation D (top_compact M) (potential D) (fun _ => 1) U)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hu : f =ᵐ[D.volume] (valMap D U : M → ℝ)) :
    ∀ x, conformalOperator D f x = 1 := by
  obtain ⟨V,S,hv,hs,he⟩ := h
  let g : M → ℝ := fun x => conformalOperator D f x - 1
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g := (operator_smooth D hf).sub contMDiff_const
  have hV : (V : M → ℝ) =ᵐ[D.volume] fun x => potential D x * f x := by
    filter_upwards [hv,hu] with x hx hy
    rw [hx,hy]
  have hS : (S : M → ℝ) =ᵐ[D.volume] fun _ => 1 := hs
  have hh := he (gen D g hg)
  change dirForm D U (gen D g hg) + inner ℝ V (valMap D (gen D g hg)) =
      inner ℝ S (valMap D (gen D g hg)) at hh
  rw [form_representative hi hf hg hu,inner_val hV (gen_val D hg),inner_val hS (gen_val D hg)] at hh
  have hn : (∫ x, g x ^ 2 ∂D.volume) = 0 := by
    have h₁ : Integrable (fun x => g x * D.laplacian f x) D.volume := finite_int D (hg.continuous.mul (lap_smooth D hf).continuous)
    have h₂ : Integrable (fun x => potential D x * f x * g x) D.volume := finite_int D (((potential_smooth D).continuous.mul hf.continuous).mul hg.continuous)
    have h₃ : Integrable (fun x => 1 * g x) D.volume := finite_int D ((continuous_const (y:=(1:ℝ))).mul hg.continuous)
    have hn₁ : Integrable (fun x => -(g x * D.laplacian f x)) D.volume := h₁.neg
    have hn₂ : Integrable (fun x => -(g x * D.laplacian f x) + potential D x * f x * g x) D.volume := hn₁.add h₂
    rw [← integral_neg,← integral_add hn₁ h₂,← sub_eq_zero,← integral_sub hn₂ h₃] at hh
    rw [← hh]
    apply integral_congr_ae
    filter_upwards with x
    simp only [g,conformalOperator]
    ring
  let : Measure.IsOpenPosMeasure D.volume := D.volume_isOpenPosMeasure
  have hz : (fun x => g x ^ 2) =ᵐ[D.volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (finite_int D (hg.continuous.pow 2))).mp hn
  have hge : (fun x => g x ^ 2) = 0 :=
    Measure.eq_of_ae_eq hz (hg.continuous.pow 2) continuous_const
  exact fun x => sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hge x))

theorem Positive.solution (h : Positive D) (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ x, conformalOperator D f x = 1 := by
  obtain ⟨U,he,hn⟩ := h.weak
  obtain ⟨f,hf,hu⟩ := he.smooth (potential_smooth D) contMDiff_const hi
  refine ⟨f,hf,nonneg_of_ae D hf.continuous ?_,he.classical_solution hi hf hu⟩
  filter_upwards [hn,hu] with x hx hy
  rw [hy]
  exact hx

theorem Positive.factor (h : Positive D) (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ ψ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ ∧ (∀ x, 0 < ψ x) ∧
      ∀ x, 0 < conformalOperator D ψ x := by
  obtain ⟨f,hf,hn,he⟩ := h.solution hi
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (potential_smooth D).continuous.continuousOn
  refine ⟨fun x => 1 + (|C|+1) * f x,contMDiff_const.add (contMDiff_const.mul hf),fun x => ?_,fun x => ?_⟩
  · have := hn x
    positivity
  have hl := (abs_le.mp (show |potential D x| ≤ C from hC x (mem_univ x))).1
  have hh := he x
  unfold conformalOperator at hh ⊢
  rw [D.laplacian_affine f hf]
  nlinarith only [hl,le_abs_self C,congrArg (fun y => (|C|+1)*y) hh]

omit [CompactSpace M] [T2Space M] in
theorem psc_of_factor (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hn : ∀ x, 0 < f x)
    (he : ∀ x, 0 < conformalOperator D f x) (x : M) :
    0 < (D.conformal f hf hn).scalarCurvature x := by
  have h := he x
  unfold conformalOperator potential at h
  have hpos : 0 < f x ^ 5 * (D.conformal f hf hn).scalarCurvature x := by
    rw [D.conformal_scalarCurvature_weighted]
    linarith only [h]
  exact pos_of_mul_pos_right hpos (pow_nonneg (hn x).le _)

theorem Positive.psc (h : Positive D) (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ (ψ : M → ℝ) (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ) (hp : ∀ x, 0 < ψ x),
      ∀ x, 0 < (D.conformal ψ hs hp).scalarCurvature x := by
  obtain ⟨ψ,hs,hp,he⟩ := h.factor hi
  exact ⟨ψ,hs,hp,psc_of_factor hs hp he⟩

end JSPPenrose.BrayHalf.Spectrum
