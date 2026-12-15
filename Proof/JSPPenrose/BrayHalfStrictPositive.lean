import JSPPenrose.BrayHalfCompactKernel
import JSPPenrose.BrayHalfWeakClassical

/-! On closed manifolds strict positivity on smooth functions implies a spectral gap. -/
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

local instance BrayHalfStrictPositiveMeas : MeasurableSpace M := borel M
local instance BrayHalfStrictPositiveBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
variable [CompactSpace M]


variable {A : Multiplier D}

theorem PotentialMap.symmetric (ha : PotentialMap D A) (U V : Sob D) :
    form D A U V = form D A V U := by
  rw [form_apply,form_apply,dirForm,dirichletForm_apply,dirichletForm_apply,
    real_inner_comm U,real_inner_comm (valueMap D (top_compact M) U)]
  congr 1
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha (valMap D U),ha (valMap D V)] with x hx hy
  rw [Real.inner_apply,Real.inner_apply,hx,hy]
  ring

theorem PotentialMap.positive_of_coercive (ha : PotentialMap D A) (h : IsCoercive (form D A)) :
    Positive D := by
  obtain ⟨β,hβ,hb⟩ := h
  refine ⟨β,hβ,fun f hf => ?_⟩
  let U := gen D f hf
  have he : form D A U U = scalarEnergy D f := ha.form_generator U
  have hv : ‖valMap D U‖^2 = ∫ x, f x^2 ∂D.volume := by
    rw [valMap,valueMap_coe,EnergyGenerator.valueLp_norm_sq]
    rfl
  rw [← he,← hv]
  have hm : ‖valMap D U‖ ≤ ‖(U:Sob D)‖ := valueMap_norm_le _ _ _
  exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hm) hβ.le).trans
    (by simpa only [pow_two,mul_assoc] using hb U)

theorem strict_positive (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (h : ∀ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f → f ≠ 0 → 0 < scalarEnergy D f) :
    Positive D := by
  obtain ⟨A,ha⟩ := exists_multiplier D
  apply ha.positive_of_coercive
  have hnn (U : Sob D) : 0 ≤ form D A U U := by
    refine UniformSpace.Completion.induction_on U ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    intro V
    by_cases hv : V = 0
    · rw [hv,UniformSpace.Completion.coe_zero,map_zero]
    rw [ha.form_generator]
    refine (h _ (EnergyGenerator.toSmooth D (top_compact M) V).property.1 ?_).le
    intro he
    apply hv
    exact Subtype.ext he
  by_contra hn
  obtain ⟨U,hu,he⟩ := compact_kernel hn hnn ha.symmetric
    (valueMap_compact_sigma D (top_compact M)) (C:=‖A‖+1) (fun V => lower_form V A)
  have hw : WeakEquation D (top_compact M) (potential D) (fun _ => 0) U := by
    refine ⟨A (valMap D U),0,ha _,Lp.coeFn_zero _ _ _,fun T => ?_⟩
    rw [inner_zero_left]
    exact he T
  obtain ⟨f,hf,hfU⟩ := hw.smooth (potential_smooth D) contMDiff_const hi
  have heq : valMap D U = valMap D (gen D f hf) :=
    Lp.ext (hfU.symm.trans (gen_val D hf).symm)
  have hne : f ≠ 0 := by
    intro hz
    have hv : valMap D U = 0 := by
      apply Lp.ext
      exact hfU.symm.trans (hz ▸ (Lp.coeFn_zero _ _ _).symm)
    have hb := lower_form U A
    rw [hu,he,hv,norm_zero] at hb
    norm_num at hb
  have hg : form D A (gen D f hf) (gen D f hf) = scalarEnergy D f :=
    ha.form_generator (gen D f hf)
  have hc : form D A U (gen D f hf) = form D A (gen D f hf) (gen D f hf) := by
    rw [form_apply,form_apply,form_test D hi hf,form_test D hi hf,heq]
  exact (h f hf hne).ne ((he _).symm.trans (hc.trans hg))

end JSPPenrose.BrayHalf.Spectrum
