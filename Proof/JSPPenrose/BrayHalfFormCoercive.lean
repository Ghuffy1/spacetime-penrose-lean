import JSPPenrose.BrayHalfQuadraticForm

/-! A positive lower bound relative to the volume norm implies coercivity on the completion. -/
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

local instance BrayHalfFormCoerciveMeas : MeasurableSpace M := borel M
local instance BrayHalfFormCoerciveBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
variable [CompactSpace M]

variable {A : Multiplier D}

def Positive (D : SmoothInitialData M) : Prop :=
  ∃ β > (0:ℝ), ∀ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f →
    β * (∫ x, f x ^ 2 ∂D.volume) ≤ scalarEnergy D f

theorem lower_form (U : Sob D) (A : Multiplier D) :
    ‖U‖ ^ 2 ≤ form D A U U + (‖A‖ + 1) * ‖valMap D U‖ ^ 2 := by
  let v := valMap D U
  have hn : |inner ℝ (A v) v| ≤ ‖A‖ * ‖v‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (A.le_opNorm _) (norm_nonneg _))
  rw [form_apply,dirForm,dirichletForm_self]
  change _ ≤ (‖U‖ ^ 2 - ‖v‖ ^ 2 + inner ℝ (A v) v) + (‖A‖ + 1) * ‖v‖ ^ 2
  linarith only [(abs_le.mp hn).1]

theorem Positive.coercive (h : Positive D) (ha : PotentialMap D A) :
    IsCoercive (form D A) := by
  obtain ⟨β,hβ,hf⟩ := h
  have hb (U : Sob D) : β * ‖valMap D U‖ ^ 2 ≤ form D A U U := by
    refine UniformSpace.Completion.induction_on U ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    intro V
    rw [ha.form_generator,valMap,valueMap_coe,EnergyGenerator.valueLp_norm_sq]
    exact hf _ (EnergyGenerator.toSmooth D (top_compact M) V).property.1
  have ht : 0 < β + (‖A‖ + 1) := by positivity
  refine ⟨β/(β+(‖A‖+1)),by positivity,fun U => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left (lower_form U A) hβ.le,
    mul_le_mul_of_nonneg_left (hb U) (by positivity : 0 ≤ ‖A‖ + 1)]

end JSPPenrose.BrayHalf.Spectrum
