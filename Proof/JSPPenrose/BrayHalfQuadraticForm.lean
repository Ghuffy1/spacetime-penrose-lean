import JSPPenrose.BrayHalfWeakSmooth
import JSPPenrose.BrayHalfScalarEnergy
import JSPPenrose.BoundedL2Multiplier
import JSPPenrose.IntrinsicPositivePart
import JSPPenrose.CompactVariationalResolvent

/-! Quadratic form of the conformal Laplacian on a compact three-manifold. -/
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

local instance BrayHalfQuadraticFormMeas : MeasurableSpace M := borel M
local instance BrayHalfQuadraticFormBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
variable [CompactSpace M]


theorem top_compact (M : Type*) [TopologicalSpace M] [CompactSpace M] :
    IsCompact (closure (univ : Set M)) := by rw [closure_univ]; exact isCompact_univ

abbrev Sob (D : SmoothInitialData M) := IntrinsicH1 D univ (top_compact M)
abbrev Gen (D : SmoothInitialData M) := EnergyGenerator D univ (top_compact M)
abbrev valMap (D : SmoothInitialData M) := valueMap D (top_compact M)
abbrev dirForm (D : SmoothInitialData M) := dirichletForm D (top_compact M)
abbrev Multiplier (D : SmoothInitialData M) := Lp ℝ 2 D.volume →L[ℝ] Lp ℝ 2 D.volume

def potential (D : SmoothInitialData M) (x : M) : ℝ := D.scalarCurvature x / 8

omit [CompactSpace M] [T2Space M] in
theorem potential_smooth (D : SmoothInitialData M) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (potential D) := D.scalarCurvature_smooth.div_const _

def PotentialMap (D : SmoothInitialData M) (A : Multiplier D) : Prop :=
  ∀ u, ∀ᵐ x ∂D.volume, A u x = potential D x * u x

theorem exists_multiplier (D : SmoothInitialData M) : ∃ A, PotentialMap D A := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (potential_smooth D).continuous.continuousOn
  have hm : AEStronglyMeasurable (potential D) D.volume :=
    (potential_smooth D).continuous.aestronglyMeasurable
  have hb : ∀ᵐ x ∂D.volume, ‖potential D x‖ ≤ C := Eventually.of_forall fun x => hC x (mem_univ x)
  exact ⟨_,BoundedL2Multiplier.scalar_ae (potential D) hm C hb⟩

def form (D : SmoothInitialData M) (A : Multiplier D) : Sob D →L[ℝ] Sob D →L[ℝ] ℝ :=
  dirForm D + (show Sob D →L[ℝ] Sob D →L[ℝ] ℝ from
    (innerSL ℝ).bilinearComp (A.comp (valMap D)) (valMap D))

theorem form_apply (D : SmoothInitialData M) (A : Multiplier D) (U V : Sob D) :
    form D A U V = dirForm D U V + inner ℝ (A (valMap D U)) (valMap D V) := rfl

theorem gen_ae (D : SmoothInitialData M) (U : Gen D) :
    (valMap D U : M → ℝ) =ᵐ[D.volume] (EnergyGenerator.toSmooth D (top_compact M) U : M → ℝ) := by
  rw [valMap,valueMap_coe]
  exact EnergyGenerator.valueLp_ae _ _ _

theorem finite_int (D : SmoothInitialData M) (hf : Continuous f) :
    Integrable f D.volume := (integrableOn_univ.mp (D.continuous_integrableOn_compact hf isCompact_univ))

theorem PotentialMap.form_generator {A : Multiplier D} (ha : PotentialMap D A) (U : Gen D) :
    form D A U U = scalarEnergy D (EnergyGenerator.toSmooth D (top_compact M) U) := by
  let F : M → ℝ := EnergyGenerator.toSmooth D (top_compact M) U
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (F : M → ℝ) :=
    (EnergyGenerator.toSmooth D (top_compact M) U).property.1
  have hu := gen_ae D U
  have h₁ : Integrable (scalarGradientPairingDensity D F F) D.volume :=
    finite_int D (scalarGradientPairingDensity_continuous D F F hs hs)
  have h₂ : Integrable (fun x => D.scalarCurvature x * F x ^ 2 / 8) D.volume :=
    finite_int D ((D.scalarCurvature_smooth.continuous.mul (hs.continuous.pow 2)).div_const 8)
  have hpot : inner ℝ (A (valMap D U)) (valMap D U) =
      ∫ x, D.scalarCurvature x * F x ^ 2 / 8 ∂D.volume := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha (valMap D U),hu] with x hx hy
    rw [Real.inner_apply,hx,hy,potential]
    change (D.scalarCurvature x / 8 * F x) * F x = _
    ring
  rw [form_apply,hpot,dirForm,dirichletForm_coe,← integral_add h₁ h₂,scalarEnergy]
  apply integral_congr_ae
  filter_upwards with x
  change D.metric.inner x (D.gradient F x) (D.gradient F x) + _ = density D F x
  rw [density,speed,D.tangentNorm_sq]

end JSPPenrose.BrayHalf.Spectrum
