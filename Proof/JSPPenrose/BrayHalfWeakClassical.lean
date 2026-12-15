import JSPPenrose.BrayHalfFormSolution
import JSPPenrose.BrayHalfGreen

/-! Green's formula identifies a smooth representative with a classical solution. -/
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

local instance BrayHalfWeakClassicalMeas : MeasurableSpace M := borel M
local instance BrayHalfWeakClassicalBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
variable [CompactSpace M]


omit [CompactSpace M] in
theorem inner_val {U V : Lp ℝ 2 D.volume} (hu : (U : M → ℝ) =ᵐ[D.volume] f)
    (hv : (V : M → ℝ) =ᵐ[D.volume] g) :
    inner ℝ U V = ∫ x, f x * g x ∂D.volume := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [Real.inner_apply,hx,hy]

omit [CompactSpace M] [T2Space M] in
theorem lap_smooth (D : SmoothInitialData M) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (D.laplacian g) := fun x => D.laplacian_smoothAt (hg x)

theorem form_test (D : SmoothInitialData M) (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (U : Sob D) :
    dirForm D U (gen D g hg) =
      -inner ℝ (valMap D U) (valMap D (gen D (D.laplacian g) (lap_smooth D hg))) := by
  refine UniformSpace.Completion.induction_on U ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro V
  let v : M → ℝ := EnergyGenerator.toSmooth D (top_compact M) V
  have hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ v := (EnergyGenerator.toSmooth D (top_compact M) V).property.1
  rw [dirForm,dirichletForm_coe,inner_val (gen_ae D V) (gen_val D (lap_smooth D hg))]
  change (∫ x, scalarGradientPairingDensity D v g x ∂D.volume) =
    -(∫ x, v x * D.laplacian g x ∂D.volume)
  rw [eq_neg_iff_add_eq_zero,← integral_add
    (finite_int D (scalarGradientPairingDensity_continuous D v g hv hg))
    (finite_int D (f:=fun x => v x * D.laplacian g x) (hv.continuous.mul (lap_smooth D hg).continuous))]
  simp only [scalarGradientPairingDensity,D.gradient_pairing]
  exact green D hi hg hv (isClosed_tsupport _).isCompact

theorem form_representative (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    {U : Sob D} (hu : f =ᵐ[D.volume] (valMap D U : M → ℝ)) :
    dirForm D U (gen D g hg) = -(∫ x, g x * D.laplacian f x ∂D.volume) := by
  have h : valMap D U = valMap D (gen D f hf) :=
    Lp.ext (hu.symm.trans (gen_val D hf).symm)
  have hc (X Y : Sob D) : dirForm D X Y = dirForm D Y X := by
    rw [dirForm,dirichletForm_apply,dirichletForm_apply,real_inner_comm X,real_inner_comm (valueMap D (top_compact M) X)]
  rw [form_test D hi hg,h,← form_test D hi hg,hc,form_test D hi hf,
    inner_val (gen_val D hg) (gen_val D (lap_smooth D hf))]
end JSPPenrose.BrayHalf.Spectrum
