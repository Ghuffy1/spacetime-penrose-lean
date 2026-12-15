import JSPPenrose.BrayHalfMinimizing
import JSPPenrose.BrayHalfWeak
import JSPPenrose.BrayHalfLocalPDE
import JSPPenrose.ScalarProductRules

/-! Compact localization and weak harmonicity of a variational limit. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfLocalizeMeas : MeasurableSpace M := borel M
local instance BrayHalfLocalizeBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


omit [T2Space M] in
theorem speed_product (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (x : M) (hb : f x ∈ Icc (0:ℝ) 1) (hc : g x ∈ Icc (0:ℝ) 1) :
    speed D (fun x => f x * g x) x ≤ speed D g x + speed D f x := by
  unfold speed
  rw [D.gradient_mul f g x (hf.mdifferentiable (by simp) x) (hg.mdifferentiable (by simp) x)]
  refine (tangent_add_le D _ _).trans ?_
  rw [D.tangentNorm_smul,D.tangentNorm_smul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_left (speed_nonneg _ _ _) hb.2)
    (mul_le_of_le_one_left (speed_nonneg _ _ _) hc.2)

theorem h1_product (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (hs : HasCompactSupport f) (he : FiniteEnergy D g)
    (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) (hc : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    D.scalarH1Energy (fun x => f x * g x) ≤ 2*D.scalarH1Energy f + 2*energy D g := by
  have hi := D.scalarH1Density_integrable _ hf hs
  have hj := D.scalarH1Density_integrable (fun x => f x * g x) (hf.mul hg) hs.mul_right
  unfold SmoothInitialData.scalarH1Energy energy
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul 2)
    (Integrable.const_mul he 2)]
  apply integral_mono hj ((hi.const_mul 2).add (Integrable.const_mul he 2))
  intro x
  change (f x * g x)^2 + speed D (fun x => f x*g x) x ^ 2 ≤
    2 * (f x ^ 2 + speed D f x ^ 2) + 2 * speed D g x ^ 2
  have h₁ := pow_le_pow_left₀ (mul_nonneg (hb x).1 (hc x).1)
    (mul_le_of_le_one_right (hb x).1 (hc x).2) 2
  have h₂ := pow_le_pow_left₀ (speed_nonneg _ _ _) (speed_product D hf hg x (hb x) (hc x)) 2
  linarith only [h₁,h₂,sq_nonneg (f x),sq_nonneg (speed D f x - speed D g x)]

def localGenerator (D : SmoothInitialData M) (ha : IsCompact (closure A))
    (hf : Test A f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) : EnergyGenerator D A ha :=
  show smoothGenerators A from
    ⟨fun x => f x * g x,hf.smooth.mul hg,tsupport_mul_subset_left.trans hf.inside⟩

theorem Minimizing.weak (hu : Minimizing D W u)
    (ha : IsCompact (closure A)) (hf : Test A f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    ∃ z : IntrinsicH1 D A ha, ∀ ℓ : IntrinsicH1 D A ha →L[ℝ] ℝ,
      Tendsto (fun i => ℓ (localGenerator D ha hf (hu.datum i).smooth)) seqLim (𝓝 (ℓ z)) := by
  apply weak_limit (C:=Real.sqrt (2 * D.scalarH1Energy f + 2*(minimum D W + slack 0)))
  intro i
  rw [UniformSpace.Completion.norm_coe]
  apply Real.le_sqrt_of_sq_le
  rw [EnergyGenerator.norm_sq]
  exact (h1_product D hf.smooth (hu.datum i).smooth hf.compact
    ((hu.datum i).finite hu.openSet D) hb (hu.bounds i)).trans (by
      linarith only [hu.near i,slack_anti (Nat.zero_le i)])

theorem Minimizing.local_equation (hu : Minimizing D W u)
    (ha : IsCompact (closure A)) (hf : Test A f)
    (hv : V₀ ⊆ W) (hone : ∀ x ∈ V₀, f =ᶠ[𝓝 x] fun _ => 1)
    {z : IntrinsicH1 D A ha}
    (hz : ∀ ℓ : IntrinsicH1 D A ha →L[ℝ] ℝ,
      Tendsto (fun i => ℓ (localGenerator D ha hf (hu.datum i).smooth)) seqLim (𝓝 (ℓ z))) :
    LocalEquation D ha V₀ z := by
  intro v hs
  let w : M → ℝ := EnergyGenerator.toSmooth D ha v
  have hw : Test W w := ⟨(EnergyGenerator.toSmooth D ha v).property.1,
    hs.trans hv,generator_compact_support ha (EnergyGenerator.toSmooth D ha v)⟩
  let ℓ := (IntrinsicH1.dirichletForm D ha).flip (v : IntrinsicH1 D A ha)
  apply tendsto_nhds_unique (hz ℓ)
  refine ((hu.euler hw).mono_left seqLim_le).congr' (Eventually.of_forall fun i => ?_)
  change (∫ x, pairing D (u i) w x ∂D.volume) =
    IntrinsicH1.dirichletForm D ha (localGenerator D ha hf (hu.datum i).smooth)
      (v : IntrinsicH1 D A ha)
  rw [IntrinsicH1.dirichletForm_coe]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change pairing D (u i) w x =
    D.metric.inner x (D.gradient (fun y => f y * u i y) x) (D.gradient w x)
  rw [D.metric.symm,D.gradient_pairing,pairing]
  by_cases hx : x ∈ tsupport w
  · have he : (fun y => f y * u i y) =ᶠ[𝓝 x] u i := by
      filter_upwards [hone x (hs hx)] with y hy
      simp [hy]
    rw [D.gradient_eq_of_eventuallyEq he]
  have he : w =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]
  rfl

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

