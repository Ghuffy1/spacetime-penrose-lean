import JSPPenrose.MixedPolar
import JSPPenrose.DustCompact

/-! Vanishing of compactly supported constraint responses off the support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open ContinuousLinearMap Dust
variable {φ : Slots d → ℝ} {n : ℕ} {B : Fin n → SpatialVectorField X}

lemma div_zero_germ (d : SmoothInitialData X) (h : Regular V) (hz : ∀ᶠ y in 𝓝 x, V y = 0) :
    d.vectorDivergence V x = 0 := by
  rw [SmoothInitialData.vectorDivergence,zero_jet d h hz]
  simp

lemma response_zero (h : Good d A L V₁) (hv : Regular V)
    (hz : ∀ᶠ y in 𝓝 x, A y = 0 ∧ L y = 0 ∧ V₁ y = 0) (B : Fin n → SpatialVectorField X) :
    Dust.response d A L V₁ B x V = 0 := by
  obtain ⟨ha,hl,hf⟩ := hz.self_of_nhds
  have ht : Dust.trace A =ᶠ[𝓝 x] fun _ => 0 :=
    hz.mono fun y hy => by rw [Dust.trace,hy.1,tr_nil]
  have hm : traceShape d A =ᶠ[𝓝 x] fun _ => 0 :=
    hz.mono fun y hy => by rw [traceShape,hy.1,comp_zero,tr_nil]
  have hd := div_zero_germ d h.regular (hz.mono fun _ hy => hy.2.2)
  have hg := div_zero_germ d (h.tensor_reg V hv)
    (hz.mono fun y hy => by rw [applyField,hy.2.1,zero_apply])
  rw [Dust.response,hamiltonian,Dust.spatial,hd,hg,mvfderiv_eq_of_eventuallyEq ht,
    mvfderiv_eq_of_eventuallyEq hm]
  simp [ha,hl,hf,tr_nil,mvfderiv_const,Dust.nil]

lemma small_response (k : Good d A L V₁) (h : Matches d w A L V₁ φ)
    (hh : ∀ᶠ y in cocompact X, A y = 0 ∧ L y = 0 ∧ V₁ y = 0) :
    SmallEnd φ := by
  intro ε hε
  obtain ⟨K,hK,hz⟩ := mem_cocompact.mp hh
  refine ⟨K,hK,?_⟩
  intro z hy
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨B,E₀,_⟩ := Parallel.frame d z.base (stdOrthonormalBasis ℝ (SpatialTangent z.base))
  obtain ⟨V,hv,he⟩ := Parallel.extend d z.v
  have h₀ : ∀ᶠ y in 𝓝 z.base, A y = 0 ∧ L y = 0 ∧ V₁ y = 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with y hh
    exact hz hh
  rw [h.2 z _ B E₀ V hv he,response_zero k hv.reg h₀,_root_.zero_div,abs_zero]
  exact hε.le

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
