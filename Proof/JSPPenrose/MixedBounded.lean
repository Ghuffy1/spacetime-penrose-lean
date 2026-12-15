import JSPPenrose.MixedVanish

/-! Boundedness on the active bundle via the smooth momentum derivative. -/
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

lemma bounded_response (k : Good d A L V₁) (h : Matches d w A L V₁ φ)
    (hw : C∞ w) (hp : ∀ y, 0 < w y) (hs : SmallEnd φ) : Bdd φ := by
  let J₀ := Polynomial.tensor_jet k.toFields
  obtain ⟨p,hp'⟩ := J₀.momentum
  let α := (2:ℝ) • hamiltonian d A L V₁
  let l : ∀ y, SpatialTangent y →L[ℝ] ℝ :=
    fun y => (2:ℝ) • (p y - (d.momentumCovector y).comp (A y))
  have ha : C∞ α := contMDiff_const.mul (J₀.energy k.divergence k.regular).smooth
  have hl : smoothCovector l := by
    intro W hw'
    have hj : C∞ (fun y => d.momentumCovector y (A y (W y))) :=
      fun y => d.momentumCovector_smoothAt (k.metric_reg W hw' y)
    exact contMDiff_const.mul ((hp' W hw').smooth.sub hj)
  have he : φ = Moments.sample d w α l := by
    funext z
    rcases z with _ | z
    · exact h.1
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    obtain ⟨B,E₀,_⟩ := Parallel.frame d z.base (stdOrthonormalBasis ℝ (SpatialTangent z.base))
    obtain ⟨V,hv,hv'⟩ := Parallel.extend d z.v
    have hh := J₀.spatial k.divergence E₀ hv (hp' V hv.reg)
    rw [h.2 z _ B E₀ V hv hv',Dust.response,← hh]
    simp only [Moments.sample,test,α,l,Pi.smul_apply,smul_apply,sub_apply,comp_apply,
      smul_eq_mul,hv']
    ring
  rw [he] at hs ⊢
  exact sample_bounded d hw.continuous hp ha hl hs

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
