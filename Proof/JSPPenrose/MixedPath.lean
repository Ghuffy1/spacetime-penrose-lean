import JSPPenrose.MixedScalar
import JSPPenrose.MixedBulk

/-! A uniform compact set for the polynomial and conformal perturbations. -/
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

open Directions.Conformal
variable {u : X → ℝ} {P : Potential e d} {a b a' b' : ℝ}
    {φ ψ φ' ψ' : Slots d → ℝ}

variable (B : Bulk e d P.forcing) (F : ScalarPart P u)
open Asymptotics AsymptoticEnd

def path (s : ℝ) : SmoothInitialData X :=
  Conformal.path (Polynomial.data B.good.toFields) F.smooth s

lemma tensor_germ (s : ℝ) (h : B.tensor x = EndStress.deformation Z d x) :
    (Polynomial.data B.good.toFields s).secondFundamentalForm x =
      (Z.family d s).secondFundamentalForm x := by
  change Polynomial.tensor d B.tensor s x = _
  rw [← EndStress.tensor]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  rw [Polynomial.tensor_value,Polynomial.tensor_value]
  unfold Dust.trace
  rw [h]

variable [ConnectedSpace X]
lemma bounded_decay (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (h : DerivativeDecay 2 1 (f ∘ χ)) (hf : C∞ f) : Bdd f := by
  have ht := (e.tendsto_cocompact_iff_coordinates d hd hc f 0).mpr (h.tendsto_zero one_pos)
  have hk : Tendsto (fun y => |f y|) (cocompact X) (𝓝 0) := by simpa using ht.abs
  obtain ⟨K,_,hK⟩ := exists_positive_upperBound_of_tendsto_zero _ hf.continuous.abs hk
  exact ⟨K,hK⟩

lemma follows (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) (hu : Scalar e u coulomb)
    (h : Dyads.Matches e d Z B.impulse) :
    Follows (path B F) Z d (blend_reg P hu F.weight F.pole) := by
  have ht := B.polar.unique hd hc (Polar.of_match h)
  obtain ⟨K,hK,hk⟩ := mem_cocompact.mp (B.vanishes.and (ht.and F.model))
  have hb := bounded_decay hd hc (blend_decay P hu F.weight F.pole)
    (blend_reg P hu F.weight F.pole)
  refine ⟨K,hK,?_⟩
  filter_upwards [Conformal.small F.bounded,Conformal.small hb] with s hs hs'
  refine ⟨fun z => by linarith only [(abs_lt.mp (hs'.2 z)).1],?_⟩
  intro y hy
  have he : ∀ᶠ x in 𝓝 y, B.metric x = 0 ∧ B.tensor x = EndStress.deformation Z d x ∧
      factor F.value s x = 1 + s * FarField.blend P u F.weight F.pole x := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with x hx
    obtain ⟨ha,hl,hf⟩ := hk hx
    exact ⟨ha,hl,by rw [factor,hs.1,hf]⟩
  constructor
  · filter_upwards [he] with x hx
    change (factor F.value s x)^4 • (Polynomial.data B.good.toFields s).metric.inner x =
      (1 + s * FarField.blend P u F.weight F.pole x)^4 • d.metric.inner x
    rw [hx.2.2,Polynomial.fixed_metric B.good.toFields s hx.1]
  filter_upwards [he] with x hx
  change (factor F.value s x)^2 • (Polynomial.data B.good.toFields s).secondFundamentalForm x =
    (1 + s * FarField.blend P u F.weight F.pole x)^2 • (Z.family d s).secondFundamentalForm x
  rw [hx.2.2,tensor_germ B s hx.2.1]

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
