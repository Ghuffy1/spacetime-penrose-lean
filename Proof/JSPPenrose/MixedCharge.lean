import JSPPenrose.MixedDirection
import JSPPenrose.MixedPath
import JSPPenrose.MixedPrice
import JSPPenrose.VariationCharge

/-! Variations realizing both the scalar and vector ADM charges. -/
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

open SchwarzschildGraph
variable {I : Type*} (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
  (β : Boost) (J₀ : Operator X →ₗ[ℝ] I → ℝ) (m : ℝ)

variable [TopologicalSpace I] [CompactSpace I] [CompactSpace (BoundaryPoint X)] {t : I}

variable [ConnectedSpace X] {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

def spatialPart (d : SmoothInitialData X) (w : X → ℝ) (h : Dyads.Matches e d Z p) :
    Bulk e d w where
  metric := 0
  tensor := EndStress.deformation Z d
  field := 0
  height := 0
  impulse := p
  slot := (2:ℝ) • dyadSample d w Z
  good := (EndStress.response Z d w).1
  smooth := contMDiff_const
  relates := (EndStress.response Z d w).2
  limit := mul_zero _
  fixed _ := Eventually.of_forall fun _ => rfl
  face z := by rw [EndStress.vanishes,Pi.zero_apply,neg_zero,zero_smul]
  vanishes := Eventually.of_forall fun _ => rfl
  polar := Polar.of_match h

def electricPart (P : Potential e d) (hu : Scalar e u coulomb)
    (hf : Scalar e f coulomb) (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    ScalarPart P u where
  value := f
  weight := 0
  pole := 1
  slot := (8:ℝ) • confSample d P.forcing f
  smooth := hf.smooth
  bounded := bounded_decay hd hc (scalar_decay hf) hf.smooth
  relates := Conformal.relates hf.smooth d P.forcing
  limit := rfl
  model := by
    apply lift_tail (P:=fun x => f x = FarField.blend P u 0 1 x) hd hc
    filter_upwards [hf.infinity.trans hu.infinity.symm] with z hz
    simpa only [Function.comp_apply,FarField.blend,zero_mul,one_mul,zero_add] using hz

lemma existsCoulomb (hd : e.HasRequiredDecay d) : ∃ u, Scalar e u coulomb := by
  obtain ⟨L,hL,J⟩ := ((eventually_gt_atTop (3:ℝ)).and (large_cutoffs hd)).exists
  exact ⟨_,scalar (show 0 < L by linarith) J coulomb_smooth⟩

lemma electric_face (d : SmoothInitialData X) (hf : Scalar e f coulomb) :
    Face.slopeAt d f = 0 := by
  funext z
  change δ f z.val (d.boundaryUnitNormal.value z) = 0
  rw [mvfderiv_eq_of_eventuallyEq (hf.near z.val z.property),mvfderiv_const]
  rfl

lemma electric_zero (h : Scalar e f coulomb) (z : BoundaryPoint X) :
    Conformal.metric f z.val = 0 := by
  have hf : f z.val = 0 := (h.near z.val z.property).self_of_nhds
  simp [Conformal.metric,isotropic,hf]

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
