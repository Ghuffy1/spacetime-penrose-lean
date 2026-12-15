import JSPPenrose.MixedDirection

/-! The two variations testing the seam use the actual boundary signs. -/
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

def signOf : HorizonSign → Bool
  | .future => true
  | .past => false

def signs (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign) (z : BoundaryPoint X) :=
  signOf (σ (ConnectedComponents.mk z))

lemma signs_local (z : BoundaryPoint X) :
    ∀ᶠ y in 𝓝 z, signs σ y = signs σ z :=
  (Face.locally σ z).mono fun _ h => congrArg signOf h

lemma signed_face (g : X → ℝ) :
    Face.signed σ g = fun z => g z.val * Patch.sign (signs σ z) := by
  funext z
  unfold Face.signed signs
  cases σ (ConnectedComponents.mk z) <;> rfl

lemma eventual_zero (hc : HasCompactSupport f) :
    ∀ᶠ y in cocompact X, f y = 0 ∧ d.gradient f y = 0 := by
  filter_upwards [hc.compl_mem_cocompact] with y hy
  exact ⟨(test_vanishes (d:=d) hy).1,(test_vanishes (d:=d) hy).2.1⟩

def purePart (hd : e.HasRequiredDecay d) (w : X → ℝ) (hf : C∞ f) (hc : HasCompactSupport f) :
    Bulk e d w where
  metric := 0
  tensor := isotropic (-f)
  field := 0
  height := f
  impulse := 0
  slot := (2:ℝ) • pureSample d w f
  good := pure d hf
  smooth := hf
  relates := pure_response d w hf
  limit := mul_zero _
  fixed _ := Eventually.of_forall fun _ => rfl
  face _ := rfl
  vanishes := Eventually.of_forall fun _ => rfl
  polar := by
    apply Polar.of_zero hd
    filter_upwards [eventual_zero (d:=d) hc] with y hy
    rw [isotropic,Pi.neg_apply,hy.1,neg_zero,zero_smul]

def confPart (P : Potential e d) (u : X → ℝ) (hf : C∞ f) (hc : HasCompactSupport f) :
    ScalarPart P u where
  value := f
  weight := 0
  pole := 0
  slot := (8:ℝ) • confSample d P.forcing f
  smooth := hf
  bounded := by
    obtain ⟨a,ha⟩ := (hc.isCompact_range hf.continuous).isBounded.exists_norm_le
    exact ⟨a,fun y => ha _ (mem_range_self y)⟩
  relates := Conformal.relates hf d P.forcing
  limit := rfl
  model := by
    filter_upwards [eventual_zero (d:=d) hc] with y hy
    simp [FarField.blend,hy.1]

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
