import JSPPenrose.MomentCombinations

/-! The stress variations give the weak symmetric first order equation for the shift components. -/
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

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


def shiftTime (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  -2 * d.secondFundamentalForm x (V x) (W x)

def shiftSpace (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  contracted d V W x + contracted d W V x

omit [T2Space X] in
lemma stress_split (M : Separation.State (Slots d)) (w f : X → ℝ) (V W : SpatialVectorField X) :
    M.L (sample d w (stressTime d f V W) (stressSpace d f V W)) =
      eval M w (shiftTime d V W) (shiftSpace d V W) f +
      (eval M w (fun _ => 0) (fun x => d.metric.inner x (V x)) (dir W f) +
       eval M w (fun _ => 0) (fun x => d.metric.inner x (W x)) (dir V f)) := by
  unfold eval
  rw [← map_add,← map_add]
  apply congrArg M.L
  funext z
  rcases z with _|z
  · simp [sample,test]
  simp only [sample,test,stressTime,stressSpace,shiftTime,shiftSpace,Pi.add_apply,add_apply,
    smul_apply,smul_eq_mul,pair,dir,d.gradient_pairing]
  ring

theorem shift_law (h : StressLaw M w) : P.shiftLaw M w := by
  intro i j
  let V := P.field i
  let W := P.field j
  have hv := P.field_reg i
  have hw := P.field_reg j
  have ha : C∞ (shiftTime d V W) := contMDiff_const.mul (reg_tensor d hv hw)
  have hp : smoothCovector (shiftSpace d V W) := fun U hu =>
    (regular_contracted d hv hw U hu).add (regular_contracted d hw hv U hu)
  apply ((P.basic M w ha hp).scale (-1)).congr
  filter_upwards [P.dir_cut] with r hr
  intro u hu
  have he := h _ (P.cut_test hu) V W hv hw
  rw [stress_split,show dir W (P.cut u) = _ from hr u hu j,
    show dir V (P.cut u) = _ from hr u hu i] at he
  rw [P.spatial,P.spatial]
  unfold eval at he ⊢
  rw [neg_one_mul]
  exact (neg_eq_of_add_eq_zero_right he)

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
