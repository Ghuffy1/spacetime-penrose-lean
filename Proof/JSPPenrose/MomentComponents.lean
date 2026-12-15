import JSPPenrose.MomentFrame
import JSPPenrose.MomentBounded

/-! Exact component evaluations for the active multiplier, with one scalar and three frame contractions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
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


def point (o : X) : Slots d → E
  | none => 0
  | some z => extChartAt (𝓡∂ 3) o z.base

def load (d : SmoothInitialData X) (P : Window o) (w : X → ℝ) (i : Option J) : Slots d → ℝ :=
  match i with
  | none => test w (fun _ => 1) 0 P.χ
  | some j => test w (fun _ => 0) (fun x => d.metric.inner x (P.field j x)) P.χ

def response (P : Window o) (M : Separation.State (Slots d)) (w : X → ℝ) (i : Option J) :=
  M.observe (point o) (load d P w i)

lemma scalar (M : Separation.State (Slots d)) (w : X → ℝ) (u : E → ℝ) :
    P.response M w none u = M.L (test w (fun _ => 1) 0 (P.cut u)) := by
  apply congrArg M.L
  funext z
  cases z with
  | none => simp [load,test]
  | some z => simp only [load,test,cut,point];ring

lemma spatial (M : Separation.State (Slots d)) (w : X → ℝ) (i : J) (u : E → ℝ) :
    P.response M w (some i) u =
      M.L (test w (fun _ => 0) (fun x => d.metric.inner x (P.field i x)) (P.cut u)) := by
  apply congrArg M.L
  funext z
  cases z with
  | none => simp [load,test]
  | some z => simp only [load,test,cut,point];ring

def grid (P : Window o) : C(↥(tsupport P.χ), E) where
  toFun x := C x.val
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    (Chart.coord (P.inside x.property)).reg.continuousAt.comp continuous_subtype_val.continuousAt

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma center : o ∈ tsupport P.χ :=
  subset_closure (show P.χ o ≠ 0 by rw [P.one.self_of_nhds];exact one_ne_zero)

lemma sampled (w : X → ℝ) (i : Option J) (z : Slots d)
    (h : load d P w i z ≠ 0) : point o z ∈ Set.range P.grid := by
  cases z with
  | none => cases i <;> exact False.elim (h rfl)
  | some z =>
    refine ⟨⟨z.base,subset_closure ?_⟩,rfl⟩
    intro hz
    change P.χ z.base = 0 at hz
    cases i <;> simp [load,test,hz] at h

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
