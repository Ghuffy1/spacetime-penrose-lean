import JSPPenrose.MomentLowerMetric

/-! The two principal second derivatives coincide for coordinate tests. Division by two gives the full weak scalar Hessian law. -/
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


open MetricTest


omit [T2Space X] in
lemma principal_cut (i j : J) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u, Test (ball (C o) r ∩ Ω) u →
      principal (P.field i) (P.field j) (P.cut u) =
        fun x => 2 * P.cut (JetRegularity.diff (basis i) (JetRegularity.diff (basis j) u)) x := by
  filter_upwards [P.dir_cut] with r hr
  intro u hu
  funext x
  rw [principal,hr _ hu j,hr _ hu i,hr _ (hu.diff (basis j)) i,
    hr _ (hu.diff (basis i)) j,JetRegularity.diff_comm (basis j) (basis i) hu.reg,two_mul]

omit [T2Space X] in
lemma doubled (M : Separation.State (Slots d)) (w f : X → ℝ) :
    eval M w (fun _ => 1) 0 (fun y => 2 * f y) = 2 * eval M w (fun _ => 1) 0 f := by
  unfold eval
  rw [← smul_eq_mul,← map_smul]
  apply congrArg M.L
  funext z
  rcases z with _|z
  · simp [test]
  simp [test]
  ring

theorem lapse_law (H : LocalTests M w) : P.lapseLaw M w := by
  intro i j
  apply ((P.principal_first H (P.field_reg i) (P.field_reg j)).scale (1/2)).congr
  filter_upwards [P.principal_cut i j] with r hr
  intro u hu
  rw [hr _ hu,doubled,P.scalar]
  unfold eval
  ring

theorem smooth_components (H : LocalTests M w) (hw : C∞ w) (hpos : ∀ x, 0 < w x) :
    JetRegularity.SmoothActions (P.response M w) (C o) Ω :=
  P.represented hw hpos (P.shift_law H.stress) (P.lapse_law H)

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
