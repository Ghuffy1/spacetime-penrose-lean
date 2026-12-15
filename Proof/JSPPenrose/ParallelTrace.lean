import JSPPenrose.ParallelResolve

/-! Trace differentiation at a point using arbitrary smooth endomorphisms on the spatial tangent bundle. -/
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

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

variable {B : ι → SpatialVectorField X}

variable (H : Frame d x B)

abbrev Operator (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] :=
  ∀ y : X, SpatialTangent y →L[ℝ] SpatialTangent y

def applyField (A : Operator X) (V : SpatialVectorField X) : SpatialVectorField X :=
  fun y => A y (V y)

def SmoothOp (A : Operator X) :=
  ∀ V : SpatialVectorField X, Regular V → Regular (applyField A V)

variable {A : Operator X}

omit [T2Space X] in
lemma projected {o : X} (P : Local.Window o) (h : P.Flat x)
    (A : Operator X) (d : SmoothInitialData X) (B : ι → SpatialVectorField X) :
    (∑ k, pair d (applyField A (B k)) (B k) x) =
      ∑ i, pair d (applyField A (P.field i)) (project d B (d.gradient (P.slot i))) x := by
  have he (k : ι) : pair d (applyField A (B k)) (B k) x =
      ∑ i, δ (P.slot i) x (B k x) * d.metric.inner x (A x (P.field i x)) (B k x) := by
    have eq := congrArg (fun v => d.metric.inner x (A x v) (B k x)) (h.frame (B k x)).symm
    simpa only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,applyField,pair] using eq
  simp only [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair,project,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = d.metric.inner x (A x (P.field i x))
    (d.metric.inner x (B k x) (d.gradient (P.slot i) x) • B k x)
  rw [map_smul,smul_eq_mul,d.metric.symm x (B k x),d.gradient_pairing]

include H
lemma derivative (h : SmoothOp A) (u : SpatialTangent x) :
    δ (fun y => tr (A y)) x u =
      ∑ i, δ (pair d (applyField A (B i)) (B i)) x u := by
  obtain ⟨P⟩ := Local.window x
  let V := fun i => applyField A (P.field i)
  let W := fun i => d.gradient (P.slot i)
  have hv (i) : Regular (V i) := h _ (P.field_reg i)
  have hw (i) : Regular (W i) := fun y => d.gradient_smooth (P.slot_reg i y)
  have ht : (fun y => tr (A y)) =ᶠ[𝓝 x] fun y => ∑ i, pair d (V i) (W i) y := by
    filter_upwards [P.near] with y hy using trace_window (d := d) hy (A y)
  have hp : (fun y => ∑ k, pair d (applyField A (B k)) (B k) y) =ᶠ[𝓝 x]
      fun y => ∑ i, pair d (V i) (project d B (W i)) y := by
    filter_upwards [P.near] with y hy using projected P hy A d B
  have hh (k) := pair_reg d (h _ (H.flat k).reg) (H.flat k).reg
  rw [mvfderiv_eq_of_eventuallyEq ht,← scalar_sum _ hh,
    mvfderiv_eq_of_eventuallyEq hp,scalar_sum _ (fun i => pair_reg d (hv i) (hw i)),
    scalar_sum _ (fun i => pair_reg d (hv i) (project_reg H (hw i)))]
  exact Finset.sum_congr rfl fun i _ => (recover_pair H (hv i) (hw i) u).symm

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
