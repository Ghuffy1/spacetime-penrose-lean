import JSPPenrose.TwistAlgebra
import JSPPenrose.TwistEndMetric

/-! Limits of the shift, the lapse and the weighted exterior derivative at spatial infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

lemma limit_apply {α : Type*} {l : Filter α}
    {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : α → F →L[ℝ] G} {V : α → F} {u : F →L[ℝ] G} {v : F}
    (h : Tendsto U l (𝓝 u)) (k : Tendsto V l (𝓝 v)) :
    Tendsto (fun a => U a (V a)) l (𝓝 (u v)) := by
  have he : Continuous (fun p : (F →L[ℝ] G) × F => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (he.tendsto _).comp (h.prodMk_nhds k)

def scale (e : AsymptoticEnd X) (x : X) := Real.sqrt ‖e.chart x‖

def alpha (e : AsymptoticEnd X) (R : Potentials d) (x : X) :=
  shiftForm e.toSmoothCoordinateChart R (e.toSmoothCoordinateChart.chart x)

structure Rates (e : AsymptoticEnd X) (R : Potentials d) (ℓ : Λ) : Prop extends End e d where
  norm : Tendsto R.N (cocompact X) (𝓝 1)
  positive : ∀ᶠ x in cocompact X, 0 < R.u x
  shift : Tendsto (fun x => scale e x • (alpha e R x - ℓ)) (cocompact X) (𝓝 0)
  curl : Tendsto (fun x => (‖e.chart x‖ * scale e x) • angularForm e.toSmoothCoordinateChart R x)
    (cocompact X) (𝓝 0)

namespace Rates
variable [ConnectedSpace X] (A : Rates e R ℓ)
include A

lemma limit : Tendsto (alpha e R) (cocompact X) (𝓝 ℓ) := by
  have ht : Tendsto (scale e) (cocompact X) atTop := Real.tendsto_sqrt_atTop.comp A.toEnd.radius
  have hs : Tendsto (fun x => alpha e R x - ℓ) (cocompact X) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (A.shift.norm.div_atTop ht).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
    rw [norm_smul,Real.norm_of_nonneg hx.le,mul_div_cancel_left₀ _ hx.ne']
  simpa only [sub_add_cancel,zero_add] using hs.add (tendsto_const_nhds (x := ℓ))

lemma lower : Tendsto (fun x => R.N x • alpha e R x) (cocompact X) (𝓝 ℓ) := by
  simpa only [one_smul] using A.norm.smul A.limit

lemma vector : Tendsto (fun x => push e.toSmoothCoordinateChart x (R.Y x)) (cocompact X)
    (𝓝 ((euclidean E).inverse ℓ)) := by
  apply (limit_apply A.toEnd.inverse A.lower).congr'
  filter_upwards [End.cover e,A.norm.eventually_const_lt zero_lt_one] with x hx hn
  exact shift_lift e.toSmoothCoordinateChart hx hn

lemma lapse : Tendsto R.u (cocompact X) (𝓝 (Real.sqrt (1 + ‖ℓ‖^2))) := by
  have ht := A.norm.add (limit_apply A.lower A.vector)
  rw [euclidean_pair] at ht
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp ht).congr'
  filter_upwards [End.cover e,A.norm.eventually_const_lt zero_lt_one,A.positive] with x hx hn hu
  change Real.sqrt (R.N x + (R.N x • alpha e R x) (push e.toSmoothCoordinateChart x (R.Y x))) =
    R.u x
  rw [alpha,shift_at e.toSmoothCoordinateChart hx,smul_inv_smul₀ hn.ne',
    push_metric e.toSmoothCoordinateChart d hx,Potentials.N,sub_add_cancel,Real.sqrt_sq hu.le]

end Rates
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
