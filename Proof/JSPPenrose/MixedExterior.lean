import JSPPenrose.MixedPolar

/-! Identification of coordinate end profiles on the complement of a compact set. -/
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

omit [T2Space X] in
lemma same (d : SmoothInitialData X) {a b : SpatialTangent x}
    (h : ∀ v, d.metric.inner x a v = d.metric.inner x b v) : a = b := by
  by_contra hn
  apply (d.metric.pos x _ (sub_ne_zero.mpr hn)).ne'
  rw [map_sub (d.metric.inner x),sub_apply,h,sub_self]

open AsymptoticEnd EndJet
variable [ConnectedSpace X]

lemma lift_tail (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    {P : X → Prop} (h : ∀ᶠ z in 𝓕, P (χ z)) : ∀ᶠ x in cocompact X, P x := by
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop e.radius).and (far _ h)).exists
  have hK := e.isCompact_compl_outerTail d hd hc hr
  filter_upwards [hK.compl_mem_cocompact] with y hy
  obtain ⟨z,hz,rfl⟩ := (show y ∈ e.outerTail r from not_not.mp hy)
  exact hr' z (show r < ‖z‖ from hz).le

lemma Polar.unique (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (h : Polar e d L p) (h' : Polar e d L' p) : ∀ᶠ y in cocompact X, L y = L' y := by
  apply lift_tail (P:=fun y => L y = L' y) hd hc
  filter_upwards [h,h',far_target e] with z hz hz' ht
  have sur : Function.Surjective (𝐶.inverseDifferential z) := by
    intro v
    obtain ⟨V,_,he⟩ := Parallel.extend d v
    exact ⟨𝐶.vectorInCoordinates V z,(𝐶.inverseDifferential_vectorInCoordinates V ht).trans he⟩
  apply ContinuousLinearMap.ext
  intro v
  apply same d
  intro u
  obtain ⟨v,rfl⟩ := sur v
  obtain ⟨u,rfl⟩ := sur u
  exact (hz v u).trans (hz' v u).symm

omit [ConnectedSpace X] in
lemma Polar.of_zero (hd : e.HasRequiredDecay d) (h : ∀ᶠ y in cocompact X, L y = 0) :
    Polar e d L 0 := by
  filter_upwards [(e.inverse_tendsto_cocompact d hd).eventually h,
    Polar.zero e d] with z hz hj v u
  rw [hz]
  exact hj v u

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
