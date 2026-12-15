import JSPPenrose.ParallelCyclic

/-! Skew symmetries of curvature on the entire spatial manifold and symmetry of the Ricci tensor. -/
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

local notation "∇" => d.covariantDerivative
local notation "𝑅" => d.curvatureOnFields
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)

omit [T2Space X] in
lemma front_swap (d : SmoothInitialData X) (V W U Z : SpatialVectorField X) :
    rm d V W U Z = -rm d W V U Z := by
  funext y
  rw [Pi.neg_apply,rm,rm,pair,pair,d.curvatureOnFields_swap V W U,Pi.neg_apply,map_neg,neg_apply,
    neg_neg]

omit [T2Space X] in
lemma back_swap (d : SmoothInitialData X) (h : Regular V) (k : Regular W)
    (l : Regular U) (m : Regular Z) : rm d V W U Z = -rm d V W Z U := by
  funext y
  have ha := (rm_reg d h k l m).continuous
  have hb := (rm_reg d h k m l).continuous.neg
  apply closure_minimal (s := (𝓡∂ 3).interior X) _ (isClosed_eq ha hb) (manifoldInterior_dense y)
  intro z hz
  have hh := d.riemannTensor_skew_pairing_in_chart (interiorSmoothCoordinateChart z)
    (mem_interiorSmoothCoordinateChart_source hz) (V z) (W z) (U z) (Z z)
  rw [d.riemannTensor_eq (h z) (k z) (l z),d.riemannTensor_eq (h z) (k z) (m z),
    d.metric.symm z (U z)] at hh
  exact eq_neg_of_add_eq_zero_left hh

lemma skew (d : SmoothInitialData X) (u v w z : SpatialTangent x) :
    d.metric.inner x (d.riemannTensor x u v w) z =
      -d.metric.inner x (d.riemannTensor x u v z) w := by
  obtain ⟨V,h,rfl⟩ := through_vector u
  obtain ⟨W,k,rfl⟩ := through_vector v
  obtain ⟨U,l,rfl⟩ := through_vector w
  obtain ⟨Z,m,rfl⟩ := through_vector z
  rw [d.riemannTensor_eq (h x) (k x) (l x),d.riemannTensor_eq (h x) (k x) (m x)]
  exact congrFun (back_swap d h k l m) x

lemma ricci_term (d : SmoothInitialData X) (v w u : SpatialTangent x) :
    d.metric.inner x u (d.riemannTensor x u w v) =
      d.metric.inner x u (d.riemannTensor x u v w) := by
  obtain ⟨V,h,rfl⟩ := through_vector v
  obtain ⟨W,k,rfl⟩ := through_vector w
  obtain ⟨U,l,rfl⟩ := through_vector u
  have hz := skew d (W x) (V x) (U x) (U x)
  have hh := congrArg (d.metric.inner x (U x)) (d.curvatureOnFields_bianchi (l x) (k x) (h x))
  rw [map_add,map_add,map_zero,← d.riemannTensor_eq (l x) (k x) (h x),
    ← d.riemannTensor_eq (k x) (h x) (l x),← d.riemannTensor_eq (h x) (l x) (k x),
    d.riemannTensor_swap _ (U x) (V x),map_neg,d.metric.symm x (U x)
      (d.riemannTensor x (W x) (V x) (U x))] at hh
  linarith only [hh,hz]

lemma ricci_swap (d : SmoothInitialData X) (v w : SpatialTangent x) :
    d.ricciValue x v w = d.ricciValue x w v := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [d.ricciValue_eq_sum x e,d.ricciValue_eq_sum x e]
  exact Finset.sum_congr rfl fun i _ => ricci_term d v w _

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
