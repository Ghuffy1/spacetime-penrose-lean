import JSPPenrose.ParallelField

/-! Commuting derivatives on fields with prescribed first jets at a point. -/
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

omit [T2Space X]

lemma cov (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    Regular (d.covariantDerivative V W) :=
  fun y => d.connection_apply_smooth (h y) (k y)

lemma bracket (h : Regular V) (k : Regular W) : Regular (Lb V W) := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 X)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ X)
  exact fun y => (h y).mlieBracket_vectorField (k y) (by simp)

lemma curvature (d : SmoothInitialData X) (h : Regular V) (k : Regular W) (l : Regular U) :
    Regular (d.curvatureOnFields V W U) :=
  fun y => d.curvatureOnFields_smooth (h y) (k y) (l y)

lemma bracket_zero (h : Flat d x V) (k : Flat d x W) : Lb V W x = 0 := by
  rw [← d.connection_torsion_free ((h.reg x).mdifferentiableAt (by simp))
    ((k.reg x).mdifferentiableAt (by simp)),h.jet,k.jet,zero_apply,zero_apply,sub_zero]

lemma commute (h : Flat d x V) (k : Flat d x W) (l : Regular U) (hu : U x = 0) :
    ∇ V (∇ W U) x = ∇ W (∇ V U) x := by
  have hh := d.riemannTensor_eq (h.reg x) (k.reg x) (l x)
  have he : ∇ (Lb V W) U x = 0 := by
    rw [covariantDerivative_apply,bracket_zero h k,map_zero]
  rw [hu,map_zero,curvatureOnFields,Pi.sub_apply,Pi.sub_apply,he,sub_zero] at hh
  exact sub_eq_zero.mp hh.symm

lemma zero_term (h : Regular V) (k : Regular W) (l : Flat d x U) (hw : W x = 0) :
    ∇ V (∇ W U) x = 0 := by
  have hh := d.riemannTensor_eq (h x) (k x) (l.reg x)
  have he : ∇ (Lb V W) U x = 0 := by rw [covariantDerivative_apply,l.jet,zero_apply]
  have he' : ∇ W (∇ V U) x = 0 := by rw [covariantDerivative_apply,hw,map_zero]
  rw [hw,map_zero,zero_apply,curvatureOnFields,Pi.sub_apply,Pi.sub_apply,he,he',
    sub_zero,sub_zero] at hh
  exact hh.symm

lemma cov_sub (h : Regular V) (k : Regular W) (U : SpatialVectorField X) :
    ∇ U (V-W) x = ∇ U V x - ∇ U W x := by
  rw [covariantDerivative_apply,d.connection_sub ((h x).mdifferentiableAt (by simp))
    ((k x).mdifferentiableAt (by simp)),sub_apply]
  rfl

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
