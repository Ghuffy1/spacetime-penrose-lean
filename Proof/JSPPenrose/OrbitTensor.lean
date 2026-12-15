import JSPPenrose.OrbitLapse

/-! Smoothness of covariant two-tensors from smooth evaluations on local vector fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


abbrev TensorRegular (K : IntrinsicTensorField X) : Prop :=
  ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
    (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) y (K y))

theorem tensor_of_eval (K : IntrinsicTensorField X)
    (h : ∀ x, ∀ V W : SpatialVectorField X, SmoothFieldAt V x → SmoothFieldAt W x →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => K y (V y) (W y)) x) :
    TensorRegular K := by
  intro x
  let t := trivializationAt SpatialPoint (SpatialTangent : X → Type _) x
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt _ _ _
  let U (v : SpatialPoint) : SpatialVectorField X := fun y => t.symm y v
  have hr (v : SpatialPoint) : SmoothFieldAt (U v) x := by
    apply (t.contMDiffAt_section_iff hx).mpr
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    exact congrArg Prod.snd (t.apply_mk_symm hy v)
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  apply contMDiffAt_bilinear_of_evaluations
  intro v w
  apply (h x (U v) (U w) (hr v) (hr w)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [_root_.inCoordinates_apply_eq₂ hy hy (by simp)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
  rfl

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
