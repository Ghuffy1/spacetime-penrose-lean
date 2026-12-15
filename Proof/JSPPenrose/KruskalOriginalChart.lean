import JSPPenrose.KruskalSecondForm
import JSPPenrose.HorizonGlobal

/-! A chart of the original initial data and the identification of the stationary interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

structure Original (S : Slice P) (d : SmoothInitialData X) (i : M → X) where
  openMap : Topology.IsOpenEmbedding i
  interior : Set.range i = (𝓡∂ 3).interior X
  smooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ i
  r : X → M
  inverse : Function.LeftInverse r i
  r_reg : ∀ y, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ r (i y)
  first : ∀ y (v w : SpatialTangent y), S.g.metric.inner y v w =
    d.metric.inner (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w)
  second : ∀ y (v w : SpatialTangent y), S.g.secondFundamentalForm y v w =
    d.secondFundamentalForm (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w)

def diff (c : X → SpatialPoint) (x : X) :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c x

def axes (c : X → SpatialPoint) (v : SpatialPoint) : SpatialVectorField X :=
  VectorField.mpullback (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c (constantSpatialVector v)

structure Coordinate (c : X → SpatialPoint) (x : X) : Prop where
  reg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ c x
  invertible : (diff c x).IsInvertible

structure Placed (D : Patch S) (i : M → X) (x : X) (c : X → SpatialPoint) : Prop where
  center : c x = D.p
  valid : ∀ᶠ y in 𝓝 x, Coordinate c y
  limit : Tendsto (i ∘ D.j) (𝓝[D.side] D.p) (𝓝 x)
  inverse : ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → c (i (D.j y)) = y
  covers : ∀ᶠ y in 𝓝 x, y ∈ Set.range i → c y ∈ D.side ∧ i (D.j (c y)) = y

variable {c : X → SpatialPoint}

namespace Coordinate

omit [T2Space X] in
lemma axes_reg (h : Coordinate c x) (v : SpatialPoint) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (axes c v y)) x :=
  (constantSpatialVector_smooth v (c x)).mpullback_vectorField_preimage
    h.reg h.invertible (by simp)

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma axes_left (h : Coordinate c x) (v : SpatialTangent x) : axes c (diff c x v) x = v := by
  change (diff c x).inverse _ = _
  exact h.invertible.inverse_apply_eq.mpr rfl

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma axes_right (h : Coordinate c x) (v : SpatialPoint) : diff c x (axes c v x) = v :=
  (h.invertible.inverse_apply_eq.mp (show (diff c x).inverse v = axes c v x from rfl)).symm

omit [T2Space X] in
lemma tensor_cont (h : Coordinate c x) (d : SmoothInitialData X) (v w : SpatialPoint) :
    ContinuousAt (fun y => d.metric.inner y (axes c v y) (axes c w y)) x ∧
    ContinuousAt (fun y => d.secondFundamentalForm y (axes c v y) (axes c w y)) x := by
  have h1 := (h.axes_reg v).mdifferentiableAt (by simp)
  have h2 := (h.axes_reg w).mdifferentiableAt (by simp)
  exact ⟨(tensorEvaluation_mdifferentiableAt
    (d.metric.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) h1 h2).continuousAt,
    (tensorEvaluation_mdifferentiableAt
    (d.tensor_smooth.contMDiffAt.mdifferentiableAt (by simp)) h1 h2).continuousAt⟩

end Coordinate
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
