import JSPPenrose.MixedPath

/-! A pointwise orthonormal frame for the plane metric and its coordinate change. -/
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

namespace Velocity.AreaChange
open Parallel ContinuousLinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (Y : EmbeddedSurface X S)
    (d D : SmoothInitialData X) (p : S)
local notation "𝕀" => Fin 2
local notation "𝓣" => trivializationAt SurfacePoint (SurfaceTangent : S → Type _)
local notation "𝑒" => EuclideanSpace.basisFun (Fin 2) ℝ

def basis : Module.Basis 𝕀 ℝ (SurfaceTangent p) := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric d).toRiemannianMetric⟩
  exact ((stdOrthonormalBasis ℝ (SurfaceTangent p)).reindex
    (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))).toBasis

def vec (i : 𝕀) := Y.differential p (basis Y d p i)

lemma unit (i j : 𝕀) :
    d.metric.inner (Y.map p) (vec Y d p i) (vec Y d p j) = if i = j then 1 else 0 := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric d).toRiemannianMetric⟩
  let b : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent p) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent p)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  exact b.inner_eq_ite i j

def planeMetric (D : SmoothInitialData X) : Matrix 𝕀 𝕀 ℝ :=
  fun i j => D.metric.inner (Y.map p) (vec Y d p i) (vec Y d p j)

lemma identity : planeMetric Y d p d = 1 := by
  ext i j
  exact (unit Y d p i j).trans Matrix.one_apply.symm

def transfer (z : S) : Matrix 𝕀 𝕀 ℝ := fun i j =>
  (basis Y d p).repr ((𝓣 z).symmL ℝ p (𝑒 j)) i

lemma coordinate (z : S) (j : 𝕀) :
    Y.coordinateDifferential z p (𝑒 j) =
      ∑ i, transfer Y d p z i j • vec Y d p i := by
  simp only [transfer,vec]
  conv_rhs =>
    arg 2
    ext i
    rw [← map_smul]
  rw [← map_sum,Module.Basis.sum_repr]
  rfl

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
