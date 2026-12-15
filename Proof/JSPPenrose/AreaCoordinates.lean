import JSPPenrose.AreaFrame

/-! The determinant ratio is invariant under coordinate change and continuous on the surface. -/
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

open scoped Matrix

lemma coordinate_metric (z : S) :
    Y.coordinateMetric D z p = (transfer Y d p z)ᵀ * planeMetric Y d p D * transfer Y d p z := by
  ext i j
  simp only [EmbeddedSurface.coordinateMetric,coordinate Y d,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_two,planeMetric,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

lemma determinant (z : S) :
    (Y.coordinateMetric D z p).det = (planeMetric Y d p D).det * (Y.coordinateMetric d z p).det := by
  rw [coordinate_metric Y d D,coordinate_metric Y d d,identity]
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one]
  ring

def ratio (D : SmoothInitialData X) := Real.sqrt (planeMetric Y d p D).det

lemma ratio_nonneg : 0 ≤ ratio Y d p D := Real.sqrt_nonneg _

lemma density (z : S) :
    Y.coordinateAreaDensity D z p = ratio Y d p D * Y.coordinateAreaDensity d z p := by
  by_cases h : 0 ≤ (planeMetric Y d p D).det
  · rw [EmbeddedSurface.coordinateAreaDensity,determinant Y d,Real.sqrt_mul h]
    rfl
  exfalso
  have hx : p ∈ (𝓣 p).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have ht := (Y.coordinateMetric_posDef D p p hx).det_pos
  rw [determinant Y d] at ht
  exact h (nonneg_of_mul_nonneg_left ht.le (Y.coordinateMetric_posDef d p p hx).det_pos)

lemma continuous_ratio : Continuous (fun q => ratio Y d q D) := by
  rw [continuous_iff_continuousAt]
  intro y
  let c := 𝓣 y
  have hy : y ∈ c.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hq (g : SmoothInitialData X) :=
    (Y.coordinateAreaDensity_contMDiffAt g y y hy).continuousAt
  apply ((hq D).div (hq d) (Y.coordinateAreaDensity_pos d y y hy).ne').congr
  filter_upwards [c.open_baseSet.mem_nhds hy] with z hz
  rw [Pi.div_apply,density Y d,mul_div_cancel_right₀ _ (Y.coordinateAreaDensity_pos d y z hz).ne']

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
