import JSPPenrose.AreaPathBound

/-! Uniform lower expansion and absolute first variation bound on every smooth cut. -/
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

variable {A : Operator X} {L : Operator X} {r : ℝ}
local notation "𝕏" => Y.map p
local notation "𝑔" => d.metric.inner (Y.map p)
local notation "𝑉" => vec Y d p

open Directions.Conformal Mixed
variable {e : AsymptoticEnd X} {P : Feasible.Potential e d} {u : X → ℝ}
    (B : Bulk e d P.forcing) (F : ScalarPart P u)

open Separation Feasible

def cutFirst (d : SmoothInitialData X) (A : Operator X) (C : ClosedSurface X) : ℝ :=
  first C.embedded d A

lemma first_bound (h : Bound d B.metric F.value r) (C : ClosedSurface X) :
    |cutFirst d (delta B F) C| ≤ 6 * r * C.realArea d := by
  let Y := C.embedded
  let μ := Y.inducedAreaMeasure d
  let : IsFiniteMeasure μ := finite Y d
  have ht : Integrable (fun z => tangent Y d z (delta B F)) μ :=
    integrable Y d (delta_reg B F) (delta_symm d B F)
  have hv : ∀ z, |tangent Y d z (delta B F)| ≤ 6 * r := fun z => trace_delta Y d z B F h
  have hh := integral_mono ht.abs (integrable_const (6*r)) hv
  have hm : (∫ _z, 6*r ∂μ) = 6 * r * C.realArea d := by
    change _ = 6 * r * Y.realArea d
    rw [area_one,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
    unfold μ
    ring
  rw [hm] at hh
  exact (abs_integral_le_integral_abs).trans hh

theorem uniform_area (h : Bound d B.metric F.value r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ C : ClosedSurface X,
      C.realArea d + s * (cutFirst d (delta B F) C - ε * C.realArea d) ≤
        C.realArea (Mixed.path B F s) := by
  filter_upwards [uniform r he,(Directions.Conformal.small F.bounded).filter_mono
    nhdsWithin_le_nhds] with s hs hp C
  apply lower C.embedded d (Mixed.path B F s) (delta_reg B F) (delta_symm d B F)
  intro z
  rw [mixed_ratio C.embedded d z B F s hp.1,delta,← rate_eq]
  exact hs _ (coeff_bound C.embedded d z B.good.metric_symm h.1 (h.2 _).1 (h.2 _).2)

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
