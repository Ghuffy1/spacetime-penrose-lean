import JSPPenrose.MomentVolume
import JSPPenrose.LocalCoordinateIntegral

/-! Matching the extended positive density with the physical Riemannian chart volume on the interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


local notation "I₀" => interiorSmoothCoordinateChart o
local notation "U₀" => SmoothCoordinateChart.chart (interiorSmoothCoordinateChart o)

variable {P}

lemma Flat.pull (hz : z ∈ (U₀).target) (h : P.Flat ((U₀).symm z)) (i : J) :
    (I₀).inverseDifferential z (spatialDirection i) = P.field i ((U₀).symm z) := by
  apply (Chart.coord h.1).invertible.injective
  rw [h.axis]
  have he := congrArg (fun F => F (spatialDirection i))
    ((I₀).chart_differentiable.comp_symm_deriv hz)
  have hb : spatialDirection i = basis i := by
    simp [spatialDirection,basis,EuclideanSpace.basisFun_apply]
  rw [← hb]
  exact he

lemma Flat.factor (hz : z ∈ (U₀).target) (h : P.Flat ((U₀).symm z)) (d : SmoothInitialData X) :
    (I₀).volumeDensity d z = P.volumeFactor d ((U₀).symm z) := by
  have he : (I₀).metricInCoordinates d z = P.gram d ((U₀).symm z) := by
    ext i j
    rw [SmoothCoordinateChart.metricInCoordinates,h.pull hz,h.pull hz]
    rfl
  rw [SmoothCoordinateChart.volumeDensity,he]
  rfl

def restore (P : Window o) (d : SmoothInitialData X) (u : E → ℝ) (x : X) :=
  u (C x) / P.volumeFactor d x

lemma Flat.restore_reg (h : P.Flat x) (d : SmoothInitialData X) (hu : ContDiff ℝ ∞ u) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (P.restore d u) x := by
  exact ((contMDiff_iff_contDiff.mpr hu).contMDiffAt.comp x (Chart.coord h.1).reg).div₀
    (h.volume_reg d) (h.volume_pos d).ne'

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
