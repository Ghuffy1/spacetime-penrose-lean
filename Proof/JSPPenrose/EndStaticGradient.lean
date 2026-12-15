import JSPPenrose.HorizonCalibrated
import JSPPenrose.EndDualEnergy

/-! Coordinate expression for the static gradient energy in an asymptotic chart. -/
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



namespace Static
open ContinuousLinearMap Develop
variable (P : Static M) (c : SmoothCoordinateChart M)

def coef (y : SpatialPoint) (r : ℝ) : Dual SpatialPoint :=
  r^2 • fderiv ℝ (P.L ∘ c.chart.symm) y

lemma gradient_coordinate {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    (form c P.h y).inverse (fderiv ℝ (P.L ∘ c.chart.symm) y) = c.vectorInCoordinates P.V y := by
  apply (form_inverse c P.h hy).inverse_apply_eq.mpr
  ext v
  rw [form_at,c.inverseDifferential_vectorInCoordinates _ hy,V,P.h.gradient_pairing]
  exact partial_scalar c hy ((P.regular _).mdifferentiableAt (by simp)) v

lemma scaled_coordinate {x : M} (hx : x ∈ c.chart.source) (r : ℝ) :
    P.coef c (c.chart x) r ((form c P.h (c.chart x)).inverse (P.coef c (c.chart x) r)) =
      r^4 * P.W x := by
  have hy := c.chart.map_source hx
  have h : fderiv ℝ (P.L ∘ c.chart.symm) (c.chart x)
      (c.vectorInCoordinates P.V (c.chart x)) = P.W x := by
    rw [partial_scalar c hy ((P.regular _).mdifferentiableAt (by simp)),
      c.inverseDifferential_vectorInCoordinates _ hy,V,P.L_self,c.chart.left_inv hx]
  rw [coef,map_smul,P.gradient_coordinate c hy,smul_apply,map_smul,h,smul_eq_mul,smul_eq_mul]
  ring

def lengthAt (c : SmoothCoordinateChart M) (x : M) := ‖c.chart x‖

variable {P c} {l : Filter M}

lemma weighted_energy (hc : ∀ᶠ x in l, x ∈ c.chart.source)
    (hg : Tendsto (fun x => form c P.h (c.chart x)) l (𝓝 (euclidean SpatialPoint)))
    (hv : Tendsto (fun x => (lengthAt c x)^2 * ‖fderiv ℝ (P.L ∘ c.chart.symm) (c.chart x)‖)
      l (𝓝 m)) :
    Tendsto (fun x => (lengthAt c x)^4 * P.W x) l (𝓝 (m^2)) := by
  have hh : Tendsto (fun x => ‖P.coef c (c.chart x) (lengthAt c x)‖) l (𝓝 m) := by
    refine hv.congr' (Eventually.of_forall fun x => ?_)
    change _ = ‖P.coef c (c.chart x) (lengthAt c x)‖
    rw [coef,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (inverse_metric_energy hg hh).congr' (hc.mono fun _ hx => P.scaled_coordinate c hx _)

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
