import JSPPenrose.KruskalMetric

/-! Transformation of the metric under the explicit map to Kruskal null coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Kruskal
open SchwarzschildGraph
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
variable {m l t : ℝ}

def rate (m l t u v : ℝ) (w : SpatialPoint) : Space :=
  ((-(weight l * Real.exp (-kappa m*t)) * (radial l * u - kappa m * v),
    weight l * Real.exp (kappa m*t) * (radial l * u + kappa m * v)),w)

lemma radial_product (m l t u v : ℝ) (w : SpatialPoint) :
    (rate m l t u v w).1.1 * (rate m l t u v w).1.2 =
      -(horizonFactor (l^2)^2 * l^2) * ((radial l*u)^2-(kappa m*v)^2) := by
  have h := radius_eq m l t w
  change -(-(_ * _)) * (_ * _) = _ at h
  unfold rate
  simp only
  rw [mul_mul_mul_comm (-(weight _ * _)),neg_mul,← h]
  ring

lemma square_rate (hm : 0 < m) (hl : 0 < l) (hs : l^2 < 1)
    (t u v : ℝ) (w : SpatialPoint) :
    square m (l^2) (rate m l t u v w) =
      (16*m^2/(1-l^2)^4)*u^2 - l^2*v^2 + radiusOfNorm m (l^2)^2 * ‖w‖^2 := by
  rw [square,mul_assoc,radial_product]
  congr 1
  have hp := factor_pos hs
  have hd := sub_pos.mpr hs
  unfold radial kappa
  field_simp
  ring

variable {L T : ℝ → ℝ} {A : ℝ → SpatialPoint} {s u v : ℝ} {w : SpatialPoint}

lemma rate_deriv (m : ℝ) (hl : 0 < L s) (hs : L s ^ 2 < 1)
    (hL : HasDerivAt L u s) (hT : HasDerivAt T v s) (hA : HasDerivAt A w s) :
    HasDerivAt (fun r => event m (L r) (T r) (A r)) (rate m (L s) (T s) u v w) s := by
  have h := (weight_deriv hl hs).comp s hL
  have hu := (h.mul (hT.const_mul (-kappa m)).exp).neg
  have hv := h.mul (hT.const_mul (kappa m)).exp
  have h1 : HasDerivAt (fun r => -(weight (L r) * Real.exp (-kappa m*T r)))
      (-(weight (L s) * Real.exp (-kappa m*T s)) * (radial (L s) * u - kappa m * v)) s := by
    convert hu using 1
    · rfl
    simp only [Function.comp_apply]
    ring
  have h2 : HasDerivAt (fun r => weight (L r) * Real.exp (kappa m*T r))
      (weight (L s) * Real.exp (kappa m*T s) * (radial (L s) * u + kappa m * v)) s := by
    convert hv using 1
    · rfl
    simp only [Function.comp_apply]
    ring
  exact (h1.prodMk h2).prodMk hA

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
