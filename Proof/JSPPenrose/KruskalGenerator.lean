import JSPPenrose.KruskalBilinear

/-! The Schwarzschild time-translation field, its norm and its contraction with a graph derivative. -/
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

open ContinuousLinearMap
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 125000
variable {s : ℝ} {x : Space}

def generator (m : ℝ) (p : Space) : Space := ((-kappa m * p.1.1,kappa m * p.1.2),0)

lemma generator_smooth (m : ℝ) : ContDiff ℝ ∞ (generator m) := by
  unfold generator
  fun_prop

lemma generator_zero (m : ℝ) (p : Space) (he : p.1 = 0) : generator m p = 0 := by
  simp [generator,he]

lemma skew (m s : ℝ) (v : Space) : bil m s (generator m v) v = 0 := by
  simp only [bil,pair,generator,inner_zero_left]
  ring

lemma generator_norm (hm : 0 < m) (hs : s < 1) (hp : product x = capacity s) :
    bil m s (generator m x) (generator m x) = -s := by
  rw [bil_quad]
  have hh := factor_pos hs
  simp only [square,generator,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero,kappa]
  rw [product,capacity] at hp
  field_simp
  nlinarith only [hp]

lemma generator_rate (hm : 0 < m) (hs : l^2 < 1) (t u v : ℝ) (a w : SpatialPoint) :
    bil m (l^2) (generator m (event m l t a)) (rate m l t u v w) = -l^2 * v := by
  let p := event m l t a
  have hp : -p.1.1 * p.1.2 = horizonFactor (l^2)^2 * l^2 := radius_eq m l t a
  have hh := factor_pos hs
  change alpha m (l^2) * ((-kappa m * p.1.1) *
      (p.1.2 * (radial l*u + kappa m*v)) +
      kappa m * p.1.2 * (p.1.1 * (radial l*u - kappa m*v))) +
    beta m (l^2) * inner ℝ (0 : SpatialPoint) w = _
  rw [inner_zero_left,mul_zero,add_zero]
  calc
    _ = 16*m^2 * kappa m^2 / horizonFactor (l^2)^2 * (p.1.1 * p.1.2) * v := by
      unfold alpha; ring
    _ = _ := by
      rw [neg_mul] at hp
      rw [neg_eq_iff_eq_neg.mp hp]
      unfold kappa
      field_simp
      ring

lemma gen_pos (hm : 0 < m) (hu : x.1.1 < 0) (hv : 0 < x.1.2) :
    0 < (generator m x).1.1 ∧ 0 < (generator m x).1.2 := by
  have hk : 0 < kappa m := by unfold kappa; positivity
  exact ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hk) hu,mul_pos hk hv⟩

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
