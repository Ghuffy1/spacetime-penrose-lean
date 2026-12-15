import JSPPenrose.VariationActiveRay

/-! Interior transport of a weighted active ray, including the case of a zero energy density. -/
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

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open ContinuousLinearMap

def moved (d : SmoothInitialData X) (V : SpatialVectorField X) (x : X) (u : SpatialTangent x) :=
  δ d.intrinsicEnergyDensity x u + δ (fun y => d.momentumCovector y (V y)) x u -
    d.momentumCovector x (d.connection V x u)

namespace Ray
variable (z : Ray d) (hd : d.SatisfiesDominantEnergyCondition)
    (hi : z.base ∈ (𝓡∂ 3).interior X) (h : Regular V) (he : V z.base = z.v)
include hd hi h he

omit [T2Space X] in
lemma first_term (u : SpatialTangent z.base) :
    δ d.intrinsicEnergyDensity z.base u * (1 + pair d V V z.base) =
      2 * δ d.intrinsicEnergyDensity z.base u := by
  rcases z.inactive_norm hd h he with hv|hv
  · rw [hv]
    ring
  have hm : IsLocalMin d.intrinsicEnergyDensity z.base :=
    Eventually.of_forall fun y => hv.trans_le (d.intrinsicEnergyDensity_nonneg y (hd y))
  rw [mvfderiv_eq_zero_at_interior_minimum d.intrinsicEnergyDensity
    ((d.intrinsicEnergyDensity_smooth _).mdifferentiableAt (by simp)) hi hm,zero_apply]
  ring

omit [T2Space X] in
theorem moved_zero (u : SpatialTangent z.base) : moved d V z.base u = 0 := by
  let b := fun x => (1:ℝ) + pair d V V x
  let J := fun x => d.momentumCovector x (V x)
  have hm := d.intrinsicEnergyDensity_smooth
  have hb : C∞ b := contMDiff_const.add (pair_reg d h h)
  have hj : C∞ J := fun y => d.momentumCovector_smoothAt (h y)
  have ht : C∞ (quad d V) := (hm.mul hb).add (contMDiff_const.mul hj)
  have hz := mvfderiv_eq_zero_at_interior_minimum (quad d V)
    ((ht z.base).mdifferentiableAt (by simp)) hi (z.minimum hd h he)
  have hh := DFunLike.congr_fun hz u
  change δ (d.intrinsicEnergyDensity * b + (fun _ => (2:ℝ)) * J) z.base u = 0 at hh
  rw [mvfderiv_add (((hm.mul hb) _).mdifferentiableAt (by simp))
      (((contMDiff_const.mul hj) _).mdifferentiableAt (by simp)),
    mvfderiv_mul ((hm _).mdifferentiableAt (by simp)) ((hb _).mdifferentiableAt (by simp)),
    mvfderiv_mul mdifferentiableAt_const ((hj _).mdifferentiableAt (by simp))] at hh
  have hb' : δ b z.base u =
      2 * d.metric.inner z.base z.v (d.connection V z.base u) := by
    change δ ((fun _ => (1:ℝ)) + pair d V V) z.base u = _
    rw [mvfderiv_add mdifferentiableAt_const ((pair_reg d h h _).mdifferentiableAt (by simp)),
      add_apply,mvfderiv_const,zero_apply,zero_add,derivative_pair h h,
      d.metric.symm z.base (d.connection V z.base u),he]
    ring
  simp only [add_apply,smul_apply,smul_eq_mul,mvfderiv_const,zero_apply,hb'] at hh
  unfold b J at hh
  rw [moved]
  linarith only [hh,z.first_term hd hi h he u,z.contraction hd h he (d.connection V z.base u)]

end Ray
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
