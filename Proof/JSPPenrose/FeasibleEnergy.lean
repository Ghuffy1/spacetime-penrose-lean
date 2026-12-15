import JSPPenrose.WindowOutermost
import JSPPenrose.NormalizeCharged

/-! The supporting energy bounds the area radius for strict trapped perturbations, subject to the two geometric comparison inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] {d : SmoothInitialData X} {e : AsymptoticEnd X}

namespace Robinson.Moments.Feasible
open Normalization Twist
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)} {b : Boost}

lemma boost_pair (b c : Boost) : 1 ≤ b.γ * c.γ - ⟪b.p,c.p⟫ := by
  have hm : (1 + ‖b.p‖ * ‖c.p‖)^2 ≤ (b.γ*c.γ)^2 := by
    rw [mul_pow,b.shell,c.shell]
    nlinarith only [sq_nonneg (‖b.p‖ - ‖c.p‖)]
  have hc := le_of_sq_le_sq hm (mul_pos b.future c.future).le
  linarith only [hc,real_inner_le_norm b.p c.p]

lemma support_ge (b : Boost) (h : ‖q.momentum‖ < q.energy) :
    q.mass ≤ supportEnergy b q := by
  let c := restFrame q h
  obtain ⟨he,ht,hp⟩ := (Boost.of_timelike q.energy q.momentum h).choose_spec
  change c.m = q.mass at he
  change c.m * c.γ = q.energy at ht
  change c.m • c.p = q.momentum at hp
  rw [supportEnergy,← he,← ht,← hp,inner_neg_left,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left (boost_pair b c) c.positive.le]

lemma support_eq (h : ‖q.momentum‖ < q.energy) : supportEnergy (restFrame q h) q = q.mass := by
  let c := restFrame q h
  obtain ⟨he,ht,hp⟩ := (Boost.of_timelike q.energy q.momentum h).choose_spec
  change c.m = q.mass at he
  change c.m * c.γ = q.energy at ht
  change c.m • c.p = q.momentum at hp
  change supportEnergy c q = _
  rw [supportEnergy,← he,← ht,← hp,inner_neg_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [congrArg (fun x => c.m * x) c.shell]

variable [T2Space X] [ConnectedSpace X]

theorem support_bound (b : Boost) (ht : StrictTimelike d e q)
    (ham : ∀ D : SmoothInitialData X, SmoothWindow.HasOutermost D)
    (hr : HalfInequality.{u}) :
    penroseAreaRadius d.minimumSmoothEnclosingArea ≤ supportEnergy b q := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hp : PrescribedSearches e := fun D _ _ => SmoothWindow.solvable D ham
  have h := (hp.barriers.generic SupportGap.support_clearance).prepares
  apply le_trans _ (support_ge b ht.timelike)
  exact (replaces_strict_ends e d q ht).of_rest_bound ht.decay
    (ht.boundary.mono e.boundary_subset) fun D E hD => (h D E hD).of_half_inequality hr

end Robinson.Moments.Feasible

end JSPPenrose.FixedProfileJet.ExhaustionData
