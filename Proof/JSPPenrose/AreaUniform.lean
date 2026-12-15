import JSPPenrose.AreaPlane
import JSPPenrose.FeasibleBoundary

/-! Uniform area estimate on bounded coefficients, with no restriction on the plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Velocity.AreaChange
open Feasible
variable {x : Coeff} {s ε M : ℝ}

lemma compact_box (M : ℝ) : IsCompact {x : Coeff | ∀ i, |x i| ≤ M} := by
  have he : {x : Coeff | ∀ i, |x i| ≤ M} =
      Set.Icc (fun _ => -M) (fun _ => M) := by
    ext x
    simp only [mem_ofPred_eq,abs_le,forall_and,mem_Icc,Pi.le_def]
  rw [he]
  exact isCompact_Icc

lemma uniform (M : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Coeff, (∀ i, |x i| ≤ M) →
      1 + s * (rate x - ε) ≤ jac s x := by
  let F := fun s x => jac s x - (1 + s * (rate x - ε))
  have h (x : Coeff) : Change F x ε := by
    have ha : Continuous (fun x => rate x - ε) := by unfold rate; fun_prop
    apply ((jac_change x).sub (Change.affine (fun _ => 1) _ continuousAt_const
      ha.continuousAt)).congr
    ring
  have h₀ (x : Coeff) : F 0 x = 0 := by simp [F,initial]
  have he := Change.uniform (F:=F) (A:=fun _ => ε) (compact_box M)
    (fun x _ => h x) (fun _ _ => Eventually.of_forall fun y => (h₀ y).ge) (fun _ _ _ => hε)
  filter_upwards [he] with s hs x hx
  exact (sub_pos.mp (hs x hx)).le

end Robinson.Moments.Velocity.AreaChange

end JSPPenrose.FixedProfileJet.ExhaustionData
