import JSPPenrose.SchwarzschildHorizontal

/-! The regularized time and its radial derivative on a non-bifurcate horizon branch. -/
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

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}


namespace Static.Isotropic
open SchwarzschildGraph
variable (C : P.Isotropic m) {y : SpatialPoint} {p : M}

namespace Realization
variable {S : Slice P} {C : P.Isotropic m} (F : Realization S C)

def coefficient (m : ℝ) (future : Bool) := (if future then (1:ℝ) else -1)/(2*kappa m)

def remainder (future : Bool) (x : M) := F.H₀ x + coefficient m future * Real.log (P.s x)

def sourceTime (m : ℝ) (future : Bool) (N u δ : ℝ) :=
  -δ / u^2 + coefficient m future * (4*(kappa m)^2*(1-N)^4)

lemma remainder_smooth (future : Bool) (x : M) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (F.remainder future) x := by
  have h : ContDiffAt ℝ ∞ Real.log (P.s x) := Real.contDiffAt_log.mpr (P.bounds x).1.ne'
  exact (F.time_smooth x).add (contMDiffAt_const.mul (h.contMDiffAt.comp x (P.s_smooth x)))

lemma log_deriv (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (Real.log ∘ P.s) x v =
      (P.s x)⁻¹ * mvfderiv (I := 𝓡∂ 3) P.s x v := by
  have h := Real.hasDerivAt_log (P.bounds x).1.ne'
  have he := mvfderiv_comp_apply x h.differentiableAt.mdifferentiableAt
    ((P.s_smooth x).mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv (f := Real.log)] at he
  change _ = fderiv ℝ Real.log (P.s x) (mvfderiv (I := 𝓡∂ 3) P.s x v) at he
  simpa only [fderiv_eq_deriv_mul,h.deriv] using he

theorem remainder_rate (h : P.Calibrated m) (future : Bool) {x : M}
    {v : SpatialTangent x} (hv : S.along P.s x v) :
    mvfderiv (I := 𝓡∂ 3) (F.remainder future) x v =
      sourceTime m future (P.s x) (S.u x) (mvfderiv (I := 𝓡∂ 3) P.s x (S.X x)) := by
  have ht := (F.time_smooth x).mdifferentiableAt (by simp)
  have hl := (Real.hasDerivAt_log (P.bounds x).1.ne').differentiableAt.mdifferentiableAt.comp x
    ((P.s_smooth x).mdifferentiableAt (by simp))
  change mvfderiv (I := 𝓡∂ 3) (fun y => F.H₀ y + coefficient m future • (Real.log ∘ P.s) y) x v = _
  have hk : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => coefficient m future • (Real.log ∘ P.s) y) x :=
    mdifferentiableAt_const.smul hl
  have hc : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun _ => coefficient m future) x := mdifferentiableAt_const
  rw [mvfderiv_fun_add ht hk, mvfderiv_fun_smul hc hl]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,mvfderiv_const,zero_apply,
    zero_mul,add_zero,smul_eq_mul,F.time_normal hv,log_deriv,normal_rate h hv]
  unfold sourceTime
  rw [inv_mul_cancel_left₀ (P.bounds x).1.ne']
  rfl

lemma kruskal_remainder (hm : 0 < m) (future : Bool) (x : M) :
    kruskal m (radiusOfNorm m (P.s x)) (F.H₀ x) =
      regularBranch future m (P.s x) (F.remainder future x) := by
  rw [← signed_kruskal_graph hm (P.bounds x).1 (P.bounds x).2]
  unfold remainder coefficient
  congr 1
  ring

end Realization
end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
