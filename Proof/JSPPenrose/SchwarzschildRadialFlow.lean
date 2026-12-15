import JSPPenrose.SchwarzschildDirection
import JSPPenrose.SchwarzschildOpenRigidity

/-! Time and angular transport equations along the static radial direction. -/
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

lemma angle_dilation (h : P.Calibrated m) (x : M) :
    mvfderiv (I := 𝓡∂ 3) C.angle x (P.X m x) = 0 := by
  have hr := (P.radius_smooth m x).mdifferentiableAt (by simp)
  have ha := (C.angle_smooth h.mass x).mdifferentiableAt (by simp)
  have he := mvfderiv_fun_smul hr ha
  rw [C.multiply h.mass] at he
  have hj := DFunLike.congr_fun he (P.X m x)
  rw [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,P.radius_X h,
    congrFun (C.multiply h.mass) x] at hj
  have hh : push C.chart x (P.X m x) =
      P.radius m x • mvfderiv (I := 𝓡∂ 3) C.angle x (P.X m x) + C.chart.chart x := hj
  rw [C.push_dilation h.mass] at hh
  exact (smul_eq_zero.mp (add_right_cancel (hh.symm.trans (zero_add _).symm))).resolve_left
    (radius_pos h.mass x).ne'

lemma angle_gradient (h : P.Calibrated m) (x : M) :
    mvfderiv (I := 𝓡∂ 3) C.angle x (P.V x) = 0 := by
  have ht := C.angle_dilation h x
  change mvfderiv (I := 𝓡∂ 3) C.angle x (P.coeff m x • P.V x) = 0 at ht
  rw [map_smul] at ht
  have ha : P.coeff m x ≠ 0 := by
    have hh := h.mass
    change 8*m^2 / (P.d x)^3 ≠ 0
    have hd := P.d_pos x
    positivity
  exact (smul_eq_zero.mp ht).resolve_left ha

namespace Realization
variable {S : Slice P} {C : P.Isotropic m} (F : Realization S C)

lemma horizontal (S : Slice P) (x : M) :
    S.g.metric.inner x (S.X x) (P.V x) =
      P.s x * mvfderiv (I := 𝓡∂ 3) P.L x (S.X x) / (S.u x)^2 := by
  rw [P.L_deriv,P.h.metric.symm,S.quotient]
  have hl := S.lapse x
  have hs := (P.bounds x).1
  have hu := S.positive x
  field_simp
  nlinarith only [congrArg (fun b => b * S.g.metric.inner x (S.X x) (P.V x)) hl]

theorem time_gradient (x : M) :
    mvfderiv (I := 𝓡∂ 3) F.H₀ x (P.V x) =
      -mvfderiv (I := 𝓡∂ 3) P.L x (S.X x) / (S.u x)^2 := by
  rw [F.time_differential,horizontal S]
  have hs := (P.bounds x).1
  field_simp

end Realization
end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
