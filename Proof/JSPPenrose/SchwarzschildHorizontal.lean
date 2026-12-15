import JSPPenrose.SchwarzschildRadialFlow

/-! The two radial gradients written with the original Riemannian metric and the shift. -/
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


variable {P : Static M} {m : ℝ}
namespace Static
variable (P : Static M)

lemma ds (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) P.s x v = 2 * P.L x * mvfderiv (I := 𝓡∂ 3) P.L x v := by
  have ht : HasDerivAt (fun t : ℝ => t^2) (2*P.L x) (P.L x) := by
    simpa [Pi.pow_def] using (hasDerivAt_id' (P.L x)).pow 2
  exact P.test_deriv ht v

end Static

namespace Slice
variable (S : Slice P)

def along (f : M → ℝ) (x : M) (v : SpatialTangent x) :=
  ∀ w : SpatialTangent x, S.g.metric.inner x v w =
    mvfderiv (I := 𝓡∂ 3) f x w - mvfderiv (I := 𝓡∂ 3) f x (S.X x) /
      (S.u x)^2 * S.g.metric.inner x (S.X x) w

lemma along_unique {x : M} {v w : SpatialTangent x} {f : M → ℝ}
    (hv : S.along f x v) (hw : S.along f x w) : v = w := by
  by_contra hn
  have h0 := S.g.metric.pos x (v-w) (sub_ne_zero.mpr hn)
  rw [map_sub (S.g.metric.inner x) v w,sub_apply,hv,hw,sub_self] at h0
  exact lt_irrefl _ h0

lemma along_lapse (x : M) : S.along P.L x (P.V x) := by
  intro v
  rw [P.L_deriv x v,S.quotient,Static.Isotropic.Realization.horizontal S x]
  have hu := S.positive x
  have hs := (P.bounds x).1
  field_simp
  ring

lemma along_norm (x : M) : S.along P.s x ((2 * P.L x) • P.V x) := by
  intro v
  rw [map_smul,smul_apply,smul_eq_mul,S.along_lapse x v,P.ds,P.ds]
  ring

end Slice

namespace Static.Isotropic
variable (C : P.Isotropic m) {S : Slice P} {x : M} {v : SpatialTangent x}

lemma angle_normal (h : P.Calibrated m) (hv : S.along P.s x v) :
    mvfderiv (I := 𝓡∂ 3) C.angle x v = 0 := by
  rw [S.along_unique hv (S.along_norm x),map_smul,C.angle_gradient h,smul_zero]

lemma normal_rate (h : P.Calibrated m) (hv : S.along P.s x v) :
    mvfderiv (I := 𝓡∂ 3) P.s x v = P.s x * (4 * (1/(4*m))^2 * P.d x ^ 4) := by
  rw [S.along_unique hv (S.along_norm x),P.ds,map_smul,smul_eq_mul,Static.V,P.L_self,h.speed,Static.s]
  ring

namespace Realization
variable {C} (F : Realization S C)

lemma time_normal (hv : S.along P.s x v) :
    mvfderiv (I := 𝓡∂ 3) F.H₀ x v =
      -mvfderiv (I := 𝓡∂ 3) P.s x (S.X x) / (S.u x)^2 := by
  rw [S.along_unique hv (S.along_norm x),map_smul,smul_eq_mul,F.time_gradient,P.ds]
  ring

end Realization
end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
