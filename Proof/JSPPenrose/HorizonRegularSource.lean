import JSPPenrose.HorizonProjected
import JSPPenrose.SchwarzschildRemainder

/-! The logarithmic remainder has smooth radial forcing after a single cancellation at the horizon. -/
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

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

def forcing (D : Patch S) (m : ℝ) (future : Bool) (z : SpatialPoint) :=
  sourceTime m future (D.N z) (D.u z) (fderiv ℝ D.N z (D.X z))

def speed (D : Patch S) (m : ℝ) (z : SpatialPoint) :=
  4 * (kappa m)^2 * (1 - D.N z)^4

lemma forcing_smooth (h : D.RegularBranch m future) : SmoothNear (D.forcing m future) D.p := by
  unfold SmoothNear
  filter_upwards [D.regular_N,D.X_reg,D.u_reg,
    D.u_reg.self_of_nhds.continuousAt.eventually_ne h.positive.ne'] with y hn hx hu hp
  have hd := (hn.fderiv_right (m := ∞) (by simp)).clm_apply hx
  exact (hd.neg.div (hu.pow 2) (pow_ne_zero 2 hp)).add
    (contDiffAt_const.mul (contDiffAt_const.mul ((contDiffAt_const.sub hn).pow 4)))

lemma forcing_zero (hm : 0 < m) (h : D.RegularBranch m future) :
    ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 → D.forcing m future y = 0 := by
  filter_upwards [h.horizon,horizon_contraction h,
    D.u_reg.self_of_nhds.continuousAt.eventually_ne h.positive.ne'] with y hy hd hu
  intro hz
  have hk : 0 < kappa m := by unfold kappa; positivity
  rw [forcing,sourceTime,(hy hz).1,hd hz,coefficient,sign]
  field_simp
  ring

lemma regular_source (hm : 0 < m) (h : D.RegularBranch m future) :
    ∃ b : SpatialPoint → ℝ, SmoothNear b D.p ∧
      ∀ᶠ y in 𝓝 D.p, D.forcing m future y = D.N y * b y :=
  D.A.quotient D.face D.regular_N (h.horizon.mono fun _ h₁ h₂ => (h₁ h₂).1)
    h.transverse.ne' (forcing_smooth h) (forcing_zero hm h)

lemma pulled_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : SpatialPoint → Y} {f : M → Y} (hz : D.Admissible z)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Y) ∞ f (D.j z))
    (ha : a =ᶠ[𝓝 z] f ∘ D.j) (v : SpatialPoint) :
    fderiv ℝ a z v = mvfderiv (I := 𝓡∂ 3) f (D.j z) (D.J z v) := by
  rw [ha.fderiv_eq,D.one_deriv hz hf]

lemma side_derivs (F : Static.Isotropic.Realization S C) (h : P.Calibrated m) (future : Bool) :
    ∀ᶠ z in 𝓝 D.p, 0 < D.A.t z →
      fderiv ℝ D.N z (D.proj D.N z) = D.N z * D.speed m z ∧
      fderiv ℝ (C.angle ∘ D.j) z (D.proj D.N z) = 0 ∧
      fderiv ℝ (F.remainder future ∘ D.j) z (D.proj D.N z) = D.forcing m future z := by
  filter_upwards [D.on_side,eventually_eventually_nhds.mpr D.on_side] with y hy hj
  intro ht
  obtain ⟨hz,hN,hi⟩ := hy ht
  have he : D.N =ᶠ[𝓝 y] P.s ∘ D.j := by
    filter_upwards [hj,D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht)] with z hh hz'
    exact (hh hz').2.1
  have hp := D.along hz hi (P.s_smooth _) he
  rw [pulled_deriv hz (P.s_smooth _) he, Static.Isotropic.normal_rate h hp,
    D.one_deriv hz (C.angle_smooth h.mass _),C.angle_normal h hp,
    D.one_deriv hz (F.remainder_smooth future _),F.remainder_rate h future hp,
    speed,forcing,pulled_deriv hz (P.s_smooth _) he,hz.2.2.2.1,hz.2.2.1,hN]
  exact ⟨rfl,rfl,rfl⟩

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
