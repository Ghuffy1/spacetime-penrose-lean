import JSPPenrose.HorizonPatch
import JSPPenrose.SeamSecondDivision

/-! Quadratic shift vanishing and a smooth signed square root of the Killing norm near a zero-lapse face. -/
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


structure Bifurcate : Prop where
  transverse : 0 < fderiv ℝ D.u D.p D.A.e
  horizon : ∀ᶠ y in 𝓝 D.p, D.A.t y = 0 →
    D.u y = 0 ∧ D.X y = 0 ∧ fderiv ℝ D.X y D.A.e = 0

structure Factors (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint) : Prop where
  ra : ContDiff ℝ ∞ a
  rY : ContDiff ℝ ∞ Y
  positive : 0 < a D.p
  time : ∀ᶠ y in 𝓝 D.p, D.u y = D.A.t y * a y
  shift : ∀ᶠ y in 𝓝 D.p, D.X y = (D.A.t y)^2 • Y y

def radicand (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint) (y : SpatialPoint) :=
  (a y)^2 - (D.A.t y)^2 * (D.G y (Y y) (Y y))
def root (a : SpatialPoint → ℝ) (Y : SpatialPoint → SpatialPoint) (y : SpatialPoint) :=
  D.A.t y * Real.sqrt (D.radicand a Y y)

variable {D} {a : SpatialPoint → ℝ} {Y : SpatialPoint → SpatialPoint}

theorem factors (h : D.Bifurcate) : ∃ a Y, D.Factors a Y := by
  obtain ⟨a,ha,h0,h₁⟩ := D.A.simple D.face D.u_reg (h.horizon.mono fun _ hv ht => (hv ht).1)
  obtain ⟨Y,hY,h₂⟩ := D.A.second D.face D.X_reg (h.horizon.mono fun _ hv ht => (hv ht).2)
  exact ⟨a,Y,ha,hY,h0.symm ▸ h.transverse,h₁,h₂⟩

lemma radicand_pos (h : D.Factors a Y) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.radicand a Y y := by
  have hc : ContinuousAt (D.radicand a Y) D.p :=
    (h.ra.continuous.continuousAt.pow 2).sub ((D.A.t.continuous.continuousAt.pow 2).mul
      ((D.g_reg.self_of_nhds.continuousAt.clm_apply h.rY.continuous.continuousAt).clm_apply
        h.rY.continuous.continuousAt))
  have hp : 0 < D.radicand a Y D.p := by simpa [radicand,D.face] using sq_pos_of_pos h.positive
  exact hc.eventually (lt_mem_nhds hp)

lemma smooth_root (h : D.Factors a Y) : SmoothNear (D.root a Y) D.p := by
  unfold SmoothNear
  filter_upwards [D.g_reg,radicand_pos h] with y hg hp
  have hd : ContDiffAt ℝ ∞ (D.radicand a Y) y :=
    (h.ra.contDiffAt.pow 2).sub ((D.A.t.contDiff.contDiffAt.pow 2).mul
      ((hg.clm_apply h.rY.contDiffAt).clm_apply h.rY.contDiffAt))
  exact D.A.t.contDiff.contDiffAt.mul (hd.sqrt hp.ne')

lemma root_side (h : D.Factors a Y) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.root a Y y ↔ 0 < D.A.t y :=
  (radicand_pos h).mono fun _ hp => mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr hp)

lemma square_root (h : D.Factors a Y) :
    ∀ᶠ y in 𝓝 D.p, (D.root a Y y)^2 = D.N y := by
  filter_upwards [radicand_pos h,h.shift,h.time] with y hp hx hu
  rw [root,mul_pow,Real.sq_sqrt hp.le,N,hx,hu,map_smul,map_smul,smul_apply,
    smul_eq_mul,smul_eq_mul,radicand]
  ring

lemma pull_root (h : D.Factors a Y) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → D.root a Y y = P.L (D.j y) := by
  filter_upwards [square_root h,root_side h,D.on_side] with y he hs hj
  intro ht
  rw [(hj ht).2.1,Static.s] at he
  exact (sq_eq_sq₀ (hs.mpr ht).le (P.positive _).le).mp he

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
