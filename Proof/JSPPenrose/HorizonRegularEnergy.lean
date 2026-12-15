import JSPPenrose.HorizonTested

/-! The transverse derivative and the energy at a regular horizon, before calibration. -/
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

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

open ContinuousLinearMap
variable {K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ}

variable {V : SpatialPoint → SpatialPoint}

lemma rate_N :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y →
      fderiv ℝ D.N y (D.proj D.N y) = D.N y * (4 * P.W (D.j y)) := by
  filter_upwards [D.on_side,eventually_eventually_nhds.mpr D.on_side] with y hy hj
  intro ht
  obtain ⟨hz,hN,hi⟩ := hy ht
  have he : D.N =ᶠ[𝓝 y] P.s ∘ D.j := by
    filter_upwards [hj,D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht)] with z hh hz'
    exact (hh hz').2.1
  have hp := D.along hz hi (P.s_smooth _) he
  rw [pulled_deriv hz (P.s_smooth _) he,S.along_unique hp (S.along_norm _),P.ds,map_smul,
    smul_eq_mul,Static.V,P.L_self,hN,Static.s]
  ring

lemma transverse_shift (h : D.RegularBranch m future) (hv : SmoothNear V D.p)
    (he : ∀ᶠ y in 𝓝 D.p, D.proj D.N y = D.N y • V y) :
    D.G D.p (V D.p) (D.X D.p) = 2 * kappa m * sign future := by
  have hd := (D.regular_N.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
  have hu := D.u_reg.self_of_nhds.continuousAt
  have hx := D.X_reg.self_of_nhds.continuousAt
  have hg := D.g_reg.self_of_nhds.continuousAt
  have hp := (hd.clm_apply hx).div (hu.pow 2) (pow_ne_zero 2 h.positive.ne')
  have ha : D.G D.p (V D.p) (D.X D.p) = fderiv ℝ D.N D.p (D.X D.p) / (D.u D.p)^2 := by
    apply on_face_eq (D := D) ((hg.clm_apply hv.self_of_nhds.continuousAt).clm_apply hx) hp
    filter_upwards [he,D.on_side,hu.eventually_ne h.positive.ne'] with y hy hj hyu ht
    obtain ⟨_,hN,hi⟩ := hj ht
    have hn : D.N y ≠ 0 := by rw [hN]; exact (P.bounds _).1.ne'
    have hG (w : Develop.Dual SpatialPoint) : D.G y ((D.G y).inverse w) = w :=
      (hi.inverse_apply_eq.mp rfl).symm
    apply mul_left_cancel₀ hn
    rw [← smul_eq_mul,← smul_apply,← map_smul,← hy,proj,map_sub,sub_apply,hG,
      map_smul,smul_apply,smul_eq_mul,N]
    simp only [Pi.div_apply,Pi.pow_apply]
    field_simp
  rw [ha,horizon_contraction h |>.self_of_nhds D.face,mul_div_cancel_right₀ _
    (pow_ne_zero 2 h.positive.ne')]

lemma regular_energy (h : D.RegularBranch m future) :
    Tendsto (P.W ∘ D.j) (𝓝[D.side] D.p) (𝓝 ((kappa m)^2)) := by
  obtain ⟨V,hv,he⟩ := regular_direction h
  have hX := transverse_shift h hv he
  have hh : fderiv ℝ D.N D.p (V D.p) / 4 = (kappa m)^2 := by
    rw [(h.horizon.self_of_nhds D.face).2,smul_apply,smul_eq_mul,
      D.symmetric_limit.self_of_nhds D.face,hX]
    cases future <;> simp [sign] <;> ring
  have hd := (D.regular_N.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
  have hc := (hd.clm_apply hv.self_of_nhds.continuousAt).div_const 4
  rw [← hh]
  apply hc.continuousWithinAt.tendsto.congr'
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he,rate_N (D := D),D.on_side] with y hy hj hs ht
  have hn : D.N y ≠ 0 := by rw [(hs ht).2.1]; exact (P.bounds _).1.ne'
  have hh' := hj ht
  rw [hy,map_smul,smul_eq_mul] at hh'
  rw [mul_left_cancel₀ hn hh',mul_div_cancel_left₀ _ (by norm_num),Function.comp_apply]

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
